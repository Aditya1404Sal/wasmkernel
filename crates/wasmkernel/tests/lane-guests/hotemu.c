// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * Threads on CPUs 1 and 2 run an instruction the lane gives to kwemu
 * (mrs midr_el1) hot, from a code page that is new every few hundred rounds so kwemu keeps
 * compiling, while CPU 0 maps, publishes and unmaps their data page. A read that began after
 * munmap returned must fault; every read sees the round's bytes.
 * usage: hotemu SECONDS [DWELL_US [ROUNDS_PER_CODE_PAGE]]. Exit status 0 when nothing was wrong.
 */
#include "guest.h"

#define PAGE 4096
#define READERS 2
#define MRS_MIDR 0xd5380000u     /* mrs x0, midr_el1 */
#define RET 0xd65f03c0u

static u64 pattern(int round) { return 0x4e40000000000000ULL | (u64)round; }

static _Atomic(u64 *) data;
static _Atomic(u64 (*)(void)) code;
static atomic_int published, done, quit;
static atomic_int seen[READERS + 1], faulted[READERS + 1];
static atomic_long after_unmap, wrong, calls, bad_midr;
static u64 midr;

static void *reader(void *arg)
{
	int me = (int)(intptr_t)arg;

	pin(me);
	for (int r = 1;; r++) {
		volatile u64 *p;
		u64 (*f)(void);
		int sig;

		while (atomic_load(&published) < r)
			if (atomic_load(&quit))
				return NULL;
		p = atomic_load(&data);
		f = atomic_load(&code);
		sig = TRAP(({
			for (long n = 0;; n++) {
				int d;
				u64 v;

				for (int k = 0; k < 16; k++)
					if (f() != midr)
						atomic_fetch_add(&bad_midr, 1);
				d = atomic_load_explicit(&done, memory_order_acquire);
				v = p[n & 511];
				if (v != pattern(r))
					atomic_fetch_add(&wrong, 1);
				if (d == r)
					atomic_fetch_add(&after_unmap, 1);
				if ((n & 3) == 0) {
					atomic_fetch_add(&calls, 64);
					if (atomic_load_explicit(&seen[me], memory_order_relaxed) != r)
						atomic_store(&seen[me], r);
				}
			}
		}));
		if (sig != SIGSEGV)
			atomic_fetch_add(&wrong, 1);
		atomic_store(&faulted[me], r);
	}
}

static int wait_all(atomic_int *word, int r, u64 freq)
{
	u64 t0 = counter();

	for (int i = 1; i <= READERS; i++)
		while (atomic_load(&word[i]) < r)
			if (counter() - t0 > 30 * freq)
				return 0;
	return 1;
}

/* A new page with `mrs x0, midr_el1; ret`, made executable. */
static u64 (*new_code(void))(void)
{
	u32 *c = map(PAGE, PROT_READ | PROT_WRITE);

	c[0] = MRS_MIDR;
	c[1] = RET;
	sync_code(c, 8);
	mprotect(c, PAGE, PROT_READ | PROT_EXEC);
	return (u64 (*)(void))c;
}

int main(int argc, char **argv)
{
	int secs = argc > 1 ? atoi(argv[1]) : 10, r, codes = 0;
	int dwell_us = argc > 2 ? atoi(argv[2]) : 1000, code_every = argc > 3 ? atoi(argv[3]) : 200;
	pthread_t t[READERS + 1];
	u64 freq, t0;
	void *old = NULL;

	if (online_cpus() < READERS + 1) {
		printf("hotemu: needs %d CPUs\n", READERS + 1);
		return 2;
	}
	__asm__ volatile("mrs %0, midr_el1" : "=r"(midr));
	__asm__ volatile("mrs %0, cntfrq_el0" : "=r"(freq));
	pin(0);
	catch_faults();
	for (int i = 1; i <= READERS; i++)
		pthread_create(&t[i], NULL, reader, (void *)(intptr_t)i);
	t0 = counter();
	for (r = 1; counter() - t0 < (u64)secs * freq; r++) {
		u64 *p = map(PAGE, PROT_READ | PROT_WRITE);

		if ((r - 1) % code_every == 0) {
			/* The old page is unmapped only when no reader can still be in it. */
			if (old)
				munmap(old, PAGE);
			old = (void *)atomic_load(&code);
			atomic_store(&code, new_code());
			codes++;
		}
		for (int i = 0; i < 512; i++)
			p[i] = pattern(r);
		atomic_store(&data, p);
		atomic_store(&published, r);
		if (!wait_all(seen, r, freq)) {
			printf("hotemu: round %d: a reader never read its page\n", r);
			return 1;
		}
		for (u64 d0 = counter(); counter() - d0 < (u64)dwell_us * freq / 1000000;)
			;
		munmap(p, PAGE);
		atomic_store_explicit(&done, r, memory_order_release);
		if (!wait_all(faulted, r, freq)) {
			printf("hotemu: round %d: a reader never faulted after munmap\n", r);
			return 1;
		}
	}
	atomic_store(&quit, 1);
	for (int i = 1; i <= READERS; i++)
		pthread_join(t[i], NULL);
	printf("hotemu: %d rounds in %d s, %d code pages, %ld hot calls (midr %#llx, %ld wrong): "
	       "%ld read(s) after munmap returned, %ld wrong value(s)\n", r - 1, secs, codes,
	       atomic_load(&calls), (unsigned long long)midr, atomic_load(&bad_midr),
	       atomic_load(&after_unmap), atomic_load(&wrong));
	return atomic_load(&after_unmap) || atomic_load(&wrong) || atomic_load(&bad_midr);
}
