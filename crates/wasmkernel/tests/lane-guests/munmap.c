// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * Unmap and fork walls, on every online CPU.
 *   munmap ROUNDS: readers on CPUs 1.. read a page in a loop while CPU 0 unmaps it; a read
 *     that began after munmap returned must fault, and no read may see another page's bytes
 *     (the freed page is reused for poison right after munmap).
 *   cow ROUNDS: fork, then parent and child write their own tags to the same private page on
 *     different CPUs while a parent thread reads it on another; each sees only its own writes.
 * Exit status 0 when nothing was wrong.
 */
#include <sys/wait.h>
#include "guest.h"

#define PAGE 4096
#define WORDS (PAGE / 8)
#define MAX_CPUS 16
#define POISON_PAGES 16

static u64 pattern(int round) { return 0xa5a5000000000000ULL | (u64)round; }

/* ---- munmap ---- */

static _Atomic(u64 *) page;
static atomic_int published, done, quit;
static atomic_int seen[MAX_CPUS], faulted[MAX_CPUS];
static atomic_long after_unmap, wrong;

static void *reader(void *arg)
{
	int me = (int)(intptr_t)arg;

	pin(me);
	for (int r = 1;; r++) {
		volatile u64 *p;
		int sig;

		while (atomic_load(&published) < r)
			if (atomic_load(&quit))
				return NULL;
		p = atomic_load(&page);
		sig = TRAP(({
			for (unsigned i = 0;; i = (i + 97) % WORDS) {
				int d = atomic_load_explicit(&done, memory_order_acquire);
				u64 v = p[i];

				if (v != pattern(r))
					atomic_fetch_add(&wrong, 1);
				if (d == r)
					atomic_fetch_add(&after_unmap, 1);
				if (atomic_load_explicit(&seen[me], memory_order_relaxed) != r)
					atomic_store(&seen[me], r);
			}
		}));
		if (sig != SIGSEGV)
			atomic_fetch_add(&wrong, 1);
		atomic_store(&faulted[me], r);
	}
}

/* Waits until every reader's `word` reached `r`; false after 20 s. */
static int wait_all(atomic_int *word, int readers, int r)
{
	u64 t0 = counter(), freq;

	__asm__ volatile("mrs %0, cntfrq_el0" : "=r"(freq));
	for (int i = 1; i <= readers; i++)
		while (atomic_load(&word[i]) < r)
			if (counter() - t0 > 20 * freq)
				return 0;
	return 1;
}

static int munmap_test(int rounds)
{
	int cpus = online_cpus(), readers;
	pthread_t t[MAX_CPUS];
	u64 *poison = map(POISON_PAGES * PAGE, PROT_READ | PROT_WRITE);

	if (cpus > MAX_CPUS)
		cpus = MAX_CPUS;
	readers = cpus - 1;
	if (readers < 1) {
		printf("munmap: needs 2 CPUs, %d online\n", cpus);
		return 1;
	}
	pin(0);
	catch_faults();
	for (int i = 1; i <= readers; i++)
		pthread_create(&t[i], NULL, reader, (void *)(intptr_t)i);
	for (int r = 1; r <= rounds; r++) {
		u64 *p = map(PAGE, PROT_READ | PROT_WRITE);

		for (int i = 0; i < WORDS; i++)
			p[i] = pattern(r);
		atomic_store(&page, p);
		atomic_store(&published, r);
		if (!wait_all(seen, readers, r)) {
			printf("munmap: round %d: a reader never read the page\n", r);
			return 1;
		}
		munmap(p, PAGE);
		atomic_store_explicit(&done, r, memory_order_release);
		/* The freed page goes back to the allocator: take it again for other bytes. */
		madvise(poison, POISON_PAGES * PAGE, MADV_DONTNEED);
		for (int i = 0; i < POISON_PAGES * WORDS; i++)
			poison[i] = 0xdeadbeefdeadbeefULL;
		if (!wait_all(faulted, readers, r)) {
			printf("munmap: round %d: a reader never faulted after munmap\n", r);
			return 1;
		}
	}
	atomic_store(&quit, 1);
	for (int i = 1; i <= readers; i++)
		pthread_join(t[i], NULL);
	printf("munmap: %d rounds, %d reader(s) on %d CPUs: %ld read(s) after munmap returned, "
	       "%ld wrong value(s)\n", rounds, readers, cpus, atomic_load(&after_unmap),
	       atomic_load(&wrong));
	return atomic_load(&after_unmap) || atomic_load(&wrong);
}

/* ---- fork and COW ---- */

static volatile u64 *cow;
static atomic_int cow_quit;
static atomic_long cow_foreign, cow_reads;

/* A parent thread on another CPU: it must never see the child's tags. */
static void *cow_reader(void *arg)
{
	pin((int)(intptr_t)arg);
	while (!atomic_load(&cow_quit)) {
		for (int i = 0; i < WORDS; i += 61)
			if ((cow[i] >> 56) == 0xc1)
				atomic_fetch_add(&cow_foreign, 1);
		atomic_fetch_add(&cow_reads, 1);
	}
	return NULL;
}

/* Writes `tag`'s words `n` times and checks them each time; the count of foreign words. */
static long cow_side(u64 tag, int n)
{
	long bad = 0;

	for (int k = 0; k < n; k++) {
		u64 want = tag | (u64)k;

		for (int i = 0; i < WORDS; i++)
			cow[i] = want;
		for (int i = 0; i < WORDS; i++)
			bad += cow[i] != want;
	}
	return bad;
}

static int cow_test(int rounds)
{
	int cpus = online_cpus();
	long parent_bad = 0, child_bad = 0, children = 0;
	pthread_t t;

	if (cpus > MAX_CPUS)
		cpus = MAX_CPUS;
	cow = map(PAGE, PROT_READ | PROT_WRITE);
	pin(0);
	pthread_create(&t, NULL, cow_reader, (void *)(intptr_t)(cpus - 1));
	for (int r = 1; r <= rounds; r++) {
		pid_t pid;
		int st;

		for (int i = 0; i < WORDS; i++)
			cow[i] = 0xb0b0000000000000ULL | (u64)r;
		pid = fork();
		if (pid == 0) {
			long bad;

			pin(cpus > 1 ? 1 : 0);
			/* The parent's bytes before this side wrote, then only its own. */
			bad = cow[0] != (0xb0b0000000000000ULL | (u64)r);
			bad += cow_side(0xc100000000000000ULL, 8);
			_exit(bad > 250 ? 250 : (int)bad);
		}
		if (pid < 0) {
			printf("cow: fork: %s\n", strerror(errno));
			return 1;
		}
		parent_bad += cow_side(0xb100000000000000ULL, 8);
		waitpid(pid, &st, 0);
		if (!WIFEXITED(st) || WEXITSTATUS(st))
			child_bad += WIFEXITED(st) ? WEXITSTATUS(st) : 1000;
		children++;
	}
	atomic_store(&cow_quit, 1);
	pthread_join(t, NULL);
	printf("cow: %ld forks on %d CPUs: parent saw %ld foreign word(s), child %ld, the reader "
	       "%ld in %ld passes\n", children, cpus, parent_bad, child_bad,
	       atomic_load(&cow_foreign), atomic_load(&cow_reads));
	return parent_bad || child_bad || atomic_load(&cow_foreign);
}

int main(int argc, char **argv)
{
	int rounds = argc > 2 ? atoi(argv[2]) : 1000;

	if (argc > 1 && !strcmp(argv[1], "munmap"))
		return munmap_test(rounds);
	if (argc > 1 && !strcmp(argv[1], "cow"))
		return cow_test(rounds);
	printf("usage: munmap munmap|cow [rounds]\n");
	return 2;
}
