// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * Shootdown stress: one thread per online CPU maps, touches and unmaps its own
 * ranges and reads everyone's, while a thread forks children that read and write their copies.
 * Each slot keeps its own address range (a PROT_NONE reservation), so a read through a slot
 * sees 0, that slot's bytes, or a fault; anything else is a stale read. A read that began
 * and ended while the slot was gone (after its unmap returned) must fault.
 * usage: stress SECONDS. Exit status 0 when nothing was wrong.
 */
#include <sys/wait.h>
#include "guest.h"

#define PAGE 4096
#define MAX_CPUS 16
#define SLOTS_PER 4
#define SLOT_PAGES 16
#define SLOT_BYTES (SLOT_PAGES * PAGE)
#define NSLOTS (MAX_CPUS * SLOTS_PER)

enum { BUSY = 0, MAPPED = 1, GONE = 2 };

static char *base;
static _Atomic u64 state[NSLOTS];        /* gen << 2 | kind */
static atomic_int quit;
static atomic_long maps, unmaps, reads, faults, foreign, after_gone, forks, child_bad;
static int nslots;

static u64 word_of(int slot, u64 gen) { return 0x57ULL << 56 | (u64)slot << 40 | (gen & 0xffffffffffULL); }
static int legit(int slot, u64 v) { return v == 0 || (v >> 56 == 0x57 && (int)((v >> 40) & 0xffff) == slot); }
static u64 *slot_va(int slot) { return (u64 *)(base + (size_t)slot * SLOT_BYTES); }

/* xorshift64 */
static u64 next(u64 *s)
{
	*s ^= *s << 13;
	*s ^= *s >> 7;
	*s ^= *s << 17;
	return *s;
}

static void replace(int slot, int prot)
{
	if (mmap(slot_va(slot), SLOT_BYTES, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED | MAP_NORESERVE,
		 -1, 0) == MAP_FAILED) {
		printf("FAIL mmap fixed: %s\n", strerror(errno));
		exit(2);
	}
}

static void map_slot(int slot, u64 *rng)
{
	u64 gen = (atomic_load(&state[slot]) >> 2) + 1;
	int pages = 1 + (int)(next(rng) % SLOT_PAGES);
	u64 *p = slot_va(slot), w = word_of(slot, gen);

	atomic_store(&state[slot], gen << 2 | BUSY);
	replace(slot, PROT_READ | PROT_WRITE);
	for (int i = 0; i < pages * PAGE / 8; i++)
		p[i] = w;
	atomic_store(&state[slot], gen << 2 | MAPPED);
	atomic_fetch_add(&maps, 1);
}

static void unmap_slot(int slot, u64 *rng)
{
	u64 s = atomic_load(&state[slot]);

	switch (next(rng) % 4) {
	case 0:
		mprotect(slot_va(slot), SLOT_BYTES, PROT_READ);
		break;
	case 1:
		madvise(slot_va(slot), SLOT_BYTES, MADV_DONTNEED);
		break;
	}
	replace(slot, PROT_NONE);
	atomic_store(&state[slot], (s >> 2) << 2 | GONE);
	atomic_fetch_add(&unmaps, 1);
}

/* One read of a random word of `slot`, judged against its state before and after. */
static void read_slot(int slot, u64 *rng)
{
	volatile u64 *p = slot_va(slot);
	unsigned w = (unsigned)(next(rng) % (SLOT_BYTES / 8));
	u64 s1 = atomic_load_explicit(&state[slot], memory_order_acquire), s2, v = 0;
	int sig;

	if ((s1 & 3) == BUSY)
		return;
	sig = TRAP(v = p[w]);
	atomic_thread_fence(memory_order_acquire);
	s2 = atomic_load_explicit(&state[slot], memory_order_acquire);
	atomic_fetch_add(&reads, 1);
	if (sig) {
		atomic_fetch_add(&faults, 1);
		return;
	}
	if (!legit(slot, v))
		atomic_fetch_add(&foreign, 1);
	if (s1 == s2 && (s1 & 3) == GONE)
		atomic_fetch_add(&after_gone, 1);
}

static void *worker(void *arg)
{
	int me = (int)(intptr_t)arg;
	u64 rng = 0x9e3779b97f4a7c15ULL * (u64)(me + 1);

	pin(me);
	while (!atomic_load(&quit)) {
		int own = me * SLOTS_PER + (int)(next(&rng) % SLOTS_PER);

		if ((atomic_load(&state[own]) & 3) == MAPPED)
			unmap_slot(own, &rng);
		else
			map_slot(own, &rng);
		for (int i = 0; i < 64; i++)
			read_slot((int)(next(&rng) % (u64)nslots), &rng);
	}
	return NULL;
}

/* A child reads its copies of the slots and writes its own bytes into one it owns now. */
static int child(u64 seed)
{
	u64 rng = seed | 1;
	int bad = 0;

	for (int i = 0; i < 256; i++) {
		int slot = (int)(next(&rng) % (u64)nslots);
		volatile u64 *p = slot_va(slot);
		u64 v = 0;

		if (TRAP(v = p[next(&rng) % (SLOT_BYTES / 8)]) == 0 && !legit(slot, v))
			bad++;
	}
	for (int slot = 0; slot < nslots; slot++) {
		u64 *p = slot_va(slot), w = word_of(slot, 0xfffff);

		if ((atomic_load(&state[slot]) & 3) != MAPPED)
			continue;
		if (TRAP(({
			    for (int i = 0; i < PAGE / 8; i++)
				    p[i] = w;
			    for (int i = 0; i < PAGE / 8; i++)
				    bad += p[i] != w;
		    })) == 0)
			break;
	}
	return bad;
}

static void *forker(void *arg)
{
	(void)arg;
	while (!atomic_load(&quit)) {
		pid_t pid = fork();
		int st;

		if (pid == 0)
			_exit(child(counter()));
		if (pid < 0) {
			atomic_fetch_add(&child_bad, 1);
			continue;
		}
		waitpid(pid, &st, 0);
		atomic_fetch_add(&forks, 1);
		if (!WIFEXITED(st) || WEXITSTATUS(st))
			atomic_fetch_add(&child_bad, 1);
	}
	return NULL;
}

int main(int argc, char **argv)
{
	int secs = argc > 1 ? atoi(argv[1]) : 10, cpus = online_cpus();
	pthread_t t[MAX_CPUS], f;
	u64 freq, t0;

	if (cpus > MAX_CPUS)
		cpus = MAX_CPUS;
	nslots = cpus * SLOTS_PER;
	base = mmap(NULL, (size_t)NSLOTS * SLOT_BYTES, PROT_NONE,
		    MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
	if (base == MAP_FAILED)
		return 2;
	catch_faults();
	__asm__ volatile("mrs %0, cntfrq_el0" : "=r"(freq));
	t0 = counter();
	for (int i = 1; i < cpus; i++)
		pthread_create(&t[i], NULL, worker, (void *)(intptr_t)i);
	pthread_create(&f, NULL, forker, NULL);
	{
		pthread_t self;

		/* CPU 0's worker runs here until the time is up. */
		pthread_create(&self, NULL, worker, (void *)(intptr_t)0);
		while (counter() - t0 < (u64)secs * freq)
			usleep(100000);
		atomic_store(&quit, 1);
		pthread_join(self, NULL);
	}
	for (int i = 1; i < cpus; i++)
		pthread_join(t[i], NULL);
	pthread_join(f, NULL);
	printf("stress: %d s on %d CPUs: maps %ld, unmaps %ld, reads %ld, faults %ld, forks %ld; "
	       "stale reads %ld, reads in a gone window %ld, bad children %ld\n", secs, cpus,
	       atomic_load(&maps), atomic_load(&unmaps), atomic_load(&reads), atomic_load(&faults),
	       atomic_load(&forks), atomic_load(&foreign), atomic_load(&after_gone),
	       atomic_load(&child_bad));
	return atomic_load(&foreign) || atomic_load(&after_gone) || atomic_load(&child_bad);
}
