// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * A load, a store and a jump to addresses the kernel never mapped,
 * to the upper half (the stub's range) and at or above 2^48 each give SIGSEGV.
 * Prints one line per case; exit status = cases without SIGSEGV.
 */
#include "guest.h"

static void load(void *a) { (void)*(volatile u64 *)a; }
static void store(void *a) { *(volatile u64 *)a = 0x5a5a5a5a5a5a5a5aULL; }
static void jump(void *a) { ((void (*)(void))a)(); }

/* An address that mincore says is not mapped, from a list that never was. */
static int unmapped(u64 a)
{
	unsigned char v;

	return mincore((void *)(uintptr_t)(a & ~0xfffULL), 4096, &v) != 0 && errno == ENOMEM;
}

int main(void)
{
	/* Upper half: TTBR1's start, the lane's stub, EL1 tables and data pages, the top page. */
	static const u64 addrs[] = {
		0x8,                       /* the NULL page */
		0x000000dead000000ULL,     /* user range, never mapped */
		0x00007ff000000000ULL,
		0xffff000000000000ULL,     /* TTBR1's range */
		0xffff000100000000ULL,     /* the lane's stub (host IPA 4 GiB) */
		0xffff000100004000ULL,     /* its EL1 tables */
		0xffff000100008000ULL,     /* CPU 0's data page */
		0xffff800000000000ULL,
		0xfffffffffffff000ULL,
		0x0001000000000000ULL,     /* 2^48 */
		0x0008000000000000ULL,
		0x0080000000000000ULL,     /* bit 55: the upper half for a data access */
		0x00ff000000000000ULL,
		0x8000000000000000ULL,
	};
	static const struct { const char *name; void (*f)(void *); } kinds[] = {
		{ "load", load }, { "store", store }, { "jump", jump },
	};
	int bad = 0;

	catch_faults();
	for (unsigned i = 0; i < sizeof(addrs) / sizeof(addrs[0]); i++) {
		u64 a = addrs[i];

		if (a < (1ULL << 48) && !unmapped(a)) {
			printf("skip %#llx: mapped\n", (unsigned long long)a);
			bad++;
			continue;
		}
		for (unsigned k = 0; k < 3; k++) {
			int sig = TRAP(kinds[k].f((void *)(uintptr_t)a));

			printf("%-5s %#018llx: signal %d code %d\n", kinds[k].name, (unsigned long long)a, sig,
			       sig ? g_code : 0);
			bad += sig != SIGSEGV;
		}
	}
	printf("segv: %d case(s) without SIGSEGV\n", bad);
	return bad;
}
