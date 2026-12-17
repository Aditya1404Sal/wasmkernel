// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * __clear_cache for the A64 guests: Zig 0.16's compiler_rt version leaves out the DSB ISH after
 * its IC IVAU loop, so on a real CPU a rewritten instruction can still run stale (kwemu, which
 * tracks code writes itself, never shows it). This is LLVM compiler-rt's sequence; linked as an
 * object, it is used before the library's.
 */
#include <stdint.h>

void __clear_cache(void *start, void *end)
{
	uint64_t ctr, s = (uint64_t)(uintptr_t)start, e = (uint64_t)(uintptr_t)end, a, line;

	__asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
	if (!(ctr >> 28 & 1)) {
		line = 4ULL << (ctr >> 16 & 15);
		for (a = s & ~(line - 1); a < e; a += line)
			__asm__ volatile("dc cvau, %0" :: "r"(a) : "memory");
	}
	__asm__ volatile("dsb ish" ::: "memory");
	if (!(ctr >> 29 & 1)) {
		line = 4ULL << (ctr & 15);
		for (a = s & ~(line - 1); a < e; a += line)
			__asm__ volatile("ic ivau, %0" :: "r"(a) : "memory");
		__asm__ volatile("dsb ish" ::: "memory");
	}
	__asm__ volatile("isb" ::: "memory");
}
