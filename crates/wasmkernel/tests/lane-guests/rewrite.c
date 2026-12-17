// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * An instruction the lane gives to kwemu (mrs x0, midr_el1) runs hot at X; the guest then
 * rewrites X natively to mrs x0, mpidr_el1 with DC CVAU, DSB, IC IVAU, DSB, ISB and runs X
 * again: x0 must be MPIDR's value. Pinned to CPU 0. Exit status 0 when it is.
 */
#include "guest.h"

#define PAGE 4096
#define MRS_MIDR 0xd5380000u     /* mrs x0, midr_el1 */
#define MRS_MPIDR 0xd53800a0u    /* mrs x0, mpidr_el1 */
#define RET 0xd65f03c0u

static void flush_insn(void *p)
{
	__asm__ volatile("dc cvau, %0\n dsb ish\n ic ivau, %0\n dsb ish\n isb" :: "r"(p) : "memory");
}

int main(void)
{
	u32 *x = map(PAGE, PROT_READ | PROT_WRITE | PROT_EXEC);
	u64 (*f)(void) = (u64 (*)(void))x;
	u64 midr, mpidr, first = 0, second;

	pin(0);
	__asm__ volatile("mrs %0, midr_el1" : "=r"(midr));
	__asm__ volatile("mrs %0, mpidr_el1" : "=r"(mpidr));
	x[0] = MRS_MIDR;
	x[1] = RET;
	flush_insn(x);
	for (int i = 0; i < 2000; i++)
		first |= f() ^ midr;
	x[0] = MRS_MPIDR;
	flush_insn(x);
	second = f();
	printf("rewrite: midr %#llx (2000 calls, %s), after the rewrite %#llx, mpidr %#llx: %s\n",
	       (unsigned long long)midr, first ? "some wrong" : "all right",
	       (unsigned long long)second, (unsigned long long)mpidr,
	       second == mpidr && mpidr != midr && !first ? "the new instruction ran" : "WRONG");
	return !(second == mpidr && mpidr != midr && !first);
}
