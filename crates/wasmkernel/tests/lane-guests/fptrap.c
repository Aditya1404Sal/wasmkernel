// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * A guest that sets FPCR's trap-enable bits (IOE, DZE, OFE, UFE, IXE, IDE) and then raises each
 * FP exception. kwemu keeps none of those bits; on the native lane the CPU may trap (EC 0x2C),
 * which must become an event the kernel handles, never a machine end.
 * Prints each operation's result, signal and FPSR; exit status 0.
 */
#include "guest.h"

#define TRAPS (1u << 8 | 1u << 9 | 1u << 10 | 1u << 11 | 1u << 12 | 1u << 15)

static u64 get_fpcr(void) { u64 v; __asm__ volatile("mrs %0, fpcr" : "=r"(v)); return v; }
static u64 get_fpsr(void) { u64 v; __asm__ volatile("mrs %0, fpsr" : "=r"(v)); return v; }
static void set_fpcr(u64 v) { __asm__ volatile("msr fpcr, %0" :: "r"(v)); }
static void set_fpsr(u64 v) { __asm__ volatile("msr fpsr, %0" :: "r"(v)); }

static volatile double a, b, r;

static void op(const char *name, double x, double y, int div)
{
	u64 bits;
	int sig;

	a = x;
	b = y;
	r = 0;
	set_fpsr(0);
	sig = TRAP(r = div ? a / b : a * b);
	memcpy(&bits, (const void *)&r, 8);
	printf("%-10s result %#018llx signal %d code %d fpsr %#llx\n", name, (unsigned long long)bits,
	       sig, sig ? g_code : 0, (unsigned long long)get_fpsr());
}

int main(void)
{
	u64 before = get_fpcr(), after;

	catch_faults();
	set_fpcr(before | TRAPS);
	after = get_fpcr();
	/* Whether the trap bits stick differs by engine: the CPU keeps them, kwemu does not. */
	printf("fpcr: trap bits %s\n", (after & TRAPS) ? "kept by the CPU" : "not kept");
	op("divzero", 1.0, 0.0, 1);
	op("invalid", 0.0, 0.0, 1);
	op("overflow", 1e308, 1e308, 0);
	op("underflow", 1e-308, 1e-308, 0);
	op("inexact", 1.0, 3.0, 1);
	op("exact", 6.0, 3.0, 1);
	set_fpcr(before);
	printf("fptrap: done\n");
	return 0;
}
