// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * A write to a read-only page, a jump into a page without exec,
 * a read of an execute-only page, PROT_NONE, mprotect down and up, a munmapped page: each
 * gives what the kernel says. Prints one line per case: the signal and code, or the value.
 */
#include "guest.h"

#define PAGE 4096
#define RET 0xd65f03c0u          /* ret */
#define MOV_X0_42 0xd2800540u    /* mov x0, #42 */

static volatile u64 got;

static void load(void *a) { got = *(volatile u64 *)a; }
static void store(void *a) { *(volatile u64 *)a = 0x1122334455667788ULL; }
static void call(void *a) { got = ((u64 (*)(void))a)(); }

static void report(const char *what, int sig)
{
	if (sig)
		printf("%-34s signal %d code %d\n", what, sig, g_code);
	else
		printf("%-34s ok %#llx\n", what, (unsigned long long)got);
}

/* A page holding `mov x0, #42; ret`, then mprotect'ed to `prot`. */
static u32 *code_page(int prot)
{
	u32 *p = map(PAGE, PROT_READ | PROT_WRITE);

	p[0] = MOV_X0_42;
	p[1] = RET;
	sync_code(p, 8);
	if (mprotect(p, PAGE, prot))
		printf("FAIL mprotect %d: %s\n", prot, strerror(errno));
	return p;
}

int main(void)
{
	u64 *ro, *rw, *none, *gone;
	u32 *nx, *xo, *rx;

	catch_faults();

	ro = map(PAGE, PROT_READ | PROT_WRITE);
	ro[0] = 7;
	mprotect(ro, PAGE, PROT_READ);
	got = 0;
	report("read-only: read", TRAP(load(ro)));
	report("read-only: write", TRAP(store(ro)));
	report("read-only: exec", TRAP(call(ro)));

	nx = code_page(PROT_READ | PROT_WRITE);
	report("read-write, no exec: read", TRAP(load(nx)));
	report("read-write, no exec: exec", TRAP(call(nx)));

	rx = code_page(PROT_READ | PROT_EXEC);
	report("read-exec: exec", TRAP(call(rx)));
	report("read-exec: read", TRAP(load(rx)));
	report("read-exec: write", TRAP(store(rx)));

	xo = code_page(PROT_EXEC);
	report("exec-only: exec", TRAP(call(xo)));
	report("exec-only: read", TRAP(load(xo)));
	report("exec-only: write", TRAP(store(xo)));

	report("main's text: write", TRAP(store((void *)(uintptr_t)main)));

	none = map(PAGE, PROT_NONE);
	report("PROT_NONE: read", TRAP(load(none)));
	report("PROT_NONE: write", TRAP(store(none)));
	report("PROT_NONE: exec", TRAP(call(none)));

	/* mprotect down and up on a page whose entry the CPU holds. */
	rw = map(PAGE, PROT_READ | PROT_WRITE);
	rw[0] = 1;
	report("read-write: write", TRAP(store(rw)));
	mprotect(rw, PAGE, PROT_READ);
	report("mprotect to read-only: write", TRAP(store(rw)));
	report("mprotect to read-only: read", TRAP(load(rw)));
	mprotect(rw, PAGE, PROT_NONE);
	report("mprotect to none: read", TRAP(load(rw)));
	mprotect(rw, PAGE, PROT_READ | PROT_WRITE);
	report("mprotect back to read-write: write", TRAP(store(rw)));
	report("mprotect back to read-write: read", TRAP(load(rw)));

	/* A page made executable after it ran as data, and back. */
	mprotect(nx, PAGE, PROT_READ | PROT_EXEC);
	report("mprotect no exec to exec: exec", TRAP(call(nx)));
	mprotect(nx, PAGE, PROT_READ | PROT_WRITE);
	report("mprotect exec to no exec: exec", TRAP(call(nx)));

	gone = map(PAGE, PROT_READ | PROT_WRITE);
	gone[0] = 9;
	report("before munmap: read", TRAP(load(gone)));
	munmap(gone, PAGE);
	report("after munmap: read", TRAP(load(gone)));
	report("after munmap: write", TRAP(store(gone)));
	return 0;
}
