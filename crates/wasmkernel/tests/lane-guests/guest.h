// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/* Helpers of the native lane's test guests: catch a fault, pin a thread, read the counter. */
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint64_t u64;
typedef uint32_t u32;

/* The last caught signal of this thread, and where to go back to. */
static __thread sigjmp_buf g_jmp;
static __thread volatile int g_sig, g_code;
static __thread volatile u64 g_addr;
static __thread volatile int g_armed;

static __attribute__((unused)) void g_on_signal(int sig, siginfo_t *si, void *uc)
{
	(void)uc;
	if (!g_armed) {
		/* Not ours: die with it. */
		signal(sig, SIG_DFL);
		raise(sig);
		return;
	}
	g_sig = sig;
	g_code = si->si_code;
	g_addr = (u64)(uintptr_t)si->si_addr;
	g_armed = 0;
	siglongjmp(g_jmp, 1);
}

static __attribute__((unused)) void catch_faults(void)
{
	static const int sigs[] = { SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGTRAP };
	struct sigaction sa;

	memset(&sa, 0, sizeof(sa));
	sa.sa_sigaction = g_on_signal;
	sa.sa_flags = SA_SIGINFO | SA_NODEFER;
	sigemptyset(&sa.sa_mask);
	for (unsigned i = 0; i < sizeof(sigs) / sizeof(sigs[0]); i++)
		sigaction(sigs[i], &sa, NULL);
}

/* Runs f(arg): 0, or the signal it raised (g_code and g_addr tell more). */
#define TRAP(call)                                                    \
	({                                                            \
		int r_ = 0;                                           \
		g_sig = 0;                                            \
		if (sigsetjmp(g_jmp, 1) == 0) {                       \
			g_armed = 1;                                  \
			call;                                         \
			g_armed = 0;                                  \
		} else {                                              \
			r_ = g_sig;                                   \
		}                                                     \
		r_;                                                   \
	})

/* Pins the calling thread to `cpu`, or ends the program (status 2): a test needs its CPUs. */
static __attribute__((unused)) void pin(int cpu)
{
	cpu_set_t set;

	CPU_ZERO(&set);
	CPU_SET(cpu, &set);
	if (sched_setaffinity(0, sizeof(set), &set)) {
		printf("FAIL pin to CPU %d: %s\n", cpu, strerror(errno));
		fflush(stdout);
		_exit(2);
	}
}

static __attribute__((unused)) int online_cpus(void)
{
	long n = sysconf(_SC_NPROCESSORS_ONLN);

	return n < 1 ? 1 : (int)n;
}

static inline __attribute__((unused)) u64 counter(void)
{
	u64 v;

	__asm__ volatile("isb; mrs %0, cntvct_el0" : "=r"(v) :: "memory");
	return v;
}

/*
 * Makes code written at [p, p + len) visible to instruction fetch on every CPU: the full
 * sequence, since Zig's __builtin___clear_cache leaves out the DSB after IC IVAU.
 */
static __attribute__((unused)) void sync_code(void *p, size_t len)
{
	u64 ctr, s = (u64)(uintptr_t)p, e = s + len, a, line;

	__asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
	line = 4ULL << (ctr >> 16 & 15);
	for (a = s & ~(line - 1); a < e; a += line)
		__asm__ volatile("dc cvau, %0" :: "r"(a) : "memory");
	__asm__ volatile("dsb ish" ::: "memory");
	line = 4ULL << (ctr & 15);
	for (a = s & ~(line - 1); a < e; a += line)
		__asm__ volatile("ic ivau, %0" :: "r"(a) : "memory");
	__asm__ volatile("dsb ish\n isb" ::: "memory");
}

/* An anonymous mapping of `len` bytes, or exits. */
static __attribute__((unused)) void *map(size_t len, int prot)
{
	void *p = mmap(NULL, len, prot, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);

	if (p == MAP_FAILED) {
		printf("FAIL mmap %zu: %s\n", len, strerror(errno));
		exit(2);
	}
	return p;
}
