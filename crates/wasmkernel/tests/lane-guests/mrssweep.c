// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * Every op0 = 3 MRS encoding at EL0 (op1, CRn, CRm, op2: 16384 of them), each run as 8 copies
 * and a ret from generated code, catching SIGILL. None may end the machine. For each encoding
 * that did not raise SIGILL it prints the name, the fewest counter ticks of 5 calls and x0:
 *   s3_OP1_cN_cM_OP2 ticks T value V
 * and at the end the count of SIGILLs. Pinned to CPU 0. On the native lane the ticks tell how
 * it ran: natively (a few), in the lane's EL1 stub (tens) or through kwemu (hundreds).
 */
#include "guest.h"

#define COPIES 8
#define WORDS (COPIES + 1)
#define COUNT 16384
#define RET 0xd65f03c0u

int main(void)
{
	size_t len = (size_t)COUNT * WORDS * 4;
	u32 *code = map(len, PROT_READ | PROT_WRITE);
	int sigills = 0, other = 0;

	pin(0);
	for (unsigned e = 0; e < COUNT; e++) {
		u32 word = 0xd5380000u | e << 5;      /* op1:CRn:CRm:op2 are bits 18:5, Rt = x0 */

		for (int i = 0; i < COPIES; i++)
			code[e * WORDS + i] = word;
		code[e * WORDS + COPIES] = RET;
	}
	sync_code(code, len);
	if (mprotect(code, len, PROT_READ | PROT_EXEC)) {
		printf("FAIL mprotect: %s\n", strerror(errno));
		return 2;
	}
	catch_faults();
	for (unsigned e = 0; e < COUNT; e++) {
		u64 (*f)(void) = (u64 (*)(void))(code + e * WORDS);
		u64 best = ~0ULL, value = 0;
		int sig = 0;

		for (int k = 0; k < 5 && !sig; k++) {
			u64 t0 = 0, t1 = 0;

			/* The counter reads sit inside: sigsetjmp's own system call is not timed. */
			sig = TRAP(({
				t0 = counter();
				value = f();
				t1 = counter();
			}));
			if (!sig && t1 - t0 < best)
				best = t1 - t0;
		}
		if (sig == SIGILL) {
			sigills++;
			continue;
		}
		if (sig) {
			other++;
			printf("s3_%u_c%u_c%u_%u signal %d\n", e >> 11, e >> 7 & 15, e >> 3 & 15, e & 7, sig);
			continue;
		}
		printf("s3_%u_c%u_c%u_%u ticks %llu value %#llx\n", e >> 11, e >> 7 & 15, e >> 3 & 15,
		       e & 7, (unsigned long long)best, (unsigned long long)value);
	}
	printf("mrssweep: %d encodings, %d SIGILL, %d other signals\n", COUNT, sigills, other);
	return other != 0;
}
