// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * A heap that outgrows the lane's shadow pool. Touches PAGES pages, one at the
 * start of each 2 MiB of a large reservation (so each needs its own last-level table), writes
 * every byte, then checks every byte twice.
 * usage: bigheap [PAGES] (default 16384: 64 MiB). Exit status 0 when every byte was right.
 */
#include "guest.h"

#define PAGE 4096
#define STRIDE (2UL << 20)

static unsigned char byte_of(unsigned long page, unsigned long i)
{
	return (unsigned char)(page * 131 + i * 7 + (page >> 8) + 1);
}

int main(int argc, char **argv)
{
	unsigned long pages = argc > 1 ? strtoul(argv[1], NULL, 0) : 16384, wrong = 0;
	unsigned char *base = mmap(NULL, pages * STRIDE, PROT_READ | PROT_WRITE,
				   MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);

	if (base == MAP_FAILED) {
		printf("bigheap: mmap %lu MiB: %s\n", pages * STRIDE >> 20, strerror(errno));
		return 2;
	}
	for (unsigned long p = 0; p < pages; p++) {
		unsigned char *q = base + p * STRIDE;

		for (unsigned long i = 0; i < PAGE; i++)
			q[i] = byte_of(p, i);
	}
	for (int pass = 0; pass < 2; pass++)
		for (unsigned long p = 0; p < pages; p++) {
			volatile unsigned char *q = base + p * STRIDE;

			for (unsigned long i = 0; i < PAGE; i++)
				wrong += q[i] != byte_of(p, i);
		}
	printf("bigheap: %lu pages (%lu MiB) in 2 MiB strides over %lu GiB, checked twice: %lu wrong byte(s)\n",
	       pages, pages * PAGE >> 20, pages * STRIDE >> 30, wrong);
	return wrong != 0;
}
