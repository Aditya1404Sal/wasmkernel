// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * `while (1);` on every online CPU, one thread pinned to each.
 * Prints "spinning on N CPUs" once every thread spins, then never returns.
 */
#include "guest.h"

static atomic_int started;

static void spin(void)
{
	for (;;)
		__asm__ volatile("" ::: "memory");
}

static void *spinner(void *arg)
{
	pin((int)(intptr_t)arg);
	atomic_fetch_add(&started, 1);
	spin();
	return NULL;
}

int main(void)
{
	int cpus = online_cpus();
	pthread_t t;

	for (int i = 1; i < cpus; i++)
		pthread_create(&t, NULL, spinner, (void *)(intptr_t)i);
	pin(0);
	while (atomic_load(&started) < cpus - 1)
		;
	printf("spinning on %d CPUs\n", cpus);
	fflush(stdout);
	spin();
}
