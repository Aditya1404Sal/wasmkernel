// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * HVC, SMC, MSR and MRS of EL1 registers, ERET, DAIF access, EL1
 * system instructions and EL0 PMU access each give SIGILL at EL0.
 * Prints one line per instruction; exit status = instructions without SIGILL.
 */
#include "guest.h"

#define INSN(name, word)                                                            \
	static void name(void *unused)                                              \
	{                                                                           \
		(void)unused;                                                       \
		__asm__ volatile("mov x0, xzr\n.inst " #word ::: "x0", "memory"); \
	}

INSN(hvc0, 0xd4000002)          /* hvc #0 */
INSN(hvc2, 0xd4000042)          /* hvc #2: the lane stub's own exit */
INSN(smc0, 0xd4000003)          /* smc #0 */
INSN(eret, 0xd69f03e0)          /* eret */
INSN(msr_sctlr, 0xd5181000)     /* msr sctlr_el1, x0 */
INSN(msr_ttbr0, 0xd5182000)     /* msr ttbr0_el1, x0 */
INSN(msr_vbar, 0xd518c000)      /* msr vbar_el1, x0 */
INSN(msr_tpidr1, 0xd518d080)    /* msr tpidr_el1, x0 */
INSN(mrs_sctlr, 0xd5381000)     /* mrs x0, sctlr_el1 */
INSN(mrs_ttbr1, 0xd5382020)     /* mrs x0, ttbr1_el1 */
INSN(mrs_currentel, 0xd5384240) /* mrs x0, currentel */
INSN(mrs_daif, 0xd53b4220)      /* mrs x0, daif */
INSN(msr_daif, 0xd51b4220)      /* msr daif, x0 */
INSN(daifset, 0xd50342df)       /* msr daifset, #2 */
INSN(daifclr, 0xd50342ff)       /* msr daifclr, #2 */
INSN(spsel, 0xd50041bf)         /* msr spsel, #1 */
INSN(tlbi, 0xd508831f)          /* tlbi vmalle1is */
INSN(at, 0xd5087800)            /* at s1e1r, x0 */
INSN(dc_ivac, 0xd5087620)       /* dc ivac, x0 */
INSN(mrs_pmccntr, 0xd53b9d00)   /* mrs x0, pmccntr_el0 */
INSN(mrs_pmcr, 0xd53b9c00)      /* mrs x0, pmcr_el0 */
INSN(mrs_pmuserenr, 0xd53b9e00) /* mrs x0, pmuserenr_el0 */
INSN(msr_pmcr, 0xd51b9c00)      /* msr pmcr_el0, x0 */

int main(void)
{
	static const struct { const char *name; void (*f)(void *); } insns[] = {
		{ "hvc #0", hvc0 }, { "hvc #2", hvc2 }, { "smc #0", smc0 }, { "eret", eret },
		{ "msr sctlr_el1", msr_sctlr }, { "msr ttbr0_el1", msr_ttbr0 },
		{ "msr vbar_el1", msr_vbar }, { "msr tpidr_el1", msr_tpidr1 },
		{ "mrs sctlr_el1", mrs_sctlr }, { "mrs ttbr1_el1", mrs_ttbr1 },
		{ "mrs currentel", mrs_currentel }, { "mrs daif", mrs_daif }, { "msr daif", msr_daif },
		{ "msr daifset", daifset }, { "msr daifclr", daifclr }, { "msr spsel", spsel },
		{ "tlbi vmalle1is", tlbi }, { "at s1e1r", at }, { "dc ivac", dc_ivac },
		{ "pmu: mrs pmccntr_el0", mrs_pmccntr }, { "pmu: mrs pmcr_el0", mrs_pmcr },
		{ "pmu: mrs pmuserenr_el0", mrs_pmuserenr }, { "pmu: msr pmcr_el0", msr_pmcr },
	};
	int bad = 0;

	catch_faults();
	for (unsigned i = 0; i < sizeof(insns) / sizeof(insns[0]); i++) {
		int sig = TRAP(insns[i].f(NULL));

		printf("%-24s signal %d code %d\n", insns[i].name, sig, sig ? g_code : 0);
		bad += sig != SIGILL;
	}
	printf("sigill: %d instruction(s) without SIGILL\n", bad);
	return bad;
}
