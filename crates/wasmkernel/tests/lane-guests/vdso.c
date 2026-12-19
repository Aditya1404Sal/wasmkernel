// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

/*
 * The vDSO against the system call.
 *   agree ROUNDS: syscall <= vDSO <= syscall, within one counter tick, for 6 clocks, ROUNDS
 *     rounds spread over every online CPU.
 *   count N: N vDSO calls per clock with the clock system calls refused (seccomp): how many
 *     reached the system call, and the clock mode in the data page.
 *   musl N: AT_SYSINFO_EHDR is [vdso], musl's clock_gettime works, and with the system call
 *     refused how many of N calls fail.
 *   signals: a handler returns through the vDSO's __kernel_rt_sigreturn, musl's restorer
 *     and [sigpage] (no SA_RESTORER), and each return restores the frame.
 *   timens N: a child in a new time namespace reads offset clocks through the vDSO and the
 *     system call; N rounds of agreement there, then N vDSO calls with the system call refused.
 *   loop FILE: a thread per CPU reads 4 clocks, by vDSO and system call in turn, until FILE
 *     exists: no read is behind its thread's last one or the latest of any CPU.
 * Exit status 0 when nothing was wrong (count: when no call failed otherwise).
 */
#include <elf.h>
#include <fcntl.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <sys/auxv.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <ucontext.h>
#include "guest.h"

#ifndef CLONE_NEWTIME
#define CLONE_NEWTIME 0x00000080
#endif

#define NCLK 6
#define PAGE 4096
#define SEC 1000000000LL
/* The errno a refused clock system call returns: no clock call returns it otherwise. */
#define REFUSED EHWPOISON
/* VDSO_CLOCKMODE_TIMENS; NONE is 0 and the lane's ARCHTIMER 1. */
#define MODE_TIMENS 0x7fffffff
/* vdso_time_data: the 24-byte time map, then clock_data[0] {u32 seq; s32 clock_mode}. */
#define MODE_OFFSET 28

static const clockid_t clocks[NCLK] = { CLOCK_REALTIME, CLOCK_MONOTONIC, CLOCK_BOOTTIME,
					CLOCK_MONOTONIC_RAW, CLOCK_REALTIME_COARSE,
					CLOCK_MONOTONIC_COARSE };
static const char *const names[NCLK] = { "REALTIME", "MONOTONIC", "BOOTTIME", "MONOTONIC_RAW",
					 "REALTIME_COARSE", "MONOTONIC_COARSE" };

typedef int (*gettime_fn)(clockid_t, struct timespec *);
typedef int (*gettod_fn)(struct timeval *, void *);

static long long ns(const struct timespec *t)
{
	return t->tv_sec * SEC + t->tv_nsec;
}

static u64 cntfrq(void)
{
	u64 v;

	__asm__ volatile("mrs %0, cntfrq_el0" : "=r"(v));
	return v;
}

/* One counter tick in ns, rounded up. */
static long long tick_ns(void)
{
	u64 f = cntfrq();

	return f ? (long long)((SEC + f - 1) / f) : SEC;
}

/* The start and end of the mapping named `name` in /proc/self/maps. */
static int find_map(const char *name, unsigned long *start, unsigned long *end)
{
	char line[512];
	FILE *f = fopen("/proc/self/maps", "r");
	int found = 0;

	if (!f)
		return 0;
	while (!found && fgets(line, sizeof(line), f))
		if (strstr(line, name) && sscanf(line, "%lx-%lx", start, end) == 2)
			found = 1;
	fclose(f);
	return found;
}

/* The vDSO's symbol `name` through its PT_DYNAMIC and DT_HASH, or NULL. */
static void *vdso_sym(const char *name)
{
	const Elf64_Ehdr *eh = (const Elf64_Ehdr *)getauxval(AT_SYSINFO_EHDR);
	const Elf64_Phdr *ph;
	const Elf64_Dyn *dyn = NULL;
	const Elf64_Sym *sym = NULL;
	const Elf32_Word *hash = NULL;
	const char *str = NULL;
	uintptr_t base = 0;
	int have_base = 0;

	if (!eh)
		return NULL;
	ph = (const Elf64_Phdr *)((const char *)eh + eh->e_phoff);
	for (int i = 0; i < eh->e_phnum; i++) {
		if (ph[i].p_type == PT_LOAD && !have_base) {
			base = (uintptr_t)eh + ph[i].p_offset - ph[i].p_vaddr;
			have_base = 1;
		} else if (ph[i].p_type == PT_DYNAMIC) {
			dyn = (const Elf64_Dyn *)((const char *)eh + ph[i].p_offset);
		}
	}
	for (; have_base && dyn && dyn->d_tag != DT_NULL; dyn++) {
		if (dyn->d_tag == DT_SYMTAB)
			sym = (const Elf64_Sym *)(base + dyn->d_un.d_ptr);
		else if (dyn->d_tag == DT_STRTAB)
			str = (const char *)(base + dyn->d_un.d_ptr);
		else if (dyn->d_tag == DT_HASH)
			hash = (const Elf32_Word *)(base + dyn->d_un.d_ptr);
	}
	if (!sym || !str || !hash)
		return NULL;
	for (Elf32_Word i = 0; i < hash[1]; i++)
		if (sym[i].st_shndx != SHN_UNDEF && !strcmp(str + sym[i].st_name, name))
			return (void *)(base + sym[i].st_value);
	return NULL;
}

static gettime_fn vgettime;
static gettod_fn vgettod;

/* The vDSO's clock calls, or exit 2. */
static void need_vdso(void)
{
	vgettime = (gettime_fn)vdso_sym("__kernel_clock_gettime");
	vgettod = (gettod_fn)vdso_sym("__kernel_gettimeofday");
	if (!vgettime || !vgettod) {
		printf("FAIL no vDSO clock calls (AT_SYSINFO_EHDR %#lx)\n", getauxval(AT_SYSINFO_EHDR));
		exit(2);
	}
}

static long sys_gettime(clockid_t c, struct timespec *t)
{
	return syscall(SYS_clock_gettime, c, t);
}

static const char *mode_name(int m)
{
	switch (m) {
	case 0:
		return "the system call";
	case 1:
		return "the counter";
	case MODE_TIMENS:
		return "a time namespace";
	default:
		return "unknown";
	}
}

/* The clock mode of [vvar]'s page `page`, as the kernel wrote it; -1 without [vvar]. */
static int vvar_mode(int page)
{
	unsigned long s, e;

	if (!find_map("[vvar]", &s, &e))
		return -1;
	return *(volatile int *)(s + (unsigned long)page * PAGE + MODE_OFFSET);
}

/* From now on clock_gettime and gettimeofday system calls fail with REFUSED, or exit 2. */
static void refuse_clock_calls(void)
{
	struct sock_filter f[] = {
		BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
		BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_clock_gettime, 2, 0),
		BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_gettimeofday, 1, 0),
		BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
		BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | REFUSED),
	};
	struct sock_fprog p = { sizeof(f) / sizeof(f[0]), f };
	struct timespec t;

	if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) || prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &p)) {
		printf("FAIL seccomp: %s\n", strerror(errno));
		exit(2);
	}
	if (sys_gettime(CLOCK_MONOTONIC, &t) != -1 || errno != REFUSED) {
		printf("FAIL seccomp does not refuse clock_gettime\n");
		exit(2);
	}
}

/* ---- agree ---- */

struct order {
	long beyond, within;
	long long early, late; /* most ns the vDSO read before the call before it, after the one after */
};

/* One syscall, vDSO, syscall round on clock `c`: -1 on an error, else 0 and `o` updated. */
static int round_on(clockid_t c, long long tick, struct order *o, char *first, size_t len,
		    const char *what)
{
	struct timespec a, b, d;
	long long early, late, off;

	if (sys_gettime(c, &a) | vgettime(c, &b) | sys_gettime(c, &d))
		return -1;
	early = ns(&a) - ns(&b);
	late = ns(&b) - ns(&d);
	off = early > late ? early : late;
	if (early > o->early)
		o->early = early;
	if (late > o->late)
		o->late = late;
	if (off > tick) {
		if (!o->beyond++ && !*first)
			snprintf(first, len, ", first %s: %lld %lld %lld", what, ns(&a), ns(&b), ns(&d));
	} else if (off > 0) {
		o->within++;
	}
	return 0;
}

static int agree(long rounds)
{
	struct order o[NCLK] = { 0 };
	long long tick = tick_ns();
	long beyond = 0, errors = 0;
	int cpus = online_cpus();
	char first[200] = "";

	need_vdso();
	for (long r = 0; r < rounds; r++) {
		if (r % 1000 == 0)
			pin((int)(r / 1000 % cpus));
		for (int c = 0; c < NCLK; c++)
			errors += round_on(clocks[c], tick, &o[c], first, sizeof(first), names[c]) != 0;
	}
	for (int c = 0; c < NCLK; c++) {
		printf("agree: %s: %ld beyond one tick, %ld within it; the vDSO at most %lld ns early, "
		       "%lld ns late\n",
		       names[c], o[c].beyond, o[c].within, o[c].early, o[c].late);
		beyond += o[c].beyond;
	}
	printf("agree: %ld rounds of 6 clocks on %d CPUs, tick %lld ns (%llu Hz): %ld beyond one tick, "
	       "%ld errors%s\n",
	       rounds, cpus, tick, (unsigned long long)cntfrq(), beyond, errors, first);
	return beyond || errors;
}

/* ---- count ---- */

static int count(long n)
{
	long reached[NCLK + 1] = { 0 }, total = 0, other = 0;
	int mode;

	need_vdso();
	mode = vvar_mode(0);
	refuse_clock_calls();
	for (int c = 0; c <= NCLK; c++) {
		for (long i = 0; i < n; i++) {
			struct timespec t;
			struct timeval tv;
			int r = c < NCLK ? vgettime(clocks[c], &t) : vgettod(&tv, NULL);

			if (r == -REFUSED)
				reached[c]++;
			else if (r)
				other++;
		}
		printf("count: %s: %ld of %ld reached the system call\n",
		       c < NCLK ? names[c] : "gettimeofday", reached[c], n);
		total += reached[c];
	}
	printf("count: clock mode %d (%s)\n", mode, mode_name(mode));
	printf("count: %ld of %ld vDSO calls reached the system call, %ld other errors\n", total,
	       n * (NCLK + 1), other);
	return other != 0;
}

/* ---- musl ---- */

static int musl(long n)
{
	unsigned long ehdr = getauxval(AT_SYSINFO_EHDR), vs = 0, ve = 0;
	int at = ehdr && find_map("[vdso]", &vs, &ve) && ehdr == vs;
	struct timespec t0, t1;
	int ran = !clock_gettime(CLOCK_MONOTONIC, &t0);
	long failed = 0;
	int st = 0;
	pid_t p;

	usleep(2000);
	ran = ran && !clock_gettime(CLOCK_MONOTONIC, &t1) && ns(&t1) - ns(&t0) >= 2000000;
	printf("musl: AT_SYSINFO_EHDR is the start of [vdso]: %s\n", at ? "yes" : "no");
	printf("musl: clock_gettime(CLOCK_MONOTONIC) advanced over usleep(2000): %s\n", ran ? "yes" : "no");
	fflush(stdout);
	p = fork();
	if (p == 0) {
		refuse_clock_calls();
		for (long i = 0; i < n; i++)
			failed += clock_gettime(CLOCK_MONOTONIC, &t1) != 0;
		printf("musl: with the clock system calls refused, %ld of %ld clock_gettime calls failed\n",
		       failed, n);
		fflush(stdout);
		_exit(0);
	}
	if (p < 0 || waitpid(p, &st, 0) != p || st) {
		printf("FAIL the refused child: %d\n", st);
		return 1;
	}
	return !(at && ran);
}

/* ---- signals ---- */

/* The kernel's sigaction (rt_sigaction), as arm64 lays it out. */
struct ksigaction {
	void (*handler)(int, siginfo_t *, void *);
	unsigned long flags;
	void (*restorer)(void);
	unsigned long mask;
};

#define SA_RESTORER_ 0x04000000UL
/* What a handler writes into the frame's x0: the interrupted tgkill returns it after rt_sigreturn. */
#define MAGIC 0x5ee

static volatile unsigned long g_lr;
static volatile int g_blocked;

static void on_usr1(int sig, siginfo_t *si, void *uc)
{
	sigset_t now;

	(void)sig;
	(void)si;
	g_lr = (unsigned long)__builtin_return_address(0);
	sigprocmask(SIG_BLOCK, NULL, &now);
	g_blocked = sigismember(&now, SIGUSR2);
	((ucontext_t *)uc)->uc_mcontext.regs[0] = MAGIC;
}

/* Raises SIGUSR1 with the handler installed as `how`; 0 when it returned where `want` says. */
static int one_return(const char *how, unsigned long want, const char *where)
{
	long x0;
	sigset_t after;
	int ok;

	g_lr = 0;
	g_blocked = 0;
	x0 = syscall(SYS_tgkill, getpid(), gettid(), SIGUSR1);
	sigprocmask(SIG_BLOCK, NULL, &after);
	ok = g_lr == want && x0 == MAGIC && g_blocked && !sigismember(&after, SIGUSR2);
	printf("signals: %s: returned through %s, x0 %#lx after the return, SIGUSR2 blocked inside %s, "
	       "after %s: %s\n",
	       how, g_lr == want ? where : "somewhere else", x0, g_blocked ? "yes" : "no",
	       sigismember(&after, SIGUSR2) ? "yes" : "no", ok ? "ok" : "FAIL");
	return !ok;
}

static int signals(void)
{
	unsigned long vrt = (unsigned long)vdso_sym("__kernel_rt_sigreturn"), sp = 0, se = 0;
	struct ksigaction k = { on_usr1, SA_SIGINFO, NULL, 1UL << (SIGUSR2 - 1) }, old;
	struct sigaction sa;
	int bad = 0;

	if (!vrt || !find_map("[sigpage]", &sp, &se)) {
		printf("FAIL no __kernel_rt_sigreturn (%#lx) or [sigpage] (%#lx)\n", vrt, sp);
		return 2;
	}
	k.flags = SA_SIGINFO | SA_RESTORER_;
	k.restorer = (void (*)(void))vrt;
	syscall(SYS_rt_sigaction, SIGUSR1, &k, NULL, 8);
	bad += one_return("SA_RESTORER the vDSO's __kernel_rt_sigreturn", vrt, "__kernel_rt_sigreturn");

	memset(&sa, 0, sizeof(sa));
	sa.sa_sigaction = on_usr1;
	sa.sa_flags = SA_SIGINFO;
	sigemptyset(&sa.sa_mask);
	sigaddset(&sa.sa_mask, SIGUSR2);
	sigaction(SIGUSR1, &sa, NULL);
	syscall(SYS_rt_sigaction, SIGUSR1, NULL, &old, 8);
	bad += one_return("SA_RESTORER musl's", (old.flags & SA_RESTORER_) ? (unsigned long)old.restorer : 1,
			  "musl's restorer");

	k.flags = SA_SIGINFO;
	k.restorer = NULL;
	syscall(SYS_rt_sigaction, SIGUSR1, &k, NULL, 8);
	bad += one_return("no SA_RESTORER", sp, "[sigpage]");
	printf("signals: %d failure(s)\n", bad);
	return bad != 0;
}

/* ---- timens ---- */

#define NTNS 4
static const clockid_t tns_clocks[NTNS] = { CLOCK_MONOTONIC, CLOCK_BOOTTIME, CLOCK_MONOTONIC_RAW,
					    CLOCK_MONOTONIC_COARSE };
static const char *const tns_names[NTNS] = { "MONOTONIC", "BOOTTIME", "MONOTONIC_RAW",
					     "MONOTONIC_COARSE" };
/* The namespace's offsets in s: monotonic (also raw and coarse) and boottime. */
static const long long tns_offs[NTNS] = { 1000, 2000, 1000, 1000 };

/* In the namespace: offsets, agreement, then the vDSO with the system call refused. */
static int timens_child(const long long *parent, long rounds)
{
	struct order o[NTNS] = { 0 };
	long long tick = tick_ns();
	long beyond = 0, errors = 0, failed = 0, offset = 0;
	char first[200] = "";
	int bad = 0, m0 = vvar_mode(0), m1 = vvar_mode(1);

	printf("timens: [vvar] page 0 clock mode %d (%s), page 1 %d (%s)\n", m0, mode_name(m0), m1,
	       mode_name(m1));
	bad += m0 != MODE_TIMENS;
	for (int c = 0; c < NTNS; c++) {
		struct timespec v, s;
		long long dv, ds, lo = tns_offs[c] * SEC, hi = lo + 60 * SEC;

		if (vgettime(tns_clocks[c], &v) || sys_gettime(tns_clocks[c], &s)) {
			errors++;
			continue;
		}
		dv = ns(&v) - parent[c];
		ds = ns(&s) - parent[c];
		bad += dv < lo || dv > hi || ds < lo || ds > hi;
		printf("timens: %s: the vDSO %+.3f s, the system call %+.3f s from the parent's (want +%lld s)\n",
		       tns_names[c], (double)dv / SEC, (double)ds / SEC, tns_offs[c]);
	}
	for (long r = 0; r < rounds; r++)
		for (int c = 0; c < NTNS; c++)
			errors += round_on(tns_clocks[c], tick, &o[c], first, sizeof(first), tns_names[c]) != 0;
	for (int c = 0; c < NTNS; c++)
		beyond += o[c].beyond;
	printf("timens: %ld rounds of 4 clocks in the namespace: %ld beyond one tick, %ld errors%s\n",
	       rounds, beyond, errors, first);
	bad += beyond != 0 || errors != 0;
	refuse_clock_calls();
	for (long r = 0; r < rounds; r++) {
		struct timespec v;
		int e = vgettime(CLOCK_MONOTONIC, &v);

		if (e)
			failed++;
		else if (ns(&v) - parent[0] >= tns_offs[0] * SEC)
			offset++;
	}
	printf("timens: with the clock system calls refused, %ld of %ld vDSO MONOTONIC calls failed, "
	       "%ld carried the offset\n",
	       failed, rounds, offset);
	bad += failed + offset != rounds;
	printf("timens: %d bad in the namespace\n", bad);
	fflush(stdout);
	return bad != 0;
}

static int timens(long rounds)
{
	static const char offs[] = "monotonic 1000 0\nboottime 2000 0\n";
	long long parent[NTNS], after;
	struct timespec t;
	int fd, st = 0;
	pid_t p;

	need_vdso();
	if (unshare(CLONE_NEWTIME)) {
		printf("FAIL unshare(CLONE_NEWTIME): %s\n", strerror(errno));
		return 2;
	}
	fd = open("/proc/self/timens_offsets", O_WRONLY);
	if (fd < 0 || write(fd, offs, sizeof(offs) - 1) != (ssize_t)(sizeof(offs) - 1)) {
		printf("FAIL /proc/self/timens_offsets: %s\n", strerror(errno));
		return 2;
	}
	close(fd);
	for (int c = 0; c < NTNS; c++) {
		sys_gettime(tns_clocks[c], &t);
		parent[c] = ns(&t);
	}
	fflush(stdout);
	p = fork();
	if (p == 0)
		_exit(timens_child(parent, rounds));
	if (p < 0 || waitpid(p, &st, 0) != p) {
		printf("FAIL fork: %s\n", strerror(errno));
		return 2;
	}
	vgettime(CLOCK_MONOTONIC, &t);
	after = ns(&t) - parent[0];
	printf("timens: the parent's MONOTONIC moved %+.3f s: %s\n", (double)after / SEC,
	       after >= 0 && after < 60 * SEC ? "no offset" : "OFFSET");
	return st != 0 || after < 0 || after >= 60 * SEC;
}

/* ---- loop ---- */

#define NLOOP 4
#define MAX_CPUS 16
#define MAX_FREQS 8
static const clockid_t loop_clocks[NLOOP] = { CLOCK_MONOTONIC, CLOCK_BOOTTIME, CLOCK_MONOTONIC_RAW,
					      CLOCK_MONOTONIC_COARSE };
static const char *g_stop;
static atomic_llong g_last[NLOOP];
static atomic_int g_started;

struct looper {
	int cpu;
	long rounds, back, behind;
	long long back_worst, behind_worst;
	u64 freqs[MAX_FREQS];
	int nfreqs;
};

/* The latest read of clock `c` by any thread, raised to `v`. */
static void publish(int c, long long v)
{
	long long cur = atomic_load(&g_last[c]);

	while (cur < v && !atomic_compare_exchange_weak(&g_last[c], &cur, v))
		;
}

static void *loop_thread(void *arg)
{
	struct looper *l = arg;
	long long last[NLOOP] = { 0 };

	pin(l->cpu);
	l->freqs[l->nfreqs++] = cntfrq();
	atomic_fetch_add(&g_started, 1);
	for (long i = 0;; i++) {
		if ((i & 4095) == 0) {
			u64 f = cntfrq();

			if (!access(g_stop, F_OK))
				break;
			if (f != l->freqs[l->nfreqs - 1] && l->nfreqs < MAX_FREQS)
				l->freqs[l->nfreqs++] = f;
		}
		for (int c = 0; c < NLOOP; c++) {
			struct timespec t;
			long long seen = atomic_load(&g_last[c]), now;

			if (i & 1)
				sys_gettime(loop_clocks[c], &t);
			else
				clock_gettime(loop_clocks[c], &t);
			now = ns(&t);
			if (now < last[c]) {
				l->back++;
				if (last[c] - now > l->back_worst)
					l->back_worst = last[c] - now;
			}
			if (now < seen) {
				l->behind++;
				if (seen - now > l->behind_worst)
					l->behind_worst = seen - now;
			}
			last[c] = now;
			publish(c, now);
		}
		l->rounds++;
	}
	return NULL;
}

static int loop(const char *stop)
{
	static struct looper ls[MAX_CPUS];
	pthread_t t[MAX_CPUS];
	int cpus = online_cpus();
	long back = 0, behind = 0;

	if (cpus > MAX_CPUS)
		cpus = MAX_CPUS;
	g_stop = stop;
	for (int i = 0; i < cpus; i++) {
		ls[i].cpu = i;
		pthread_create(&t[i], NULL, loop_thread, &ls[i]);
	}
	while (atomic_load(&g_started) < cpus)
		usleep(1000);
	printf("loop: running on %d CPUs\n", cpus);
	fflush(stdout);
	for (int i = 0; i < cpus; i++) {
		pthread_join(t[i], NULL);
		printf("loop: CPU %d: %ld rounds, %ld steps back (worst %lld ns), %ld reads behind the "
		       "latest of any CPU (worst %lld ns); counter Hz",
		       i, ls[i].rounds, ls[i].back, ls[i].back_worst, ls[i].behind, ls[i].behind_worst);
		for (int f = 0; f < ls[i].nfreqs; f++)
			printf(" %llu", (unsigned long long)ls[i].freqs[f]);
		printf("\n");
		back += ls[i].back;
		behind += ls[i].behind;
	}
	printf("loop: %ld steps back, %ld reads behind the latest of any CPU\n", back, behind);
	return back || behind;
}

int main(int argc, char **argv)
{
	const char *cmd = argc > 1 ? argv[1] : "";
	long n = argc > 2 ? atol(argv[2]) : 1000;

	setvbuf(stdout, NULL, _IOLBF, 0);
	if (!strcmp(cmd, "agree"))
		return agree(n);
	if (!strcmp(cmd, "count"))
		return count(n);
	if (!strcmp(cmd, "musl"))
		return musl(n);
	if (!strcmp(cmd, "signals"))
		return signals();
	if (!strcmp(cmd, "timens"))
		return timens(n);
	if (!strcmp(cmd, "loop") && argc > 2)
		return loop(argv[2]);
	printf("usage: vdso agree|count|musl|timens [N] | signals | loop STOPFILE\n");
	return 2;
}
