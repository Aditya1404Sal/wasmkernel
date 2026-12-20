// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Polled rings: a busy CPU's events pass through one state word in its data page instead of
//! exits. The ring vCPU runs on its own thread; the CPU's thread answers inside `run`.

/// The state word's values (the data page's `ring_state`).
pub(crate) const IDLE: u64 = 0;
pub(crate) const POSTED: u64 = 1;
pub(crate) const ANSWERED: u64 = 2;
pub(crate) const WITHDRAWN: u64 = 3;

/// Who moves the word: the vCPU side (the stub, or the ring thread for an exit the stub could not
/// post) or the CPU's kernel thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Actor {
    Vcpu,
    Kernel,
}

/// A move of the word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Move {
    /// The vCPU side hands an event over: the save area holds it.
    Post,
    /// The kernel thread lets the vCPU go on: the save area and the orders hold the answer.
    Answer,
    /// A posted event goes back to exit mode: the stub's spin budget ran out (vCPU side), or the
    /// kernel thread recalls the CPU.
    Withdraw,
    /// The vCPU side takes an answer and runs.
    Take,
    /// The kernel thread takes back a withdrawn event, once the ring vCPU stopped.
    Reclaim,
    /// The kernel thread hands a stopped ring vCPU the CPU (a switch into ring mode).
    Hand,
}

/// The ring's rule: the state after `actor` makes `m` in `state`, or None when it may not.
/// The stub (`stub.rs`), the ring thread and the kernel thread each move the word only as this
/// says; out of POSTED every move is a compare-and-swap, since two actors may move at once.
pub(crate) const fn step(state: u64, actor: Actor, m: Move) -> Option<u64> {
    match (state, actor, m) {
        (IDLE, Actor::Vcpu, Move::Post) => Some(POSTED),
        (IDLE, Actor::Kernel, Move::Hand) => Some(ANSWERED),
        (POSTED, Actor::Kernel, Move::Answer) => Some(ANSWERED),
        (POSTED, _, Move::Withdraw) => Some(WITHDRAWN),
        (ANSWERED, Actor::Vcpu, Move::Take) => Some(IDLE),
        (WITHDRAWN, Actor::Kernel, Move::Reclaim) => Some(IDLE),
        _ => None,
    }
}

/// Whether a move out of `state` must be a compare-and-swap: both sides may move it at once
/// (out of IDLE they never do: the kernel thread hands over only to a parked ring vCPU).
pub(crate) const fn contended(state: u64) -> bool {
    state == POSTED
}

/// When a CPU switches modes. Exit to ring: at least `on_events` events in the last `window_ns`
/// of guest time. Ring to exit, at the next run: a slice ending with BUDGET after fewer than
/// `off_events` events, or more than `off_gap_ns` between an event and the next run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SwitchRule {
    pub on_events: usize,
    pub window_ns: u64,
    pub off_events: u32,
    pub off_gap_ns: u64,
}

pub(crate) const RULE: SwitchRule = SwitchRule {
    on_events: 64,
    window_ns: 1_000_000,
    off_events: 4,
    off_gap_ns: 200_000,
};

/// How long a posted event waits for its answer before it is withdrawn.
pub(crate) const SPIN_NS: u64 = 200_000;

/// The most CPUs of a process in ring mode at once: each takes two host cores.
pub(crate) fn cap(host_cpus: usize) -> u32 {
    (host_cpus / 2).saturating_sub(1).max(1) as u32
}

/// One CPU's memory for the switch rule: the guest time of its last `on_events` events and the
/// events of the current slice.
pub(crate) struct Busy {
    times: [u64; RULE.on_events],
    next: usize,
    seen: usize,
    in_slice: u32,
    /// The last slice ended with BUDGET after fewer than `off_events` events.
    computing: bool,
}

impl Busy {
    pub(crate) fn new() -> Busy {
        Busy {
            times: [0; RULE.on_events],
            next: 0,
            seen: 0,
            in_slice: 0,
            computing: false,
        }
    }

    /// An event came at `guest_ns` of the CPU's guest time.
    pub(crate) fn event(&mut self, guest_ns: u64) {
        self.times[self.next] = guest_ns;
        self.next = (self.next + 1) % RULE.on_events;
        self.seen = self.seen.saturating_add(1);
        self.in_slice = self.in_slice.saturating_add(1);
    }

    /// A run returned BUDGET: the slice is over.
    pub(crate) fn slice_end(&mut self) {
        self.computing = self.in_slice < RULE.off_events;
        self.in_slice = 0;
    }

    /// Exit to ring: the oldest of the last `on_events` events is within `window_ns` of now.
    pub(crate) fn wants_ring(&self, guest_ns: u64) -> bool {
        // `next` is the oldest once the buffer is full.
        self.seen >= RULE.on_events
            && guest_ns.saturating_sub(self.times[self.next]) <= RULE.window_ns
    }

    /// Ring to exit, `gap_ns` after the last event's run returned.
    pub(crate) fn wants_exit(&self, gap_ns: u64) -> bool {
        self.computing || gap_ns > RULE.off_gap_ns
    }

    /// A new mode starts from no history.
    pub(crate) fn clear(&mut self) {
        *self = Busy::new();
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub(crate) use thread::{RingThread, Seat, advance, interactive};

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod thread {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
    use std::thread::JoinHandle;
    use std::time::{Duration, Instant};

    use super::{ANSWERED, Actor, IDLE, Move, POSTED, WITHDRAWN, contended, step};
    use crate::backend::{Backend, RawExit};
    use crate::engine::{Lane, RingMode};
    use crate::hvf::HvfExit;
    use crate::layout::DataPage;
    use crate::stub::{EXIT_HVC, REASON_RING_FATAL};
    use crate::vcpu;

    /// Moves `word` from `from` as `step` says: a compare-and-swap out of POSTED, else a store.
    /// Err: the state the word held instead (only out of POSTED, where the other side may move).
    pub(crate) fn advance(word: &AtomicU64, from: u64, actor: Actor, m: Move) -> Result<u64, u64> {
        let Some(to) = step(from, actor, m) else {
            return Err(word.load(Ordering::Acquire));
        };
        if contended(from) {
            word.compare_exchange(from, to, Ordering::AcqRel, Ordering::Acquire)
                .map(|_| to)
        } else {
            word.store(to, Ordering::Release);
            Ok(to)
        }
    }

    /// The word in CPU `index`'s data page.
    pub(crate) fn word(data: *mut DataPage) -> &'static AtomicU64 {
        // SAFETY: the data page lives with the VM, which outlives every user of the word (the
        // Runner and the ring thread hold the Lane); the word is only accessed atomically, by the
        // host here and by the stub's LDAR, STLR, LDAXR/STLXR and STR.
        unsafe { AtomicU64::from_ptr(&raw mut (*data).ring_state) }
    }

    /// `Shared::next` after a Quit.
    const QUIT: u64 = u64::MAX;

    /// The kernel thread's orders to the ring thread.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Order {
        Park,
        /// Run the vCPU: the kernel thread handed it the CPU.
        Run(u64),
        Quit,
    }

    /// What the kernel thread and the ring thread share.
    struct Shared {
        order: Mutex<Order>,
        wake: Condvar,
        /// The ring vCPU is stopped and will not run before the next `Run`.
        parked: AtomicBool,
        /// The last order's generation (`QUIT` for Quit), which a ring thread under `on` polls.
        next: AtomicU64,
        /// The ring vCPU's kick handle, once made; Err: why it could not be made.
        made: Mutex<Option<Result<HvfExit, String>>>,
        made_cv: Condvar,
        /// Why the ring thread stopped the machine (posted with `REASON_RING_FATAL`).
        fatal: Mutex<Option<String>>,
        /// The answer wait for an exit the ring thread posts (the stub's is `ring_spin`).
        spin: Duration,
    }

    fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
        m.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A CPU's second vCPU, on a thread of its own (L1: made, run and destroyed there): made at
    /// the CPU's first switch into ring mode and kept; parked while the CPU is in exit mode.
    pub(crate) struct RingThread {
        shared: Arc<Shared>,
        thread: Option<JoinHandle<()>>,
        state: &'static AtomicU64,
        kick: HvfExit,
        generation: u64,
    }

    impl RingThread {
        /// Starts the thread, which makes the vCPU (`ttbr0` as the CPU's) and parks.
        pub(crate) fn spawn(
            lane: &Arc<Lane>,
            index: u32,
            ttbr0: u64,
            spin: Duration,
        ) -> Result<RingThread, String> {
            let data = lane
                .vm
                .data_page(index)
                .ok_or_else(|| format!("no data page for CPU {index}"))?;
            let shared = Arc::new(Shared {
                order: Mutex::new(Order::Park),
                wake: Condvar::new(),
                parked: AtomicBool::new(true),
                next: AtomicU64::new(0),
                made: Mutex::new(None),
                made_cv: Condvar::new(),
                fatal: Mutex::new(None),
                spin,
            });
            let (s, l) = (shared.clone(), lane.clone());
            let thread = std::thread::Builder::new()
                .name(format!("lane-ring-{index}"))
                .spawn(move || ring_main(&s, &l, index, ttbr0))
                .map_err(|e| format!("ring thread: {e}"))?;
            let made = {
                let mut m = lock(&shared.made);
                while m.is_none() {
                    m = shared
                        .made_cv
                        .wait(m)
                        .unwrap_or_else(PoisonError::into_inner);
                }
                m.clone()
            };
            let kick = match made {
                Some(Ok(k)) => k,
                Some(Err(why)) => {
                    let _ = thread.join();
                    return Err(why);
                }
                None => return Err("the ring thread made no vCPU".into()),
            };
            Ok(RingThread {
                shared,
                thread: Some(thread),
                state: word(data),
                kick,
                generation: 0,
            })
        }

        /// The ring vCPU's kick handle.
        pub(crate) fn kick(&self) -> HvfExit {
            self.kick.clone()
        }

        /// Runs the parked ring vCPU: the kernel thread made the Hand.
        pub(crate) fn start(&mut self) {
            self.shared.parked.store(false, Ordering::Release);
            self.generation += 1;
            *lock(&self.shared.order) = Order::Run(self.generation);
            self.shared.next.store(self.generation, Ordering::Release);
            self.shared.wake.notify_one();
        }

        /// The ring vCPU is stopped (after a withdraw or a fatal).
        pub(crate) fn is_parked(&self) -> bool {
            self.shared.parked.load(Ordering::Acquire)
        }

        /// Whether the ring thread still runs (it never ends before `Quit` but on a panic).
        pub(crate) fn alive(&self) -> bool {
            self.thread.as_ref().is_some_and(|t| !t.is_finished())
        }

        /// Waits until the ring vCPU stopped after a withdraw: Err if the ring thread ended.
        pub(crate) fn wait_parked(&self) -> Result<(), String> {
            let mut n = 0u32;
            while !self.shared.parked.load(Ordering::Acquire) {
                n = n.wrapping_add(1);
                if n.is_multiple_of(4096) && !self.alive() {
                    return Err("the ring thread ended".into());
                }
                std::hint::spin_loop();
            }
            Ok(())
        }

        /// Why the ring thread stopped the machine.
        pub(crate) fn fatal(&self) -> String {
            lock(&self.shared.fatal)
                .clone()
                .unwrap_or_else(|| "the ring thread stopped".into())
        }

        pub(crate) fn state(&self) -> &'static AtomicU64 {
            self.state
        }
    }

    impl Drop for RingThread {
        fn drop(&mut self) {
            // A posted event is recalled, so the stub exits; then the thread destroys its vCPU.
            let _ = advance(self.state, POSTED, Actor::Kernel, Move::Withdraw);
            if self.state.load(Ordering::Acquire) != IDLE
                || !self.shared.parked.load(Ordering::Acquire)
            {
                // Still in user code (never at a drop between runs): a kick brings it out.
                use crate::backend::ExitHandle;
                let t = Instant::now();
                while !self.shared.parked.load(Ordering::Acquire)
                    && self.alive()
                    && t.elapsed() < Duration::from_secs(1)
                {
                    self.kick.force_exit();
                    std::thread::sleep(Duration::from_micros(50));
                }
            }
            *lock(&self.shared.order) = Order::Quit;
            self.shared.next.store(QUIT, Ordering::Release);
            self.shared.wake.notify_one();
            if let Some(t) = self.thread.take() {
                let _ = t.join();
            }
        }
    }

    /// The calling thread runs at user-interactive QoS: a spinning thread stays on a fast core.
    pub(crate) fn interactive() {
        // SAFETY: a plain call on the calling thread; a failure leaves its QoS as it was.
        let _ = unsafe {
            libc::pthread_set_qos_class_self_np(libc::qos_class_t::QOS_CLASS_USER_INTERACTIVE, 0)
        };
    }

    /// The ring thread: makes the vCPU, then runs it whenever the kernel thread hands it the CPU.
    fn ring_main(s: &Shared, lane: &Arc<Lane>, index: u32, ttbr0: u64) {
        interactive();
        let slot = &lane.cpus[index as usize];
        let Some(data) = lane.vm.data_page(index) else {
            *lock(&s.made) = Some(Err(format!("no data page for CPU {index}")));
            s.made_cv.notify_all();
            return;
        };
        let state = word(data);
        let time = lane.vm.time().clone();
        let offset = time.attach();
        let made = lane.vm.make_vcpu(index, ttbr0, offset);
        let mut v = match made {
            Ok(v) => {
                *lock(&s.made) = Some(Ok(lane.vm.hvf().exit_handle(&v)));
                s.made_cv.notify_all();
                v
            }
            Err(why) => {
                time.detach();
                *lock(&s.made) = Some(Err(format!("ring vCPU: {why}")));
                s.made_cv.notify_all();
                return;
            }
        };
        // Under `on` the thread stays awake between hands, so a resume never waits for a wake.
        let awake = lane.rings_mode == RingMode::On;
        let mut seen = 0;
        loop {
            let polled = awake.then(Instant::now);
            while awake && s.next.load(Ordering::Acquire) == seen {
                std::hint::spin_loop();
            }
            {
                let mut o = lock(&s.order);
                loop {
                    match *o {
                        Order::Quit => break,
                        Order::Run(g) if g != seen => {
                            seen = g;
                            break;
                        }
                        _ => o = s.wake.wait(o).unwrap_or_else(PoisonError::into_inner),
                    }
                }
                if *o == Order::Quit {
                    break;
                }
            }
            // Under `on` the poll counts too: the thread held its core.
            let t = polled.unwrap_or_else(Instant::now);
            // The kernel thread made the Hand: take it and run.
            let fatal = match advance(state, ANSWERED, Actor::Vcpu, Move::Take) {
                Ok(_) => serve(s, lane, &mut v, index, offset, state),
                Err(other) => Some(format!("ring: woken with state {other}, not ANSWERED")),
            };
            if let Some(why) = fatal {
                post_fatal(s, data, state, why);
            }
            slot.c
                .ring_thread_ns
                .fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
            s.parked.store(true, Ordering::Release);
        }
        drop(v);
        time.detach();
    }

    /// Runs the vCPU until the event it posted is withdrawn (then None), or a fatal.
    fn serve(
        s: &Shared,
        lane: &Lane,
        v: &mut crate::hvf::Vcpu,
        index: u32,
        offset: u64,
        state: &AtomicU64,
    ) -> Option<String> {
        let slot = &lane.cpus[index as usize];
        loop {
            let exit = match vcpu::run_to_stub_exit(lane, slot, v, offset) {
                Ok(exit) => exit,
                Err(why) => return Some(why),
            };
            if exit != RawExit::Hvc(EXIT_HVC) {
                return Some(vcpu::exit_error(exit, v));
            }
            match state.load(Ordering::Acquire) {
                // The stub withdrew its event (its budget, or a recall): the save area keeps it.
                WITHDRAWN => return None,
                // An exit the stub cannot post (a deadline or a kick): post it for the stub.
                IDLE => {
                    if let Err(other) = advance(state, IDLE, Actor::Vcpu, Move::Post) {
                        return Some(format!("ring: post from state {other}"));
                    }
                    if !wait_answer(s, state) {
                        return None;
                    }
                }
                other => return Some(format!("ring: stub exit with state {other}")),
            }
        }
    }

    /// Spins for the answer to the ring thread's post: true to run on (taken), false when the
    /// post was withdrawn (by its budget or a recall).
    fn wait_answer(s: &Shared, state: &AtomicU64) -> bool {
        let t = Instant::now();
        loop {
            match state.load(Ordering::Acquire) {
                ANSWERED => return advance(state, ANSWERED, Actor::Vcpu, Move::Take).is_ok(),
                WITHDRAWN => return false,
                _ => {}
            }
            if t.elapsed() >= s.spin {
                return match advance(state, POSTED, Actor::Vcpu, Move::Withdraw) {
                    Ok(_) => false,
                    Err(ANSWERED) => advance(state, ANSWERED, Actor::Vcpu, Move::Take).is_ok(),
                    Err(_) => false,
                };
            }
            std::hint::spin_loop();
        }
    }

    /// The ring thread stops the machine: the reason goes through the word, as any event.
    fn post_fatal(s: &Shared, data: *mut DataPage, state: &AtomicU64, why: String) {
        *lock(&s.fatal) = Some(why);
        // SAFETY: the data page's reason, written while the vCPU side holds it (IDLE: the
        // kernel thread waits for a post and reads the page only after it).
        unsafe { (*data).reason = REASON_RING_FATAL };
        if state.load(Ordering::Acquire) == IDLE {
            let _ = advance(state, IDLE, Actor::Vcpu, Move::Post);
        }
    }

    /// A ring slot under the cap: held while the CPU is in ring mode under `auto`.
    pub(crate) struct Seat {
        lane: Arc<Lane>,
    }

    impl Seat {
        /// A seat if fewer than `cap` CPUs of the lane hold one.
        pub(crate) fn take(lane: &Arc<Lane>, cap: u32) -> Option<Seat> {
            lane.rings
                .fetch_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                    (n < cap).then_some(n + 1)
                })
                .ok()
                .map(|_| Seat { lane: lane.clone() })
        }
    }

    impl Drop for Seat {
        fn drop(&mut self) {
            self.lane.rings.fetch_sub(1, Ordering::AcqRel);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const STATES: [u64; 4] = [IDLE, POSTED, ANSWERED, WITHDRAWN];
    const MOVES: [Move; 6] = [
        Move::Post,
        Move::Answer,
        Move::Withdraw,
        Move::Take,
        Move::Reclaim,
        Move::Hand,
    ];

    /// Every (state, actor, move): exactly the protocol's seven transitions exist.
    #[test]
    fn the_state_word_moves_only_as_the_protocol_says() {
        use Actor::{Kernel, Vcpu};
        let want = [
            (IDLE, Vcpu, Move::Post, POSTED),
            (IDLE, Kernel, Move::Hand, ANSWERED),
            (POSTED, Kernel, Move::Answer, ANSWERED),
            (POSTED, Kernel, Move::Withdraw, WITHDRAWN),
            (POSTED, Vcpu, Move::Withdraw, WITHDRAWN),
            (ANSWERED, Vcpu, Move::Take, IDLE),
            (WITHDRAWN, Kernel, Move::Reclaim, IDLE),
        ];
        let mut n = 0;
        for s in STATES {
            for a in [Vcpu, Kernel] {
                for m in MOVES {
                    let got = step(s, a, m);
                    let w = want
                        .iter()
                        .find(|t| (t.0, t.1, t.2) == (s, a, m))
                        .map(|t| t.3);
                    assert_eq!(got, w, "state {s}, {a:?}, {m:?}");
                    n += 1;
                }
            }
        }
        assert_eq!(n, 4 * 2 * 6);
        // Unknown states move nowhere.
        for a in [Vcpu, Kernel] {
            for m in MOVES {
                assert_eq!(step(4, a, m), None);
                assert_eq!(step(u64::MAX, a, m), None);
            }
        }
        // Out of POSTED both sides may move at once, so only its moves are compare-and-swaps.
        // IDLE has two movers too, never at once: the kernel thread hands over only to a parked
        // ring vCPU, and the vCPU side posts only while it runs.
        let movers = |s: u64| {
            [Vcpu, Kernel]
                .into_iter()
                .filter(|&a| MOVES.iter().any(|&m| step(s, a, m).is_some()))
                .count()
        };
        assert_eq!(STATES.map(movers), [2, 2, 1, 1]);
        for s in STATES {
            assert_eq!(contended(s), s == POSTED, "state {s}");
        }
    }

    /// Each side's moves keep the other's: every answer is taken or withdrawn, never both.
    #[test]
    fn an_answer_and_a_withdraw_cannot_both_win() {
        // From POSTED, the first of Answer and Withdraw wins; the second finds no move.
        let a = step(POSTED, Actor::Kernel, Move::Answer).unwrap();
        assert_eq!(step(a, Actor::Vcpu, Move::Withdraw), None);
        let w = step(POSTED, Actor::Vcpu, Move::Withdraw).unwrap();
        assert_eq!(step(w, Actor::Kernel, Move::Answer), None);
        assert_eq!(
            step(w, Actor::Vcpu, Move::Take),
            None,
            "a withdrawn event never runs"
        );
    }

    #[test]
    fn the_cap_leaves_a_core_for_the_rest() {
        assert_eq!(cap(1), 1);
        assert_eq!(cap(2), 1);
        assert_eq!(cap(4), 1);
        assert_eq!(cap(6), 2);
        assert_eq!(cap(18), 8);
        assert_eq!(cap(0), 1);
    }

    #[test]
    fn the_rule_switches_on_at_64_events_in_1_ms_and_off_for_a_computing_slice() {
        assert_eq!(
            RULE,
            SwitchRule {
                on_events: 64,
                window_ns: 1_000_000,
                off_events: 4,
                off_gap_ns: 200_000
            }
        );
        let mut b = Busy::new();
        // 63 events 10 µs apart: not yet.
        for i in 0..63 {
            b.event(i * 10_000);
        }
        assert!(!b.wants_ring(630_000));
        b.event(630_000);
        assert!(b.wants_ring(630_000));
        // The oldest of the last 64 is 1 ms + 1 ns behind: off again.
        assert!(!b.wants_ring(1_000_001));
        // A slice with 3 events computes; with 4 it does not.
        b.clear();
        for i in 0..3 {
            b.event(i);
        }
        b.slice_end();
        assert!(b.wants_exit(0));
        for i in 0..4 {
            b.event(i);
        }
        b.slice_end();
        assert!(!b.wants_exit(0));
        assert!(!b.wants_exit(200_000));
        assert!(b.wants_exit(200_001));
    }
}
