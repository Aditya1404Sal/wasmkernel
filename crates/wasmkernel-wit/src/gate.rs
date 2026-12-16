// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Library calls on threads of the binding's own, at most `total` at once and `per_owner` for
//! one owner. A call over either bound waits as a task and holds no thread.

use std::any::Any;
use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex, PoisonError, Weak};
use std::thread;

use tokio::sync::{Semaphore, oneshot};
use wasmkernel_sandbox::Error;

/// The default bounds, in all and for one owner.
pub(crate) const TOTAL: usize = 64;
pub(crate) const PER_OWNER: usize = 8;

/// Clones share the bounds.
#[derive(Clone)]
pub(crate) struct Gate(Arc<Inner>);

struct Inner {
    total: Arc<Semaphore>,
    per_owner: usize,
    /// Each owner's semaphore, alive while a call of that owner waits or runs.
    owners: Mutex<HashMap<u64, Weak<Semaphore>>>,
}

impl Gate {
    /// Bounds of 0 count as 1.
    pub(crate) fn new(total: usize, per_owner: usize) -> Gate {
        let bound = |n: usize| n.clamp(1, Semaphore::MAX_PERMITS);
        Gate(Arc::new(Inner {
            total: Arc::new(Semaphore::new(bound(total))),
            per_owner: bound(per_owner),
            owners: Mutex::new(HashMap::new()),
        }))
    }

    fn owner(&self, id: u64) -> Arc<Semaphore> {
        let mut owners = self.0.owners.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(semaphore) = owners.get(&id).and_then(Weak::upgrade) {
            return semaphore;
        }
        owners.retain(|_, w| w.strong_count() > 0);
        let semaphore = Arc::new(Semaphore::new(self.0.per_owner));
        owners.insert(id, Arc::downgrade(&semaphore));
        semaphore
    }

    /// Runs `call` on a thread of its own once owner `id` and the total have room. The permits
    /// go with the thread: a call whose caller went away counts until it ends.
    pub(crate) async fn run<R: Send + 'static>(
        &self,
        id: u64,
        call: impl FnOnce() -> R + Send + 'static,
    ) -> Result<R, Error> {
        let closed = |_| Error::Other("the call gate is closed".into());
        let mine = self.owner(id).acquire_owned().await.map_err(closed)?;
        let all = self.0.total.clone().acquire_owned().await.map_err(closed)?;
        let (tx, rx) = oneshot::channel();
        thread::Builder::new()
            .name("wkw-call".into())
            .spawn(move || {
                let answer = catch_unwind(AssertUnwindSafe(call)).map_err(panic_text);
                drop((mine, all));
                let _ = tx.send(answer);
            })
            .map_err(|e| Error::Other(format!("no thread for the call: {e}")))?;
        let failed = |why: String| Error::Other(format!("the call's thread failed: {why}"));
        rx.await
            .map_err(|_| failed("it ended without an answer".into()))?
            .map_err(failed)
    }
}

/// A panic's message, as tokio's `JoinError` gave it.
fn panic_text(p: Box<dyn Any + Send>) -> String {
    match (p.downcast_ref::<&str>(), p.downcast_ref::<String>()) {
        (Some(s), _) => format!("panicked with message {s:?}"),
        (_, Some(s)) => format!("panicked with message {s:?}"),
        _ => "panicked".into(),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::mpsc;
    use std::time::Duration;

    use tokio::time::timeout;

    use super::*;

    /// A call of `id` that blocks until `release` sends, counting the calls of `id` in flight.
    fn held(
        gate: &Gate,
        id: u64,
        now: &Arc<AtomicUsize>,
        most: &Arc<AtomicUsize>,
    ) -> (tokio::task::JoinHandle<Result<(), Error>>, mpsc::Sender<()>) {
        let (release, wait) = mpsc::channel::<()>();
        let (gate, now, most) = (gate.clone(), now.clone(), most.clone());
        let task = tokio::spawn(async move {
            gate.run(id, move || {
                let n = now.fetch_add(1, Ordering::SeqCst) + 1;
                most.fetch_max(n, Ordering::SeqCst);
                let _ = wait.recv();
                now.fetch_sub(1, Ordering::SeqCst);
            })
            .await
        });
        (task, release)
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn an_owner_past_its_bound_waits_and_another_owner_passes() {
        let gate = Gate::new(2, 1);
        let (now, most) = (Arc::default(), Arc::default());
        let calls: Vec<_> = (0..3).map(|_| held(&gate, 1, &now, &most)).collect();
        tokio::time::sleep(Duration::from_millis(100)).await;

        let other = timeout(Duration::from_secs(1), gate.run(2, || 7)).await;
        assert_eq!(other.expect("owner 2 waited").unwrap(), 7);
        for (_, release) in &calls {
            release.send(()).unwrap();
        }
        for (task, _) in calls {
            task.await.unwrap().unwrap();
        }
        assert_eq!(most.load(Ordering::SeqCst), 1, "owner 1's calls at once");
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn the_total_bounds_every_owner() {
        let gate = Gate::new(1, 4);
        let (now, most) = (Arc::default(), Arc::default());
        let (task, release) = held(&gate, 1, &now, &most);
        tokio::time::sleep(Duration::from_millis(100)).await;

        let other = tokio::spawn({
            let gate = gate.clone();
            async move { gate.run(2, || 7).await }
        });
        tokio::time::sleep(Duration::from_millis(200)).await;
        assert!(!other.is_finished(), "owner 2 passed a full gate");
        release.send(()).unwrap();
        task.await.unwrap().unwrap();
        assert_eq!(other.await.unwrap().unwrap(), 7);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn a_call_whose_caller_went_keeps_its_place_until_it_ends() {
        let gate = Gate::new(1, 1);
        let (now, most) = (Arc::default(), Arc::default());
        let (task, release) = held(&gate, 1, &now, &most);
        tokio::time::sleep(Duration::from_millis(100)).await;
        task.abort();
        let _ = task.await;
        assert_eq!(now.load(Ordering::SeqCst), 1, "the call runs on");

        let other = tokio::spawn({
            let gate = gate.clone();
            async move { gate.run(2, || 7).await }
        });
        tokio::time::sleep(Duration::from_millis(200)).await;
        assert!(!other.is_finished(), "the gone caller's place was free");
        release.send(()).unwrap();
        assert_eq!(other.await.unwrap().unwrap(), 7);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn a_call_dropped_at_the_gate_never_runs_and_owners_are_forgotten() {
        let gate = Gate::new(1, 1);
        let (now, most) = (Arc::default(), Arc::default());
        let (task, release) = held(&gate, 1, &now, &most);
        tokio::time::sleep(Duration::from_millis(100)).await;
        let ran = Arc::new(AtomicUsize::new(0));
        let waiting = tokio::spawn({
            let (gate, ran) = (gate.clone(), ran.clone());
            async move {
                gate.run(1, move || ran.fetch_add(1, Ordering::SeqCst))
                    .await
            }
        });
        tokio::time::sleep(Duration::from_millis(100)).await;
        waiting.abort();
        let _ = waiting.await;
        release.send(()).unwrap();
        task.await.unwrap().unwrap();
        assert_eq!(gate.run(3, || ()).await, Ok(()));
        assert_eq!(ran.load(Ordering::SeqCst), 0, "the dropped call ran");

        let owners = gate.0.owners.lock().unwrap();
        assert!(
            owners.values().all(|w| w.strong_count() == 0),
            "an owner is held"
        );
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn a_panicking_call_answers_its_text_and_frees_its_place() {
        let gate = Gate::new(1, 1);
        let Err(Error::Other(text)) = gate.run(1, || -> () { panic!("boom") }).await else {
            panic!("the panic was not an error");
        };
        assert!(text.contains("boom"), "{text}");
        assert_eq!(gate.run(1, || 7).await, Ok(7));
    }
}
