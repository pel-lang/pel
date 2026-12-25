use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub(super) const ROUNDS: usize = 4;
const PATIENCE: Duration = Duration::from_millis(50);

pub(super) type Found = (Option<String>, bool, usize);
pub(super) type Halt = Arc<AtomicBool>;

#[derive(Default)]
enum Round {
    #[default]
    Open,
    Taken,
    Done(Found),
}

pub(super) struct Task {
    pub job: (usize, usize),
    since: Instant,
    rounds: Mutex<[Round; ROUNDS]>,
    ready: Condvar,
    halt: Halt,
}

impl Task {
    fn claim(&self, first: usize) -> Option<usize> {
        let mut rounds = self.rounds.lock().expect("rounds");
        let at = (first..ROUNDS).find(|&k| matches!(rounds[k], Round::Open))?;
        rounds[at] = Round::Taken;
        Some(at)
    }

    pub fn round(&self, at: usize, work: impl FnOnce() -> Found) -> Found {
        let mut rounds = self.rounds.lock().expect("rounds");
        if matches!(rounds[at], Round::Open) {
            rounds[at] = Round::Taken;
            drop(rounds);
            return work();
        }
        let busy = |rounds: &mut [Round; ROUNDS]| !matches!(rounds[at], Round::Done(_));
        let mut rounds = self.ready.wait_while(rounds, busy).expect("rounds");
        match std::mem::replace(&mut rounds[at], Round::Taken) {
            Round::Done(found) => found,
            _ => unreachable!("the round is done"),
        }
    }

    pub fn help(&self, at: usize, work: impl FnOnce(Halt) -> Found) {
        let mut answer = Answer(self, at, Found::default());
        answer.2 = work(self.halt.clone());
    }
}

struct Answer<'a>(&'a Task, usize, Found);

impl Drop for Answer<'_> {
    fn drop(&mut self) {
        let Self(task, at, found) = self;
        task.rounds.lock().expect("rounds")[*at] = Round::Done(std::mem::take(found));
        task.ready.notify_all();
    }
}

#[derive(Default)]
pub(super) struct Board(Mutex<Vec<Arc<Task>>>);

impl Board {
    pub fn post(&self, job: (usize, usize)) -> Arc<Task> {
        let task = Arc::new(Task {
            job,
            since: Instant::now(),
            rounds: Mutex::default(),
            ready: Condvar::new(),
            halt: Halt::default(),
        });
        self.0.lock().expect("board").push(task.clone());
        task
    }

    pub fn close(&self, task: &Arc<Task>) {
        task.halt.fetch_or(true, Ordering::Relaxed);
        self.0
            .lock()
            .expect("board")
            .retain(|t| !Arc::ptr_eq(t, task));
    }

    pub fn next(&self) -> Option<(Arc<Task>, usize)> {
        let tasks = self.0.lock().expect("board");
        let slow = tasks.iter().filter(|t| t.since.elapsed() > PATIENCE);
        slow.into_iter()
            .find_map(|t| Some((t.clone(), t.claim(1)?)))
    }
}

pub(super) struct Left {
    jobs: AtomicUsize,
    fallen: AtomicBool,
}

pub(super) struct Job<'a>(&'a Left);

impl Left {
    pub fn new(jobs: usize) -> Self {
        Self {
            jobs: AtomicUsize::new(jobs),
            fallen: AtomicBool::new(false),
        }
    }

    pub fn any(&self) -> bool {
        self.jobs.load(Ordering::Relaxed) > 0 && !self.fallen.load(Ordering::Relaxed)
    }

    pub fn job(&self) -> Job<'_> {
        Job(self)
    }
}

impl Drop for Job<'_> {
    fn drop(&mut self) {
        self.0.jobs.fetch_sub(1, Ordering::Relaxed);
        if std::thread::panicking() {
            self.0.fallen.fetch_or(true, Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nobody_waits_for_jobs_that_a_fallen_worker_leaves() {
        let left = Left::new(3);
        drop(left.job());
        assert!(left.any());
        let fell = std::thread::scope(|scope| {
            let worker = scope.spawn(|| {
                let _job = left.job();
                panic!("a worker falls");
            });
            worker.join().is_err()
        });
        assert!(fell && !left.any());
        let done = Left::new(1);
        drop(done.job());
        assert!(!done.any());
    }

    #[test]
    fn the_owner_gets_what_a_helper_found() {
        let board = Board::default();
        let task = board.post((3, 5));
        assert!(board.next().is_none());
        std::thread::sleep(PATIENCE * 2);
        let (seen, at) = board.next().expect("a slow task");
        assert_eq!((seen.job, at), ((3, 5), 1));
        std::thread::scope(|scope| {
            scope.spawn(|| {
                std::thread::sleep(PATIENCE);
                seen.help(at, |halt| {
                    (Some("helped".into()), halt.load(Ordering::Relaxed), 7)
                });
            });
            assert_eq!(task.round(0, || (None, true, 0)), (None, true, 0));
            let found = task.round(1, || unreachable!("the helper has it"));
            assert_eq!(found, (Some("helped".into()), false, 7));
        });
        let (_, at) = board.next().expect("the next round");
        assert_eq!(at, 2);
        assert_eq!(task.round(3, || (None, false, 0)), (None, false, 0));
        board.close(&task);
        assert!(board.next().is_none());
        seen.help(at, |halt| (None, halt.load(Ordering::Relaxed), 0));
        assert_eq!(task.round(2, || unreachable!("taken")), (None, true, 0));
    }
}
