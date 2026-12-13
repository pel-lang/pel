use super::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::{Condvar, Mutex};

pub(super) struct Code {
    pub name: String,
    pub deps: Vec<PathBuf>,
    pub text: String,
    pub hints: crate::opt::Hints,
}

struct Queue<T> {
    ready: BinaryHeap<Reverse<usize>>,
    needs: Vec<usize>,
    results: Vec<Option<Res<T>>>,
    remaining: usize,
}

fn graph<T: Send>(deps: &[Vec<usize>], work: impl Fn(usize) -> Res<T> + Sync) -> Res<Vec<T>> {
    let n = deps.len();
    let mut users = vec![vec![]; n];
    let mut ready = BinaryHeap::new();
    for (i, row) in deps.iter().enumerate() {
        if row.is_empty() {
            ready.push(Reverse(i));
        }
        for &parent in row {
            if parent >= i {
                return Err("expected earlier dependencies in the proof graph".into());
            }
            users[parent].push(i);
        }
    }
    let queue = Mutex::new(Queue {
        ready,
        needs: deps.iter().map(Vec::len).collect(),
        results: (0..n).map(|_| None).collect(),
        remaining: n,
    });
    let turn = Condvar::new();
    std::thread::scope(|scope| {
        for _ in 0..crate::pool::jobs().min(n) {
            scope.spawn(|| loop {
                let mut q = queue.lock().unwrap_or_else(|e| e.into_inner());
                let i = loop {
                    if q.remaining == 0 {
                        return;
                    }
                    if let Some(Reverse(i)) = q.ready.pop() {
                        break i;
                    }
                    q = turn.wait(q).unwrap_or_else(|e| e.into_inner());
                };
                let blocked = deps[i]
                    .iter()
                    .any(|&p| matches!(q.results[p], Some(Err(_))));
                drop(q);
                let result = if blocked {
                    Err("a dependency failed".into())
                } else {
                    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(i))) {
                        Ok(r) => r,
                        Err(reason) => {
                            queue.lock().unwrap_or_else(|e| e.into_inner()).remaining = 0;
                            turn.notify_all();
                            std::panic::resume_unwind(reason)
                        }
                    }
                };
                let mut q = queue.lock().unwrap_or_else(|e| e.into_inner());
                if q.remaining == 0 {
                    return;
                }
                q.results[i] = Some(result);
                q.remaining -= 1;
                for &u in &users[i] {
                    q.needs[u] -= 1;
                    if q.needs[u] == 0 {
                        q.ready.push(Reverse(u));
                    }
                }
                turn.notify_all();
            });
        }
    });
    let q = queue.into_inner().unwrap_or_else(|e| e.into_inner());
    q.results
        .into_iter()
        .map(|r| r.ok_or("unfinished proof task")?)
        .collect()
}

pub(super) struct Faces<'a> {
    pub extension: Option<(&'a entry::Entry, &'a Model)>,
    pub units: &'a [Unit],
    pub order: &'a [String],
    pub belows: &'a [Vec<String>],
    pub texts: &'a [String],
    pub shapes: &'a [String],
    pub base: &'a [PathBuf],
    pub sep: &'a [PathBuf],
    pub values: &'a [PathBuf],
}

type Libraries = HashMap<String, PathBuf>;

pub(super) fn faces(prover: &Prover, f: &Faces) -> Res<(Libraries, Libraries, Option<PathBuf>)> {
    let n = f.units.len();
    let index: HashMap<_, _> = f
        .units
        .iter()
        .enumerate()
        .map(|(i, u)| (&u.name, i))
        .collect();
    let ordered: Vec<_> = f
        .order
        .iter()
        .filter_map(|name| index.get(name).copied())
        .collect();
    let below: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            ordered
                .iter()
                .copied()
                .filter(|&j| j < i && f.belows[i].contains(&f.units[j].name))
                .collect()
        })
        .collect();
    let mut deps = below.clone();
    deps.extend((0..n).map(|i| vec![i]));
    if f.extension.is_some() {
        deps.push(vec![]);
    }
    let lib = |i: usize| prover.out.join(format!("{}_face.lib", f.units[i].name));
    let completed = graph(&deps, |k| {
        if k == n * 2 {
            let (entry, lab) = f.extension.ok_or("unexpected entry model request")?;
            return entry.prepare(prover, lab).map(Some);
        }
        let i = k % n;
        let u = &f.units[i];
        let (kind, text, what) = if k < n {
            ("face", &f.texts[i], format!("the contract of {}", u.name))
        } else if f.shapes[i].is_empty() {
            return Ok(None);
        } else {
            (
                "shape",
                &f.shapes[i],
                format!("the contract of {} in product form", u.name),
            )
        };
        let mut uses = f.base.to_vec();
        uses.extend(below[i].iter().map(|j| lib(*j)));
        if k >= n {
            let more: Vec<PathBuf> = f
                .sep
                .iter()
                .filter(|l| !uses.contains(l))
                .cloned()
                .collect();
            uses.push(lib(i));
            uses.extend(more);
            uses.extend(f.values.iter().cloned());
        }
        let name = format!("{}_{kind}", u.name);
        let thy = prover.out.join(format!("{name}.thy"));
        if k < n && std::fs::read_to_string(&thy).is_ok_and(|old| old != *text) {
            println!("note: the contract of {} changed since the last build; read {} again before you trust it", u.name, u.contract);
        }
        crate::pool::write_generated(&thy, text).map_err(|e| format!("{}: {e}", thy.display()))?;
        prover
            .run(&name, &uses, &thy, &[], &what)
            .map(Some)
            .map_err(|e| explain(&u.name, &u.file, kind, &e, &HashMap::new()))
    })?;
    let mut faces = Libraries::new();
    let mut valued = Libraries::new();
    for (i, u) in f.units.iter().enumerate() {
        let lib = completed[i].clone().ok_or("missing contract proof")?;
        faces.insert(u.name.clone(), lib.clone());
        if let Some(path) = &completed[i + n] {
            if f.shapes[i].contains(&format!("theorem pel_{}_vspec_same:", u.name)) {
                valued.insert(u.name.clone(), path.clone());
            }
        }
        if std::env::var("PEL_UNIQUE").is_ok() {
            if std::env::var_os("PEL_NO_SEARCH").is_some() {
                return Err("PEL_UNIQUE requires proof search and PEL_NO_SEARCH is set".into());
            }
            let result = public(&u.face)
                .first()
                .and_then(|f| f.result.as_ref().map(|r| format!("v_{}", r.0)));
            let mut uses = f.base.to_vec();
            uses.extend(below[i].iter().map(|&j| faces[&f.units[j].name].clone()));
            uses.push(lib);
            for line in unique(prover, &u.name, &f.texts[i], result.as_deref(), &uses) {
                println!("  one output: {line}");
            }
        }
    }
    Ok((faces, valued, completed.get(n * 2).cloned().flatten()))
}

type Compiled = Res<(PathBuf, String)>;

#[derive(Default)]
pub(super) struct Codes(HashMap<String, (Code, Compiled)>);

impl Codes {
    pub(super) fn build(prover: &Prover, list: Vec<Code>) -> Self {
        let results = crate::pool::each(list.len(), |i, _| {
            let c = &list[i];
            prover.machine_code(&c.name, &c.text, &c.deps, &c.hints)
        });
        Self(
            list.into_iter()
                .zip(results)
                .map(|(c, r)| (c.name.clone(), (c, r)))
                .collect(),
        )
    }

    pub(super) fn take(
        &mut self,
        prover: &Prover,
        name: &str,
        code: &str,
        deps: &[PathBuf],
        hints: &crate::opt::Hints,
    ) -> Compiled {
        if let Some((made, result)) = self.0.remove(name) {
            if made.text == code && made.deps == deps && &made.hints == hints {
                return result;
            }
        }
        prover.machine_code(name, code, deps, hints)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn graph_waits_for_all_inputs_and_preserves_output_order() {
        let deps = [vec![], vec![0], vec![], vec![1, 2], vec![0, 2, 3], vec![]];
        let ready = AtomicUsize::new(0);
        let values = graph(&deps, |i| {
            for p in &deps[i] {
                assert_ne!(ready.load(Ordering::SeqCst) & (1 << p), 0);
            }
            assert_eq!(ready.fetch_or(1 << i, Ordering::SeqCst) & (1 << i), 0);
            Ok(i * i)
        })
        .unwrap();
        assert_eq!(values, [0, 1, 4, 9, 16, 25]);
        assert_eq!(ready.into_inner(), 63);
        assert!(graph(&[], |i| Ok(i)).unwrap().is_empty());
    }

    #[test]
    fn blocked_users_do_not_mask_the_failure_or_block_independent_work() {
        let ran = AtomicUsize::new(0);
        let error = graph(&[vec![], vec![0], vec![], vec![1, 2], vec![2]], |i| {
            ran.fetch_or(1 << i, Ordering::SeqCst);
            if i == 0 {
                Err("first failure".into())
            } else {
                Ok(())
            }
        })
        .unwrap_err();
        assert_eq!(error, "first failure");
        assert_eq!(ran.into_inner(), 0b10101);
    }

    #[test]
    fn graph_rejects_cycles_before_starting() {
        assert!(graph::<()>(&[vec![1], vec![0]], |_| panic!()).is_err());
        assert!(graph::<()>(&[vec![0]], |_| panic!()).is_err());
    }

    #[test]
    #[should_panic]
    fn workers_wake_on_panic() {
        let _ = graph::<()>(&[vec![], vec![0], vec![1], vec![0]], |_| {
            panic!("worker failed")
        });
    }
}
