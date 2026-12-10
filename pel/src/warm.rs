use super::*;
use std::collections::HashSet;
use std::sync::{Condvar, Mutex};

pub(super) struct Code {
    pub name: String,
    pub deps: Vec<PathBuf>,
    pub text: String,
    pub hints: crate::opt::Hints,
}

fn graph(deps: &[Vec<usize>], work: &(dyn Fn(usize) + Sync)) {
    let state = Mutex::new((HashSet::<usize>::new(), HashSet::<usize>::new()));
    let turn = Condvar::new();
    std::thread::scope(|scope| {
        for _ in 0..crate::pool::jobs().min(deps.len()) {
            scope.spawn(|| loop {
                let mut s = state.lock().unwrap_or_else(|e| e.into_inner());
                let i = loop {
                    if s.0.len() == deps.len() {
                        return;
                    }
                    match (0..deps.len()).find(|i| !s.0.contains(i) && deps[*i].iter().all(|d| s.1.contains(d))) {
                        Some(i) => break i,
                        None => s = turn.wait(s).unwrap_or_else(|e| e.into_inner()),
                    }
                };
                s.0.insert(i);
                drop(s);
                work(i);
                state.lock().unwrap_or_else(|e| e.into_inner()).1.insert(i);
                turn.notify_all();
            });
        }
    });
}

pub(super) fn changed(u: &Unit, thy: &Path, text: &str) {
    if std::fs::read_to_string(thy).is_ok_and(|old| old != *text) {
        println!("note: the contract of {} changed since the last build; read {} again before you trust it", u.name, u.contract);
    }
}

pub(super) struct Faces<'a> {
    pub units: &'a [Unit],
    pub order: &'a [String],
    pub belows: &'a [Vec<String>],
    pub texts: &'a [String],
    pub shapes: &'a [String],
    pub base: &'a [PathBuf],
    pub sep: &'a [PathBuf],
    pub values: &'a [PathBuf],
}

pub(super) fn faces(prover: &Prover, f: &Faces) {
    let n = f.units.len();
    let at = |name: &String| f.units.iter().position(|u| u.name == *name);
    let below: Vec<Vec<usize>> = (0..n).map(|i| f.order.iter().filter(|c| f.belows[i].contains(c)).filter_map(at).filter(|j| *j < i).collect()).collect();
    let mut deps = below.clone();
    deps.extend((0..n).map(|i| vec![i]));
    let lib = |i: usize| prover.out.join(format!("{}_face.lib", f.units[i].name));
    graph(&deps, &|k| {
        let i = k % n;
        let u = &f.units[i];
        let mut uses = f.base.to_vec();
        uses.extend(below[i].iter().map(|j| lib(*j)));
        let (kind, text, what) = match k < n {
            true => ("face", &f.texts[i], format!("the contract of {}", u.name)),
            false => ("shape", &f.shapes[i], format!("the contract of {} in product form", u.name)),
        };
        if k >= n {
            let more: Vec<PathBuf> = f.sep.iter().filter(|l| !uses.contains(l)).cloned().collect();
            uses.push(lib(i));
            uses.extend(more);
            uses.extend(f.values.iter().cloned());
        }
        let thy = prover.out.join(format!("{}_{kind}.thy", u.name));
        if text.is_empty() {
            return;
        }
        if k < n {
            changed(u, &thy, text);
        }
        if std::fs::write(&thy, text).is_ok() {
            let _ = prover.run(&format!("{}_{kind}", u.name), &uses, &thy, &[], &what);
        }
    });
}

pub(super) fn codes(prover: &Prover, list: &[Code]) {
    graph(&vec![vec![]; list.len()], &|i| {
        let c = &list[i];
        let n = &c.name;
        let draft = prover.out.join(format!("{n}_draft.thy"));
        if std::fs::write(&draft, &c.text).is_err() || prover.run(&format!("{n}_draft"), &c.deps, &draft, &[], &format!("the machine code of {n}")).is_err() {
            return;
        }
        let Ok(printed) = std::fs::read_to_string(prover.out.join(format!("{n}_draft.out"))) else { return };
        let Some(text) = crate::opt::shorter(&c.text, n, &printed, &c.hints) else { return };
        let thy = prover.out.join(format!("{n}_code.thy"));
        if std::fs::write(&thy, text).is_ok() {
            let _ = prover.run(&format!("{n}_code"), &c.deps, &thy, &[], &format!("the shorter machine code of {n}"));
        }
    });
}
