use crate::alias::names;
use crate::syntax::{Expr, Stmt, StmtKind};
use std::collections::BTreeSet;

pub(crate) type Live = BTreeSet<String>;

fn reads(e: &Expr, set: &mut Live) {
    let mut seen = vec![];
    names(e, &mut seen);
    set.extend(seen);
}

fn before<const PROOF: bool>(body: &[Stmt], after: &Live) -> Live {
    body.iter().rev().fold(after.clone(), |mut live, s| {
        transfer::<PROOF>(s, &mut live);
        live
    })
}

fn transfer<const PROOF: bool>(s: &Stmt, live: &mut Live) {
    match &s.kind {
        StmtKind::Let(_, x, _, v) | StmtKind::Assign(x, v) => {
            live.remove(x);
            reads(v, live);
        }
        StmtKind::Array(x, ..) => {
            live.remove(x);
        }
        StmtKind::Store(x, i, v) => {
            live.insert(x.clone());
            reads(i, live);
            reads(v, live);
        }
        StmtKind::If(e, a, b) => {
            let mut both = before::<PROOF>(a, live);
            both.extend(before::<PROOF>(b, live));
            *live = both;
            reads(e, live);
        }
        StmtKind::While(e, invs, measure, b) => {
            if PROOF {
                reads(measure, live);
                for inv in invs {
                    reads(inv, live);
                }
            }
            live.extend(before::<PROOF>(b, &Live::new()));
            reads(e, live);
        }
        StmtKind::Match(e, arms) => {
            let mut all = Live::new();
            for (_, b) in arms {
                all.extend(before::<PROOF>(b, live));
            }
            *live = all;
            reads(e, live);
        }
        StmtKind::Return(e) => {
            live.clear();
            reads(e, live);
        }
        StmtKind::ReturnUnit => live.clear(),
        StmtKind::Call(_, args) => {
            for e in args {
                reads(e, live);
            }
        }
        StmtKind::Assert(e) if PROOF => reads(e, live),
        StmtKind::Break | StmtKind::Assert(_) => {}
    }
}

fn scan<'a, const PROOF: bool>(
    body: impl DoubleEndedIterator<Item = &'a Stmt>,
    after: &Live,
) -> Vec<Live> {
    let mut live = after.clone();
    let mut result = vec![live.clone()];
    for s in body.rev() {
        transfer::<PROOF>(s, &mut live);
        result.push(live.clone());
    }
    result.reverse();
    result
}

pub(crate) fn loans(body: &[Stmt], after: &Live) -> Vec<Live> {
    scan::<false>(body.iter(), after)
}

pub(crate) fn registers(body: &[&Stmt]) -> Vec<Live> {
    scan::<true>(body.iter().copied(), &Live::new())
}
