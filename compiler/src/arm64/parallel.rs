use super::machine::*;
use crate::calling::{Argument, Parameters};
use crate::ir::Graph;

#[derive(Clone, Copy)]
pub(super) struct Worker<'a> {
    pub name: &'a str,
    words: usize,
}

pub(super) fn worker<'a>(g: &'a Graph, params: &Parameters) -> Worker<'a> {
    let words = params
        .inputs
        .iter()
        .map(|arg| match *arg {
            Argument::Field(i) if !g.sig.by_address[i] && super::lower::pair(g.sig.inputs[i]) => 2,
            _ => 1,
        })
        .sum();
    Worker {
        name: g.symbol(),
        words,
    }
}

const ENTRY: &str = ".start";

pub(super) fn start(name: &str, worker: Worker<'_>) -> Body {
    let mut b = Body::new(&format!("{name}{ENTRY}"), false);
    let context = b.argument();
    let args = (0..worker.words)
        .map(|i| b.load(context, 8 * (i + 1), 8))
        .collect();
    let status = b.invoke(worker.name, args);
    b.store(context, 0, 8, status);
    b.end(Exit::Return(vec![Num(0)]));
    b
}

pub(super) fn join(name: &str, first: Worker<'_>, second: Worker<'_>, io: bool) -> Body {
    let mut b = Body::new(name, false);
    let left: Vec<_> = (0..first.words).map(|_| b.argument()).collect();
    let right = (0..second.words).map(|_| b.argument()).collect();
    let thread = b.space(8);
    let context = b.space(8 * (first.words + 1));
    for (i, &word) in left.iter().enumerate() {
        b.store(context, 8 * (i + 1), 8, word);
    }
    let entry = b.value(Expr::Sibling(ENTRY));
    let created = b.invoke("pthread_create", vec![thread, Num(0), entry, context]);
    let error = b.math(Alu::And, created, Num(u32::MAX.into()));
    let fallback = b.block();
    let run = b.block();
    let wait = b.block();
    let done = b.block();
    let lost = b.block();
    b.end(Exit::If(Test(Cc::Ne, error, Num(0)), fallback, run));
    b.at = fallback;
    if io {
        b.end(Exit::Return(vec![error]));
    } else {
        let status = b.invoke(first.name, left);
        b.store(context, 0, 8, status);
        b.end(Exit::Jump(run));
    }
    b.at = run;
    let other = b.invoke(second.name, right);
    if io {
        b.end(Exit::Jump(wait));
    } else {
        b.end(Exit::If(Test(Cc::Eq, error, Num(0)), wait, done));
    }
    b.at = wait;
    let handle = b.load(thread, 0, 8);
    let joined = b.invoke("pthread_join", vec![handle, Num(0)]);
    let code = b.math(Alu::And, joined, Num(u32::MAX.into()));
    b.end(Exit::If(Test(Cc::Eq, code, Num(0)), done, lost));
    b.at = lost;
    b.end(Exit::Trap);
    b.at = done;
    let one = b.load(context, 0, 8);
    let result = b.value(Expr::Select(
        Test(Cc::Ne, one, Num(0)),
        one,
        other,
        Alternative::Same,
    ));
    b.end(Exit::Return(vec![result]));
    b
}
