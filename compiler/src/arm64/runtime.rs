use super::machine::*;
use super::Options;

pub(super) fn dispose(target: &str) -> Body {
    let mut b = Body::new(&format!("pel.dispose.{target}"), false);
    let ptr = b.argument();
    let count = b.argument();
    let pos = b.reg();
    b.set(pos, Expr::Copy(count));
    let test = b.block();
    let call = b.block();
    let done = b.block();
    b.end(Exit::Jump(test));
    b.at = test;
    b.end(Exit::If(Test(Cc::Ne, Var(pos), Num(0)), call, done));
    b.at = call;
    b.set(pos, Expr::Math(Alu::Sub, Var(pos), Num(1)));
    let at = b.index(ptr, Var(pos), 16);
    b.call(target, vec![at], &[]);
    b.end(Exit::Jump(test));
    b.at = done;
    b.end(Exit::Return(Vec::new()));
    b
}

pub(super) fn io(action: &str, options: &Options<'_>) -> Body {
    let mut b = Body::new(&format!("pel.{action}"), false);
    let fd = b.argument();
    let base = b.argument();
    let n = b.argument();
    let invalid = b.block();
    let attempt = b.block();
    let ok = b.block();
    let done = b.block();
    let bad = b.block();
    let error = b.block();
    let abort = b.block();
    b.end(Exit::If(
        Test(Cc::Ls, fd, Num(i32::MAX as u64)),
        attempt,
        invalid,
    ));
    b.at = invalid;
    b.end(Exit::Return(vec![Num(0), Num(9)]));
    b.at = attempt;
    let symbol = if options.hooks {
        format!("pel_{action}")
    } else {
        action.into()
    };
    let size = b.invoke(&symbol, vec![fd, base, n]);
    b.end(Exit::If(
        Test(Cc::Ls, size, Num(i64::MAX as u64)),
        ok,
        error,
    ));
    b.at = ok;
    b.end(Exit::If(Test(Cc::Ls, size, n), done, bad));
    b.at = done;
    b.end(Exit::Return(vec![size, Num(0)]));
    b.at = bad;
    b.end(Exit::Return(vec![Num(0), Num(5)]));
    b.at = error;
    let ptr = b.invoke(
        if options.linux {
            "__errno_location"
        } else {
            "__error"
        },
        Vec::new(),
    );
    let code = b.load(ptr, 0, 4);
    b.end(Exit::If(Test(Cc::Eq, code, Num(4)), attempt, abort));
    b.at = abort;
    let report = b.block();
    b.end(Exit::If(Test(Cc::Ne, code, Num(0)), report, bad));
    b.at = report;
    b.end(Exit::Return(vec![Num(0), code]));
    b
}
