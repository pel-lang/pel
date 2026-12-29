use super::machine::*;

const MAX_FD: Arg = Num(i32::MAX as u64);
const EINTR: Arg = Num(4);
const EIO: u64 = 5;
const EBADF: Arg = Num(9);
const ENOMEM: Arg = Num(12);
const EINVAL: Arg = Num(22);

fn check(b: &mut Body, test: Test, failed: Label) {
    let next = b.block();
    b.end(Exit::If(test, next, failed));
    b.at = next;
}

fn call_int(b: &mut Body, symbol: &str, args: Vec<Arg>) -> Arg {
    let result = b.invoke(symbol, args);
    b.math(Alu::And, result, Num(u32::MAX as u64))
}

fn error(b: &mut Body, linux: bool, retry: Option<Label>) -> Arg {
    let location = if linux { "__errno_location" } else { "__error" };
    let ptr = b.invoke(location, vec![]);
    let code = b.load(ptr, 0, 4);
    if let Some(attempt) = retry {
        check(b, Test(Cc::Ne, code, EINTR), attempt);
    }
    let fallback = b.value(Expr::Flag(Test(Cc::Eq, code, Num(0)), EIO));
    let code = b.math(Alu::Or, code, fallback);
    let sign = Num(1 << 31);
    let biased = b.math(Alu::Xor, code, sign);
    b.math(Alu::Sub, biased, sign)
}

fn open_flags(b: &mut Body, linux: bool, mode: Arg) -> Arg {
    let (create, exclusive, append, cloexec) = if linux {
        (0x40, 0x80, 0x400, 0x80000)
    } else {
        (0x200, 0x800, 0x8, 0x1000000)
    };
    let write = 1 | create;
    let new = b.value(Expr::Flag(Test(Cc::Eq, mode, Num(1)), write | exclusive));
    let add = b.value(Expr::Flag(Test(Cc::Eq, mode, Num(2)), write | append));
    let flags = b.math(Alu::Or, new, add);
    b.math(Alu::Or, flags, Num(cloexec))
}

pub(super) fn open(linux: bool) -> Body {
    let mut b = Body::new("pel_host_os_open", true);
    let path = b.argument();
    let length = b.argument();
    let mode = b.argument();
    let invalid = b.block();
    let exhausted = b.block();
    let attempt = b.block();
    let failed = b.block();

    check(&mut b, Test(Cc::Ls, mode, Num(2)), invalid);
    check(&mut b, Test(Cc::Ne, length, Num(0)), invalid);
    check(&mut b, Test(Cc::Lo, length, Num(i64::MAX as u64)), invalid);
    let nul = b.invoke("memchr", vec![path, Num(0), length]);
    check(&mut b, Test(Cc::Eq, nul, Num(0)), invalid);
    let size = b.math(Alu::Add, length, Num(1));
    let name = b.invoke("malloc", vec![size]);
    check(&mut b, Test(Cc::Ne, name, Num(0)), exhausted);
    b.call("memcpy", vec![name, path, length], &[]);
    let end = b.index(name, length, 1);
    b.store(end, 0, 1, Num(0));
    let flags = open_flags(&mut b, linux, mode);
    b.end(Exit::Jump(attempt));

    b.at = attempt;
    let mut args = vec![name, flags];
    if !linux {
        args.resize(8, Num(0));
    }
    args.push(Num(0o666));
    let fd = call_int(&mut b, "open", args);
    check(&mut b, Test(Cc::Ls, fd, MAX_FD), failed);
    b.call("free", vec![name], &[]);
    b.end(Exit::Return(vec![fd, Num(0)]));

    b.at = failed;
    let code = error(&mut b, linux, Some(attempt));
    b.call("free", vec![name], &[]);
    b.end(Exit::Return(vec![Num(0), code]));
    b.at = invalid;
    b.end(Exit::Return(vec![Num(0), EINVAL]));
    b.at = exhausted;
    b.end(Exit::Return(vec![Num(0), ENOMEM]));
    b
}

fn descriptor(linux: bool, name: &str, operation: &str, retry: bool) -> Body {
    let mut b = Body::new(name, true);
    let fd = b.argument();
    let invalid = b.block();
    let failed = b.block();
    check(&mut b, Test(Cc::Ls, fd, MAX_FD), invalid);
    let attempt = b.at;
    let status = call_int(&mut b, operation, vec![fd]);
    check(&mut b, Test(Cc::Eq, status, Num(0)), failed);
    b.end(Exit::Return(vec![Num(0)]));
    b.at = failed;
    let code = error(&mut b, linux, retry.then_some(attempt));
    b.end(Exit::Return(vec![code]));
    b.at = invalid;
    b.end(Exit::Return(vec![EBADF]));
    b
}

pub(super) fn close(linux: bool) -> Body {
    descriptor(linux, "pel_host_os_close", "close", false)
}

pub(super) fn sync(linux: bool) -> Body {
    descriptor(linux, "pel_host_os_sync", "fsync", true)
}

#[cfg(test)]
mod tests;
