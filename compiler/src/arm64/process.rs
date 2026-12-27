use super::machine::*;
use crate::object::{Object, Symbol};

pub(super) fn storage(image: &mut Object) {
    assert!(image.data.is_empty() && image.constants.is_empty());
    image.data.resize(16, 0);
    image.constants.push(Symbol {
        name: "pel.arguments".into(),
        offset: 0,
        size: image.data.len(),
        public: false,
    });
}

pub(super) fn main(args: bool) -> Body {
    let mut b = Body::new("main", true);
    if args {
        let argc = b.argument();
        let argv = b.argument();
        let remaining = b.math(Alu::Sub, argc, Num(1));
        let remaining = b.math(Alu::And, remaining, Num(u32::MAX.into()));
        let skip = b.value(Expr::Flag(Test(Cc::Lo, remaining, Num(i32::MAX as u64)), 1));
        let count = b.math(Alu::Mul, remaining, skip);
        let values = b.index(argv, skip, 8);
        let slot = b.value(Expr::Static(0));
        b.store(slot, 0, 8, count);
        b.store(slot, 8, 8, values);
    }
    let status = b.invoke("pel_entry", vec![]);
    let failed = b.value(Expr::Flag(Test(Cc::Ne, status, Num(0)), 1));
    b.end(Exit::Return(vec![failed]));
    b
}

pub(super) fn count() -> Body {
    let mut b = Body::new("pel_host_os_arg_count", true);
    let slot = b.value(Expr::Static(0));
    let count = b.load(slot, 0, 8);
    b.end(Exit::Return(vec![count]));
    b
}

pub(super) fn argument() -> Body {
    let mut b = Body::new("pel_host_os_argument", true);
    let index = b.argument();
    let out = b.argument();
    let capacity = b.argument();
    let found = b.block();
    let invalid = b.block();
    let check = b.block();
    let short = b.block();
    let copy = b.block();
    let done = b.block();

    let slot = b.value(Expr::Static(0));
    let count = b.load(slot, 0, 8);
    let values = b.load(slot, 8, 8);
    b.end(Exit::If(Test(Cc::Lo, index, count), found, invalid));
    b.at = invalid;
    b.end(Exit::Return(vec![Num(0), Num(22)]));
    b.at = found;
    let address = b.index(values, index, 8);
    let text = b.load(address, 0, 8);
    let size = b.invoke("strlen", vec![text]);
    b.end(Exit::If(Test(Cc::Eq, capacity, Num(0)), done, check));
    b.at = check;
    b.end(Exit::If(Test(Cc::Lo, capacity, size), short, copy));
    b.at = short;
    b.end(Exit::Return(vec![Num(0), Num(34)]));
    b.at = copy;
    b.call("memcpy", vec![out, text, size], &[]);
    b.end(Exit::Jump(done));
    b.at = done;
    b.end(Exit::Return(vec![size, Num(0)]));
    b
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arm64::encode;

    fn image(args: bool) -> Object {
        let mut image = Object::default();
        if args {
            storage(&mut image);
            encode::function(&mut image, count()).unwrap();
            encode::function(&mut image, argument()).unwrap();
        }
        encode::function(&mut image, main(args)).unwrap();
        image
    }

    #[test]
    fn writable_arguments_are_opt_in() {
        let plain = image(false);
        assert!(plain.data.is_empty() && plain.constants.is_empty());
        assert_eq!(plain.relocations.len(), 1);
        assert_eq!(plain.relocations[0].name, "pel_entry");
        let args = image(true);
        assert_eq!(args.data, [0; 16]);
        assert_eq!(args.constants.len(), 1);
        assert!(!args.constants[0].public);
        for (linux, immutable, mutable) in
            [(true, ".rodata", ".data"), (false, "__const", "__data")]
        {
            let normal = args.encode(linux).unwrap();
            let writable = args.encode_writable(linux).unwrap();
            let contains =
                |bytes: &[u8], s: &str| bytes.windows(s.len()).any(|w| w == s.as_bytes());
            assert!(contains(&normal, immutable) && !contains(&normal, mutable));
            assert!(contains(&writable, mutable) && !contains(&writable, immutable));
            assert_eq!(args.encode(linux).unwrap(), normal);
        }
    }

    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
    #[test]
    fn startup_and_argument_access() {
        use std::{env, fs, process};

        let dir = env::temp_dir().join(format!("pel-process-{}", process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("entry.c"), ENTRY).unwrap();
        let linux = cfg!(target_os = "linux");
        for args in [false, true] {
            let object = if args {
                image(true).encode_writable(linux)
            } else {
                image(false).encode(linux)
            };
            fs::write(dir.join("process.o"), object.unwrap()).unwrap();
            let linked = process::Command::new("cc")
                .current_dir(&dir)
                .arg(if args { "-DARGS=1" } else { "-DARGS=0" })
                .args(["entry.c", "process.o", "-o", "program"])
                .status()
                .unwrap();
            assert!(linked.success());
            let run = |argv: &[&str]| {
                process::Command::new(dir.join("program"))
                    .args(argv)
                    .status()
                    .unwrap()
                    .code()
            };
            assert_eq!(run(&[]), Some(1));
            assert_eq!(run(&["", "a b", "é"]), Some(i32::from(!args)));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
    const ENTRY: &str = r#"
#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <string.h>
#if ARGS
typedef struct { uint64_t size, error; } Result;
uint64_t pel_host_os_arg_count(void);
Result pel_host_os_argument(uint64_t, uint8_t *, uint64_t);

static void check(uint64_t index, const char *text) {
    size_t n = strlen(text);
    Result r = pel_host_os_argument(index, NULL, 0);
    assert(r.size == n && !r.error);
    for (size_t cap = 1; cap <= n + 1; cap++) {
        uint8_t out[8], expected[8];
        memset(out, 0xa5, sizeof out);
        memcpy(expected, out, sizeof out);
        if (cap >= n) memcpy(expected + 1, text, n);
        r = pel_host_os_argument(index, out + 1, cap);
        assert(r.size == (cap < n ? 0 : n));
        assert(r.error == (cap < n ? ERANGE : 0));
        assert(!memcmp(out, expected, sizeof out));
    }
}
#endif

uint64_t pel_entry(void) {
#if ARGS
    uint64_t n = pel_host_os_arg_count();
    Result r = pel_host_os_argument(n, NULL, 0);
    assert(!r.size && r.error == EINVAL);
    uint8_t out = 7;
    r = pel_host_os_argument(UINT64_MAX, &out, 1);
    assert(!r.size && r.error == EINVAL && out == 7);
    if (n) {
        assert(n == 3);
        check(0, "");
        check(1, "a b");
        check(2, "\xc3\xa9");
        return 0;
    }
#endif
    return UINT64_C(1) << 32;
}
"#;
}
