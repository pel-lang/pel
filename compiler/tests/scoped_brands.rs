mod support;

use pel_compiler::{
    arm64, compile,
    workspace::{Session, Workspace},
};

const PROVIDER: &str = "
seal {
    affine struct Owner[S] { log: &mut [usize], tag: usize, mode: usize }
    struct Ticket[S] { tag: usize }

    private fn finish[S](owner: &mut Owner[S]) -> error {
        owner.log[0] = owner.log[0] + 1;
        owner.log[1] = owner.tag;
        if owner.mode == 4 || owner.mode == 5 { return 44; }
        return 0;
    }

    generative fn acquire[S](log: &mut [usize], tag: usize, mode: usize)
        -> (Owner[S], error) finally finish[S] {
        if mode == 1 { fail 11; }
        return (Owner[S] { log: log, tag: tag, mode: mode }, 0);
    }

    fn ticket[S](owner: &Owner[S]) -> Ticket[S] {
        return Ticket[S] { tag: owner.tag };
    }

    fn update[S](owner: &mut Owner[S], t: &Ticket[S]) -> error {
        owner.tag = t.tag + 10;
        return 0;
    }
}";

const RUN: &str = "
pub fn run(log: &mut [usize], mode: usize) -> error {
    {
        using owner = brand S in acquire(log, 7, mode)?;
        let t = ticket(owner);
        update(owner, t)?;
        if mode == 2 { fail 22; }
        if mode == 3 { return 0; }
        if mode == 5 { fail 55; }
        if mode == 6 { let fault = 1 / (mode - 6); }
    }
    log[2] = log[0] + 1;
    return 0;
}";

const PAIR: &str = "
pub fn pair(left: &mut [usize], right: &mut [usize]) -> error {
    using a = brand A in acquire(left, 1, 0)?;
    using b = brand B in acquire(right, 2, 0)?;
    let x = ticket(a);
    let y = ticket(b);
    update(a, x)?;
    update[B](b, y)?;
    return 0;
}";

#[test]
fn every_successful_acquisition_registers_one_matching_finalizer() {
    for share in [false, true] {
        let discarded = "
            pub fn ignored(left:&mut [usize], right:&mut [usize], mode:usize)->error {
                using _ = brand X in acquire(left, 7, 0)?;
                using _ = brand Y in acquire(right, 9, mode)?;
                return 0;
            }";
        let module = compile(&format!("{PROVIDER}{RUN}{PAIR}{discarded}"), &[], share).unwrap();
        let count = module
            .graphs
            .iter()
            .filter(|g| g.symbol().starts_with("pel_local.finish."))
            .count();
        assert_eq!(count, if share { 1 } else { 5 });
        let options = arm64::Options {
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        let image = arm64::compile(&module, &options).unwrap();
        support::function(&image, "pair", false, &[]);
        support::run(
            &image,
            r#"
extern W run(W *, W, W);
extern W pair(W *, W, W *, W);
extern W ignored(W *, W, W *, W, W);
int main(void) {
    const W errors[] = {0,11,22,0,44,55,33};
    for (W i = 0; i < 7; ++i) {
        W log[3] = {0};
        if (run(log,3,i) != errors[i]) return 10+i;
        if (log[0] != (i != 1)) return 20+i;
        if (log[1] != (i == 1 ? 0 : 17)) return 30+i;
        if (log[2] != (i == 0 ? 2 : 0)) return 40+i;
    }
    W left[2]={0}, right[2]={0};
    if (pair(left,2,right,2)) return 51;
    if (left[0]!=1 || left[1]!=11 || right[0]!=1 || right[1]!=12) return 52;
    if (ignored(left,2,right,2,0) || left[0]!=2 || right[0]!=2) return 53;
    if (ignored(left,2,right,2,1)!=11 || left[0]!=3 || right[0]!=2) return 54;
    if (ignored(left,2,right,2,5)!=44 || left[0]!=4 || right[0]!=3) return 55;
    return 0;
}
"#,
        );
    }
}

fn reject(source: &str, reason: &str) {
    for share in [false, true] {
        let error = compile(source, &[], share).unwrap_err();
        assert!(error.contains(reason), "expected {reason}, got {error}");
    }
}

#[test]
fn a_brand_requires_a_matching_acquisition_and_cannot_cross_scopes() {
    let source = format!("{PROVIDER}{RUN}{PAIR}");
    for (old, new, reason) in [
        ("update(a, x)", "update(a, y)", "conflicting types"),
        (
            "update[B](b, y)",
            "update[B](b, x)",
            "record type or access mode mismatch",
        ),
        ("brand B", "brand A", "fresh type name"),
        (
            "log[2] =",
            "let t = ticket[S](owner); log[2] =",
            "expected an element type",
        ),
        (
            "let t =",
            "let stolen = move(owner); let t =",
            "borrowed record",
        ),
        ("let t =", "let n = log[0]; let t =", "live view"),
        ("generative fn", "fn", "generative function"),
        ("finally finish[S]", "", "with a finalizer"),
        (
            "finally finish[S]",
            "finally finish[usize]",
            "compatible finalizer",
        ),
        (
            "finish[S](owner: &mut",
            "finish[S](owner: &",
            "compatible finalizer",
        ),
        (
            "Owner[S]) -> error {",
            "Owner[S]) -> error with io {",
            "compatible finalizer",
        ),
        ("7, mode)?", "7, mode)", "fallible scoped call"),
        (
            "brand S in acquire(",
            "acquire[usize](",
            "generative function",
        ),
        ("using owner", "let mut owner", "using binding"),
        (
            "7, mode)?",
            "acquire[usize](log, 8, 0)?, mode)?",
            "generative function",
        ),
    ] {
        reject(&source.replace(old, new), reason);
    }
    reject(
        &format!(
            "{PROVIDER}
        fn leak[B](log: &mut [usize]) -> (Ticket[B], error) {{
            using owner = brand S in acquire(log, 1, 0)?;
            return (ticket(owner), 0);
        }}
        pub fn test(log: &mut [usize]) -> error {{ let t = leak[usize](log)?; return 0; }}
    "
        ),
        "incompatible record",
    );
}

#[test]
fn the_remaining_arguments_support_inference_and_an_editable_context() {
    let text = "
    struct Pool { n: usize }
    seal {
        affine struct Lease[S,T] { count: usize }
        private fn restore[S,T](pool: &mut Pool, lease: &mut Lease[S,T]) -> error {
            pool.n = pool.n - lease.count;
            return 0;
        }
        generative fn reserve[S,T](pool: &mut Pool, cells: &[T])
            -> (Lease[S,T], error) finally restore[S,T] {
            pool.n = pool.n + cells.len();
            return (Lease[S,T] { count: cells.len() }, 0);
        }
    }
    pub fn balance(input: &[u8]) -> error {
        let mut c = Pool { n: 0 };
        { using x = brand A in reserve(c, input)?; }
        { using y = brand A in reserve[u8](c, input)?; }
        return c.n;
    }";
    for share in [false, true] {
        compile(text, &[], share).unwrap();
    }
    reject(
        &text.replace("finally restore[S,T]", "finally restore[T,S]"),
        "compatible finalizer",
    );
}

#[test]
fn imported_acquisitions_recheck_invalid_edits_and_restoration() {
    let client = "
    use resources: acquire as open, ticket, update, Owner, Ticket;
    fn route[A,B](a: &mut Owner[A], b: &mut Owner[B], x: &Ticket[A], y: &Ticket[B]) -> error {
        update[A](a, x)?;
        update[B](b, y)?;
        return 0;
    }
    pub fn pair(left: &mut [usize], right: &mut [usize]) -> error {
        using a = brand A in open(left, 1, 0)?;
        using b = brand B in open(right, 2, 0)?;
        let x = ticket(a);
        let y = ticket(b);
        route(a, b, x, y)?;
        return 0;
    }";
    for share in [false, true] {
        let mut w = Workspace::default();
        w.set(w.revision(), "resources", PROVIDER).unwrap();
        w.set(w.revision(), "client", client).unwrap();
        let mut session = Session::default();
        let expected = w
            .snapshot("client", "pair")
            .unwrap()
            .compile(share)
            .unwrap()
            .info();
        session
            .analyze_with(&mut w, "client", "pair", share)
            .unwrap();
        for (old, bad, reason, local) in [
            (
                "update[B](b, y)",
                "update[B](b, x)",
                "record type or access mode mismatch",
                true,
            ),
            ("brand B", "brand A", "fresh type name", false),
            (
                "brand B in open(",
                "open[usize](",
                "generative function",
                false,
            ),
        ] {
            let start = client.find(old).unwrap();
            w.edit(w.revision(), "client", start..start + old.len(), bad)
                .unwrap();
            let error = session
                .analyze_with(&mut w, "client", "pair", share)
                .unwrap_err();
            assert!(error.contains(reason), "{error}");
            assert!(session.program(&w, "client", "pair").is_none());
            w.edit(w.revision(), "client", start..start + bad.len(), old)
                .unwrap();
            let restored = session
                .analyze_with(&mut w, "client", "pair", share)
                .unwrap();
            if local && !share {
                assert!(!restored.rebuilt);
            }
            assert_eq!(
                session.program(&w, "client", "pair").unwrap().info(),
                expected
            );
        }
    }
}
