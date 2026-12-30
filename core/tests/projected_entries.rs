use pel_core::parse::{
    self,
    module::{Entries, Imports, Retained},
};

struct Edits<'a> {
    index: Imports<'a>,
    saved: Retained,
}

impl<'a> Edits<'a> {
    fn new(used: &[&'a str]) -> Self {
        Self {
            index: Imports::new(used),
            saved: Retained::default(),
        }
    }

    fn compare(&mut self, src: &str, name: &str, used: &[&str]) -> Result<String, String> {
        let cold = Imports::new(used)
            .focus(src, name)
            .and_then(|text| parse::parse(&text).map(|f| (text, f)));
        let projected = self.saved.inventory(&self.index, src, name, used);
        let (text, expected) = match cold {
            Ok(pair) => pair,
            Err(error) => {
                assert_eq!(projected.err().as_ref(), Some(&error));
                assert!(self.saved.entries(&["old".into()]).is_err());
                return Err(error);
            }
        };
        let (chosen, program) = projected.unwrap();
        assert_eq!(chosen, text);
        assert!(program == expected);
        let mut names = expected
            .helpers
            .iter()
            .map(|f| f.name.clone())
            .collect::<Vec<_>>();
        names.push(expected.name.clone());
        let entries = Entries::new(&text, &[]).unwrap();
        for attempt in 0..2 {
            if attempt == 1 {
                names.reverse();
                names.push("absent".into());
            }
            let bodies = self.saved.entries(&names).unwrap();
            let wanted = names.iter().map(|n| entries.body(n)).collect::<Vec<_>>();
            assert_eq!(bodies, wanted);
        }
        Ok(text)
    }
}

#[test]
fn projections_bind_the_current_typed_closure_and_places() {
    let root = "use a; use b;
        pub fn run(x: usize) -> usize { return take(x) + other(x); }
        pub fn alt(x: usize) -> usize { return other(x); }";
    let a = "use base;
        fn pick(x: usize) -> usize { return bump(x) + 3; }
        fn take(x: usize) -> usize { return pick(x); }";
    let base = "fn bump(x: usize) -> usize { return x + 2; }
        fn idle(x: usize) -> usize { return 100; }";
    let b = "fn pick(x: usize) -> usize { return x + 4; }
        fn other(x: usize) -> usize { return pick(x); }";
    let original = [a, base, b];
    let mut edits = Edits::new(&original);
    let text = edits.compare(root, "run", &original).unwrap();
    assert!(text.contains("pick_in_a") && text.contains("pick_in_b"));
    for edit in ["7", "0xffff", "1_024", "8", "0", "2"] {
        let change = base.replace("+ 2", &format!("*  {edit}"));
        let updated = edits.compare(root, "run", &[a, &change, b]).unwrap();
        assert!(updated.contains(&format!("*  {edit}")));
    }
    let idle = base.replace("100", "missing()");
    assert_eq!(edits.compare(root, "run", &[a, &idle, b]).unwrap(), text);
    let moved = format!("\n\n{a}");
    assert_ne!(
        edits.compare(root, "run", &[&moved, base, b]).unwrap(),
        text
    );
    let branch = root.replace("take(x) + other(x)", "take(x)");
    assert!(!edits
        .compare(&branch, "run", &original)
        .unwrap()
        .contains("fn other"));
    assert!(!edits
        .compare(root, "alt", &original)
        .unwrap()
        .contains("fn take"));
    let changed = root.replace("use a;", "use first;");
    assert_ne!(edits.compare(&changed, "run", &original).unwrap(), text);
    for bad in [
        &[b, base, a][..],
        &[a, base],
        &[a, base, b, a],
        &[a, "fn oops(", b],
    ] {
        edits.compare(root, "run", bad).unwrap_err();
        assert_eq!(edits.compare(root, "run", &original).unwrap(), text);
    }
}

#[test]
fn literals_and_reordered_generic_helpers_revalidate_after_errors() {
    let file = "fn id[T](x: T) -> T { return x; }
        fn choose(s: &[u8]) -> usize {
            if s == b\"abc\" { return id[usize](1); }
            return id[usize](2);
        }";
    let src = "use tag; pub fn run(s: &[u8]) -> usize { return choose(s); }";
    let mut edits = Edits::new(&[file]);
    for word in ["abc", "abcd", "a\\x00c", "xyz", "xyz"] {
        let changed = file.replace("abc", word);
        let value = edits.compare(src, "run", &[&changed]).unwrap();
        assert!(value.contains(word));
    }
    let unresolved = file.replace("usize](2)", "usize](missing)");
    let selected = edits.compare(src, "run", &[&unresolved]).unwrap();
    assert!(selected.contains("id_usize(missing)"));
    for invalid in [
        file.replace("abc", "\\xgg"),
        file.replace("(1)", "(18446744073709551616)"),
        file.replace("usize](2)", "usize](2 + )"),
        file.replace("return id", "return + id"),
    ] {
        edits.compare(src, "run", &[&invalid]).unwrap_err();
        edits.compare(src, "run", &[file]).unwrap();
    }
}
