use pel_core::parse::module;
use std::io::{Read, Write};
use std::process::{Child, Command, Stdio};

const SOURCE: &str = "use parts;
pub fn execute(args: &[u8], slots: &mut [u64], tape: &mut [u8]) -> usize with io
    stack 512
    requires slots.len() == ITEMS, tape.len() >= 3
{
    return encode(args.len());
}
";
const PARTS: &str = "const ITEMS: usize = 9;
fn encode(x: usize) -> usize { return x + 2; }
";

struct Launch(Child);

impl Launch {
    fn start() -> Self {
        Self::worker(&[])
    }

    fn worker(args: &[&str]) -> Self {
        let worker = Command::new(env!("CARGO_BIN_EXE_pel-core"))
            .args(["launch", "execute"])
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        Self(worker)
    }

    fn send(&mut self, data: &[u8]) {
        self.0.stdin.as_mut().unwrap().write_all(data).unwrap();
    }

    fn take(&mut self, data: &mut [u8]) {
        self.0.stdout.as_mut().unwrap().read_exact(data).unwrap();
    }

    fn number(&mut self) -> usize {
        let mut n = [0; 4];
        self.take(&mut n);
        u32::from_be_bytes(n) as usize
    }

    fn bytes(&mut self) -> Vec<u8> {
        let mut data = vec![0; self.number()];
        self.take(&mut data);
        data
    }

    fn text(&mut self) -> String {
        String::from_utf8(self.bytes()).unwrap()
    }

    fn image(&mut self) -> Result<(Vec<u8>, String, String), String> {
        self.send(b"=");
        self.reply()?;
        let built = self.number();
        assert!(self.number() >= built);
        Ok((self.bytes(), self.text(), self.text()))
    }

    fn reply(&mut self) -> Result<(), String> {
        let mut status = [0];
        self.take(&mut status);
        match status {
            [0] => Ok(()),
            [1] => Err(self.text()),
            _ => panic!("unexpected status"),
        }
    }

    fn request(&mut self, operation: u8, source: &[u8], imports: &[&[u8]]) {
        self.send(&[operation]);
        self.send(&(imports.len() as u32).to_be_bytes());
        for part in std::iter::once(source).chain(imports.iter().copied()) {
            self.send(&(part.len() as u32).to_be_bytes());
            self.send(part);
        }
    }

    fn snapshot(&mut self, source: &[u8], imports: &[&[u8]]) -> Result<(String, String), String> {
        self.request(b'?', source, imports);
        self.reply()?;
        Ok((self.text(), self.text()))
    }

    fn preview(&mut self, root: &str, parts: &str) -> Vec<(String, String)> {
        self.request(b'+', root.as_bytes(), &[parts.as_bytes()]);
        let mut status = [0];
        self.take(&mut status);
        assert_eq!(status, [2]);
        (0..self.number())
            .map(|_| (self.text(), self.text()))
            .collect()
    }

    fn select(&mut self, source: &str, imports: &[&str], sizes: &str) {
        let expected = module::select(source, "execute", imports).unwrap();
        let imports = imports.iter().map(|s| s.as_bytes()).collect::<Vec<_>>();
        let (text, given) = self.snapshot(source.as_bytes(), &imports).unwrap();
        assert_eq!(text, expected);
        assert_eq!(given, sizes);
    }

    fn rooms(&mut self, sizes: &[u64]) -> Result<(), String> {
        self.send(b"!");
        self.send(&(sizes.len() as u32).to_be_bytes());
        for size in sizes {
            self.send(&size.to_be_bytes());
        }
        self.reply()
    }

    fn done(mut self) {
        self.0.stdin.take();
        assert!(self.0.wait().unwrap().success());
    }
}

#[test]
fn edits_reselect_the_source_and_recheck_each_room_vector() {
    let mut launch = Launch::start();
    assert!(launch.rooms(&[9, 3]).is_err());
    let changed = PARTS.replace("x + 2", "x + 4");
    for own in [PARTS, PARTS, &changed] {
        launch.select(SOURCE, &[own], "9\n-\n");
        launch.rooms(&[9, 3]).unwrap();
        for bad in [[72, 3], [9, 2], [u64::MAX, 3]] {
            let error = launch.rooms(&bad).unwrap_err();
            assert!(
                error.contains("line 4") && error.contains("requires"),
                "{error}"
            );
        }
        launch.rooms(&[9, 4]).unwrap();
    }
    let more = PARTS.replace("= 9", "= 8");
    launch.select(SOURCE, &[&more], "8\n-\n");
    assert!(launch.rooms(&[9, 3]).is_err());
    launch.rooms(&[8, 3]).unwrap();
    launch.select(&SOURCE.replace(">= 3", ">= 4"), &[&more], "8\n-\n");
    assert!(launch.rooms(&[8, 3]).is_err());
    launch.rooms(&[8, 4]).unwrap();
    launch.done();
}

#[test]
fn failed_selection_discards_the_entry_and_recovers_from_invalid_text() {
    let mut launch = Launch::start();
    let original = PARTS.as_bytes();
    let unreadable = format!("{SOURCE}\nfn unused(x: usize) -> usize {{ return ; }}\n");
    let broken = PARTS.replace("x + 2", ";");
    for (source, used) in [
        (unreadable.as_str(), vec![PARTS]),
        (SOURCE, vec![broken.as_str()]),
        (SOURCE, vec![]),
        (SOURCE, vec![PARTS, PARTS]),
    ] {
        launch.select(SOURCE, &[PARTS], "9\n-\n");
        let expected = module::select(source, "execute", &used).unwrap_err();
        let files = used.iter().map(|s| s.as_bytes()).collect::<Vec<_>>();
        let rejected = launch.snapshot(source.as_bytes(), &files).unwrap_err();
        assert_eq!(rejected, expected);
        assert!(launch.rooms(&[9, 3]).is_err());
    }
    launch.select(SOURCE, &[PARTS], "9\n-\n");
    assert!(launch.snapshot(b"\xff", &[original]).is_err());
    assert!(launch.rooms(&[9, 3]).is_err());
    launch.select(SOURCE, &[PARTS], "9\n-\n");
    launch.rooms(&[9, 3]).unwrap();
    launch.done();
}

#[test]
fn unchanged_call_sites_see_changes_in_other_modules() {
    let mut launch = Launch::start();
    let source = SOURCE.replace("use parts;", "use parts; use conflict;");
    let hidden = "fn something(x: usize) -> usize { return x; }";
    let ambiguous = hidden.replace("something", "encode");
    launch.select(&source, &[PARTS, hidden], "9\n-\n");
    let error = launch
        .snapshot(source.as_bytes(), &[PARTS.as_bytes(), ambiguous.as_bytes()])
        .unwrap_err();
    assert!(error.contains("in both"), "{error}");
    assert!(launch.rooms(&[9, 3]).is_err());
    launch.select(
        &source.replace("use parts;", "use parts: encode;"),
        &[PARTS, &ambiguous],
        "9\n-\n",
    );
    launch.rooms(&[9, 3]).unwrap();
    launch.done();
}

#[test]
fn checks_follow_imported_contracts_and_argument_dependencies() {
    let mut launch = Launch::start();
    let root = SOURCE.replace("tape.len() >= 3", "large(tape.len()) == true");
    let parts = format!("spec fn large(n: usize) -> bool {{ n >= 3 }}\n{PARTS}");
    launch.select(&root, &[&parts], "9\n-\n");
    launch.rooms(&[9, 3]).unwrap();
    launch.select(&root, &[&parts.replace(">= 3", ">= 5")], "9\n-\n");
    assert!(launch.rooms(&[9, 3]).is_err());
    launch.rooms(&[9, 5]).unwrap();
    let needs_args = SOURCE.replace(">= 3", ">= args.len()");
    launch.select(&needs_args, &[PARTS], "9\n-\n");
    let error = launch.rooms(&[9, 5]).unwrap_err();
    assert!(error.contains("depends on the arguments"), "{error}");
    launch.select(SOURCE, &[PARTS], "9\n-\n");
    launch.rooms(&[9, 3]).unwrap();
    launch.done();
}

#[test]
fn the_selected_program_must_also_parse_as_an_entry() {
    let mut launch = Launch::start();
    let borrowed = "pub fn execute(s: &[u8]) -> &[u8] from s { return s; }";
    let text = module::select(borrowed, "execute", &[]).unwrap();
    let expected = pel_core::flow::sizes(&text).unwrap_err();
    launch.select(SOURCE, &[PARTS], "9\n-\n");
    let rejected = launch.snapshot(borrowed.as_bytes(), &[]).unwrap_err();
    assert_eq!(rejected, expected);
    assert!(launch.rooms(&[9, 3]).is_err());
    launch.select(SOURCE, &[PARTS], "9\n-\n");
    launch.rooms(&[9, 3]).unwrap();
    launch.done();
}

#[test]
fn provisional_bodies_match_fresh_entries_and_cannot_install_a_failed_selection() {
    let mut worker = Launch::worker(&["linux", "second", "encode"]);
    let root = SOURCE.replace(
        "return encode(args.len());",
        "return second(encode(args.len()));",
    ) + "fn unused() -> usize { return b\"idle\"; }\n";
    let parts = "const ITEMS: usize = 9;
        fn inner(x: usize) -> usize { return x / 2; }
        fn encode(x: usize) -> usize { return inner(x); }
        fn second(y: usize) -> usize { return y / 3; }";
    let changed = parts.replace("x / 2", "x  / 128");
    let more = changed.replace("y / 3", "y / 7");
    let declaration = more.replace("ITEMS: usize = 9", "ITEMS: usize = 8");
    let recovered = declaration.replace("x  / 128", "x / 4");
    let expected = |src: &str| {
        let entries = module::Entries::new(src, &[]).unwrap();
        ["second", "encode"].map(|name| (name.to_string(), entries.body(name).unwrap()))
    };
    for (text, warm, items) in [
        (parts, false, 9),
        (changed.as_str(), true, 9),
        (&more, true, 9),
        (&declaration, false, 8),
        (&recovered, true, 8),
        (&recovered, true, 8),
    ] {
        let selected = module::select(&root, "execute", &[text]).unwrap();
        let sent = worker.preview(&root, text);
        if warm {
            assert_eq!(sent, expected(&selected));
        } else {
            assert!(sent.is_empty());
        }
        worker.reply().unwrap();
        assert_eq!(worker.text(), selected);
        assert_eq!(worker.text(), format!("{items}\n-\n"));
        worker.rooms(&[items, 3]).unwrap();
        worker.image().unwrap();
    }
    let bad = root.replace("idle", "bad\\z");
    let previous = module::select(&root, "execute", &[&recovered]).unwrap();
    assert_eq!(worker.preview(&bad, &recovered), expected(&previous));
    let rejected = module::select(&bad, "execute", &[&recovered]).unwrap_err();
    assert_eq!(worker.reply().unwrap_err(), rejected);
    assert!(worker.image().is_err());
    worker.select(&root, &[&recovered], "8\n-\n");
    worker.rooms(&[8, 3]).unwrap();
    worker.image().unwrap();
    worker.done();
}

#[test]
fn incomplete_frames_have_counted_errors() {
    for partial in [b"?\0\0".as_slice(), b"+\0\0", b"!\0\0\0\x01\0"] {
        let mut launch = Launch::start();
        launch.send(partial);
        launch.0.stdin.take();
        assert!(launch.reply().unwrap_err().contains("incomplete"));
        launch.done();
    }
}

#[test]
fn compilation_uses_the_whole_selected_program_and_cannot_use_a_failed_request() {
    use pel_core::flow::separate::Session;

    for target in ["linux", "macos"] {
        let mut worker = Launch::worker(&[target, "encode"]);
        let names = ["encode".to_string()];
        assert!(worker.image().is_err());
        let mut parts =
            "const ITEMS: usize = 9;\nfn add0(n: usize) -> usize { return n; }\n".to_string();
        for i in 1..=32 {
            let prior = i - 1;
            parts.push_str(&format!(
                "fn add{i}(n: usize) -> usize {{ return add{prior}(n) + {i}; }}\n"
            ));
        }
        parts.push_str("fn encode(x: usize) -> usize { return add32(x); }\n");
        let second = parts.replace("n) + 3;", "n) + 5;");
        let third = second.replace("n) + 24;", "n) + 29;");
        let last = third.replace("n) + 5;", "n) + 120;");
        for text in [&parts, &second, &third, &last, &parts] {
            let (src, _) = worker
                .snapshot(SOURCE.as_bytes(), &[text.as_bytes()])
                .unwrap();
            worker.rooms(&[9, 3]).unwrap();
            let fresh = Session::new(target, &names).unwrap().compile(&src).unwrap();
            let (raw, facts, regions) = worker.image().unwrap();
            assert_eq!(fresh.body, raw);
            assert_eq!(fresh.facts, facts);
            let [r] = fresh.regions.as_slice() else {
                panic!("expected one region")
            };
            assert_eq!(regions, format!("encode\t{}\t{}\n", r.offset, r.size));
            assert_eq!(raw, worker.image().unwrap().0);
            assert!(worker.snapshot(SOURCE.as_bytes(), &[b"?"]).is_err());
            assert!(worker.image().is_err());
        }
        worker.done();
    }
}
