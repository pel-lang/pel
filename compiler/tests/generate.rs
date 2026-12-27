use pel_compiler::arm64::{self, Abi};
use pel_compiler::build;
use pel_compiler::workspace::{Emission, Generator, Settings, Workspace};

const TRAP: [u8; 4] = 0xd4200000u32.to_le_bytes();

fn has(data: &[u8], bytes: &[u8]) -> bool {
    data.windows(bytes.len()).any(|chunk| chunk == bytes)
}

const PORTS: &str = include_str!("../programs/vector.pel");
const SORT: &str = concat!(
    include_str!("../programs/stable.pel"),
    "\n",
    include_str!("../programs/bytes.pel"),
    "\n",
    include_str!("../programs/sort.pel")
);

fn program() -> (Workspace, Settings) {
    let mut world = Workspace::default();
    world.set(0, "lib", PORTS).unwrap();
    world.set(1, "app", &format!("use lib;\n{SORT}")).unwrap();
    (
        world,
        Settings {
            width: 1,
            ranges: true,
            executable: true,
            ..Default::default()
        },
    )
}

fn amend(world: &mut Workspace, name: &str, text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1);
    let begin = text.find(from).unwrap();
    let result = world
        .edit(world.revision(), name, begin..begin + from.len(), to)
        .unwrap();
    assert!(result.changed);
    text.replace(from, to)
}

fn generate(g: &mut Generator, w: &mut Workspace, s: Settings, base: u64) -> Emission {
    g.generate(w, "app", "sort_all", s, base).unwrap()
}

fn expected(text: &str, settings: Settings) -> Vec<Vec<u8>> {
    let (mut fresh, _) = program();
    fresh.set(fresh.revision(), "lib", text).unwrap();
    let emission = generate(&mut Generator::default(), &mut fresh, settings, 0);
    assert!(emission.reset);
    assert_eq!(emission.total, emission.chunks.len());
    emission.chunks.into_iter().map(|v| v.1).collect()
}

#[test]
fn overlays_match_fresh_code_across_generations_and_abis() {
    for abi in [Abi::Fields, Abi::Mixed, Abi::Indirect] {
        for width in [0, 1, 4, 12, usize::MAX] {
            let (mut w, mut s) = program();
            s.abi = abi;
            s.width = width;
            let mut g = Generator::default();
            let mut state = vec![Vec::new(); 1];
            let mut previous = 0;
            let mut source = PORTS.to_string();
            for n in [8, 13, 17, 2, 16] {
                let next = PORTS.replace("n = 8;", &format!("n = {n};"));
                if source != next {
                    let begin = source.find("n == 0 { n = ").unwrap();
                    let a = &source[begin..source[begin..].find(';').unwrap() + begin];
                    let b = &next[begin..next[begin..].find(';').unwrap() + begin];
                    amend(&mut w, "lib", &source, a, b);
                    source = next;
                }
                let emission = generate(&mut g, &mut w, s, previous);
                if previous == 0 {
                    assert!(emission.reset);
                    state.resize(emission.total, Vec::new());
                } else {
                    assert!(!emission.reset);
                    assert_eq!(emission.update.changed.len(), 2);
                    assert!(emission.chunks.len() <= 2);
                }
                for (index, input) in emission.chunks {
                    state[index] = input;
                }
                let same = generate(&mut g, &mut w, s, emission.generation);
                assert!(same.chunks.is_empty());
                assert!(!same.reset);
                previous = same.generation;
                assert_eq!(state, expected(&source, s));
                if state.len() == 1 {
                    let snap = w.snapshot("app", "sort_all").unwrap();
                    let full = build(snap.source()).unwrap();
                    let options = arm64::Options {
                        entry: Some("sort_all"),
                        ranges: true,
                        abi,
                        ..Default::default()
                    };
                    assert_eq!(state[0], arm64::emit(&full, &options).unwrap());
                }
            }
        }
    }
}

#[test]
fn losing_a_reply_cannot_hide_bytes_in_a_later_update() {
    let (mut w, s) = program();
    let mut g = Generator::default();
    let first = generate(&mut g, &mut w, s, 0);
    let lib = amend(&mut w, "lib", PORTS, "n = 8;", "n = 4;");
    let second = generate(&mut g, &mut w, s, first.generation);
    assert!(!second.reset);
    let lib = amend(&mut w, "lib", &lib, "allocate[T](0)", "allocate[T](1)");
    let third = generate(&mut g, &mut w, s, first.generation);
    assert!(third.reset);
    assert_eq!(third.total, third.chunks.len());
    assert_eq!(
        expected(&lib, s),
        third.chunks.into_iter().map(|(_, v)| v).collect::<Vec<_>>()
    );
    let lib = amend(&mut w, "lib", &lib, "n = 4;", "n = false;");
    assert!(g
        .generate(&mut w, "app", "sort_all", s, third.generation)
        .is_err());
    let lib = amend(&mut w, "lib", &lib, "n = false;", "n = 3;");
    let fourth = generate(&mut g, &mut w, s, third.generation);
    assert!(!fourth.reset);
    let broken = amend(&mut w, "lib", &lib, "n = 3;", "n = false;");
    assert!(g
        .generate(&mut w, "app", "sort_all", s, fourth.generation)
        .is_err());
    amend(&mut w, "lib", &broken, "n * 2", "n * 4");
    assert!(g
        .generate(&mut w, "app", "sort_all", s, fourth.generation)
        .is_err());
    w.set(w.revision(), "lib", PORTS).unwrap();
    assert!(generate(&mut g, &mut w, s, fourth.generation).reset);
}

#[test]
fn every_physical_environment_binds_a_distinct_plan() {
    let (mut w, s) = program();
    let mut g = Generator::default();
    let mut prior = generate(&mut g, &mut w, s, 0).generation;
    for option in [
        Settings {
            abi: Abi::Mixed,
            ..s
        },
        Settings { hooks: true, ..s },
        Settings { linux: true, ..s },
        Settings {
            assume_inputs: true,
            ..s
        },
        Settings {
            executable: false,
            ..s
        },
        Settings { width: 3, ..s },
        Settings { ranges: false, ..s },
    ] {
        let other = generate(&mut g, &mut w, option, prior);
        assert!(other.reset);
        let back = generate(&mut g, &mut w, s, other.generation);
        assert!(back.reset);
        let again = generate(&mut g, &mut w, s, back.generation);
        assert!(again.chunks.is_empty());
        prior = again.generation;
    }
    let entry = g.generate(&mut w, "app", "sort_unique", s, prior).unwrap();
    assert!(entry.reset);
    let (mut replacement, _) = program();
    let result = g
        .generate(&mut replacement, "app", "sort_unique", s, entry.generation)
        .unwrap();
    assert!(result.reset);
    let changed = amend(
        &mut replacement,
        "lib",
        PORTS,
        "count: usize,",
        "count: u64,",
    );
    let next = generate(&mut g, &mut replacement, s, result.generation);
    assert!(next.reset);
    amend(
        &mut replacement,
        "lib",
        &changed,
        "count: u64,",
        "count: usize,",
    );
    assert!(generate(&mut g, &mut replacement, s, next.generation).reset);
}

#[test]
fn guarded_public_dependencies_do_not_inherit_unchecked_entry_assumptions() {
    let mut w = Workspace::default();
    w.set(0,"app","pub fn pick(x:usize)->usize requires x<64 {return x;} pub fn caller(x:usize)->usize requires x<128 {return pick(x);}").unwrap();
    let s = Settings {
        assume_inputs: true,
        width: 1,
        ..Default::default()
    };
    let mut g = Generator::default();
    let first = g.generate(&mut w, "app", "caller", s, 0).unwrap();
    assert!(first
        .chunks
        .iter()
        .any(|(_, ir)| has(ir, b"pick\0") && has(ir, &TRAP)));
    let dependency = g
        .generate(&mut w, "app", "pick", s, first.generation)
        .unwrap();
    assert!(dependency.reset);
    assert_eq!(dependency.total, 1);
    assert!(!has(&dependency.chunks[0].1, &TRAP));
    assert!(g
        .generate(
            &mut w,
            "app",
            "pick",
            Settings {
                executable: true,
                ..s
            },
            dependency.generation
        )
        .is_err());
    assert!(
        g.generate(&mut w, "app", "pick", s, dependency.generation)
            .unwrap()
            .reset
    );
}

#[test]
fn caller_state_reaches_helpers_and_invalidates_only_dependent_images() {
    let text = "fn expand(data:&mut Buffer[u8])->error with alloc {
    resize(data,17)?;
    return 0;
}
fn through(data:&mut Buffer[u8])->error with alloc {
    expand(data)?;
    return 0;
}
fn other(x:usize)->usize{ return x; }
pub fn client(n:usize)->(usize,error) with alloc {
    let mut a=allocate[u8](0)?;
    through(a)?;
    let mut b=allocate[u8](0)?;
    through(b)?;
    return (other(a.len()+b.len()+n),0);
}";
    let mut w = Workspace::default();
    w.set(0, "app", text).unwrap();
    let settings = Settings {
        ranges: true,
        width: 1,
        ..Default::default()
    };
    let project = |g: &mut Generator, w: &mut Workspace, base| {
        g.generate(w, "app", "client", settings, base).unwrap()
    };
    let mut g = Generator::default();
    let start = project(&mut g, &mut w, 0);
    assert_eq!(start.total, 4);
    let mut state = start
        .chunks
        .into_iter()
        .map(|(_, code)| code)
        .collect::<Vec<_>>();
    let has_fresh = |all: &[Vec<u8>]| {
        let code = all.iter().find(|s| has(s, b"pel_local.expand\0")).unwrap();
        has(code, b"pel.allocate\0")
    };
    assert!(has_fresh(&state));
    let mut generation = start.generation;
    let mut current = text.to_string();
    for (from, to, expected, dirty) in [
        ("0", "4", false, 2),
        ("4", "3", false, 1),
        ("3", "0", true, 2),
    ] {
        current = amend(
            &mut w,
            "app",
            &current,
            &format!("b=allocate[u8]({from})"),
            &format!("b=allocate[u8]({to})"),
        );
        let delta = project(&mut g, &mut w, generation);
        generation = delta.generation;
        assert!(!delta.reset);
        assert_eq!(delta.update.changed.len(), 1);
        assert_eq!(delta.chunks.len(), dirty);
        for (i, ir) in delta.chunks {
            state[i] = ir;
        }
        assert_eq!(has_fresh(&state), expected);
        let mut clean = Workspace::default();
        clean.set(0, "app", &current).unwrap();
        let reference = project(&mut Generator::default(), &mut clean, 0);
        assert!(state.iter().eq(reference.chunks.iter().map(|p| &p.1)));
        let no_change = project(&mut g, &mut w, generation);
        assert!(no_change.chunks.is_empty());
        generation = no_change.generation;
    }
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn link_changed_objects_with_the_previous_generation() {
    use std::{
        fs,
        process::{self, Command},
    };
    let mut w = Workspace::default();
    let mut source = r#"
        fn label()->&[u8] {return "red";}
        fn send(data:&[u8])->error with io {
            let n=write(1,data)?;
            if n!=data.len(){return 1;}
            return 0;
        }
        pub fn start()->error with io {
            send(label())?;
            send("!")?;
            return 0;
        }"#
    .to_owned();
    w.set(0, "client", &source).unwrap();
    let mut generator = Generator::default();
    let settings = Settings {
        width: 1,
        abi: Abi::Mixed,
        linux: cfg!(target_os = "linux"),
        ranges: true,
        executable: true,
        ..Default::default()
    };
    let dir = std::env::temp_dir().join(format!("pel-units-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    let exe = dir.join("client");
    let mut base = 0;
    for word in ["red", "blue"] {
        if base != 0 {
            source = amend(&mut w, "client", &source, "red", word);
        }
        let out = generator
            .generate(&mut w, "client", "start", settings, base)
            .unwrap();
        assert_eq!(out.total, 3);
        assert_eq!(out.chunks.len(), if base == 0 { out.total } else { 1 });
        base = out.generation;
        let path = |i| dir.join(format!("part{i}.o"));
        for (i, bytes) in out.chunks {
            fs::write(path(i), bytes).unwrap();
        }
        let status = Command::new("cc")
            .args((0..out.total).map(path))
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap();
        assert!(status.success());
        let run = Command::new(&exe).output().unwrap();
        assert!(run.status.success());
        assert_eq!(run.stdout, format!("{word}!").as_bytes());
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn reused_functions_match_a_fresh_object_after_inlining_and_relocation() {
    let program = r#"
        fn mix(a:usize) -> usize { return a ^ 7; }
        pub fn first(a:usize) -> usize { return mix(a); }
        pub fn second(a:usize) -> usize { return mix(a) ^ a; }
        pub fn literal(n:usize) -> usize { return "data"[n]; }
        pub fn allocate_rows(n:usize) -> error with alloc {
            let rows = allocate[u16](n)?;
            return 0;
        }
        pub fn write_line() -> error with io {
            let n = write(1, "data")?;
            return 0;
        }
    "#;
    let mut cache = arm64::Cache::default();
    for linux in [false, true] {
        let options = arm64::Options {
            linux,
            ranges: true,
            abi: Abi::Mixed,
            ..Default::default()
        };
        let cold = build(program).unwrap();
        let initial = cache.emit(&cold, &options).unwrap();
        assert_eq!(initial.object, arm64::emit(&cold, &options).unwrap());
        assert!(initial.total >= 5);
        let same = cache.emit(&cold, &options).unwrap();
        assert_eq!(same.object, initial.object);
        assert_eq!(same.reused, same.total);
        let changed = build(&program.replace("a ^ 7", "(a ^ 237) * 13")).unwrap();
        let delta = cache.emit(&changed, &options).unwrap();
        assert_eq!(delta.object, arm64::emit(&changed, &options).unwrap());
        assert!(delta.reused > 0 && delta.reused + 2 <= delta.total);
        assert_ne!(delta.object, same.object);
        for edit in [
            program.replace("data", "code"),
            program.replacen("data", "other", 1),
            program.replace("a ^ 7", "a"),
            program.replace("u16", "u64"),
            program.replace("write_line", "different"),
            program.replace("mix(a);", "literal(a);"),
            program.to_string(),
        ] {
            let m = build(&edit).unwrap();
            let cached = cache.emit(&m, &options).unwrap();
            assert_eq!(cached.object, arm64::emit(&m, &options).unwrap());
            assert_ne!(cached.reused, 0);
        }
        let options = arm64::Options {
            linux,
            hooks: true,
            abi: Abi::Fields,
            ..Default::default()
        };
        assert_eq!(
            cache.emit(&cold, &options).unwrap().object,
            arm64::emit(&cold, &options).unwrap()
        );
    }
}

#[test]
fn invalidating_a_bound_refreshes_its_transitive_users() {
    let original = r#"
fn choose(n:usize,cap:usize) -> usize
    requires cap>0
    ensures result<cap
{
    if n<cap {return n;}
    return 0;
}
fn forward(cap:usize,n:usize) -> usize
    requires cap>0
    ensures result<cap
{ return choose(n,cap); }
pub fn client(n:usize,cap:usize) -> usize
    requires cap>0
{ return forward(cap,n)%cap; }
"#;
    let mut w = Workspace::default();
    w.set(0, "app", original).unwrap();
    let settings = Settings {
        ranges: true,
        width: 1,
        ..Default::default()
    };
    let emit = |g: &mut Generator, w: &mut Workspace, base| {
        g.generate(w, "app", "client", settings, base).unwrap()
    };
    let mut compiler = Generator::default();
    let start = emit(&mut compiler, &mut w, 0);
    let mut pieces = start.chunks.into_iter().map(|p| p.1).collect::<Vec<_>>();
    let divides = |pieces: &[Vec<u8>]| {
        pieces.iter().any(|piece| {
            piece
                .as_chunks::<4>()
                .0
                .iter()
                .any(|word| u32::from_le_bytes(*word) & 0xffe0fc00 == 0x9ac00800)
        })
    };
    assert!(!divides(&pieces));
    let mut generation = start.generation;
    let mut current = original.to_string();
    for (before, after, needed) in [("0", "n", true), ("n", "cap", true), ("cap", "0", false)] {
        current = amend(
            &mut w,
            "app",
            &current,
            &format!("    return {before};"),
            &format!("    return {after};"),
        );
        let delta = emit(&mut compiler, &mut w, generation);
        assert!(!delta.reset);
        assert_eq!(delta.update.changed.len(), 1);
        assert_eq!(delta.chunks.len(), if after == "cap" { 1 } else { 3 });
        generation = delta.generation;
        for (i, data) in delta.chunks {
            pieces[i] = data;
        }
        assert_eq!(divides(&pieces), needed);
        let mut fresh = Workspace::default();
        fresh.set(0, "app", &current).unwrap();
        let expected = emit(&mut Generator::default(), &mut fresh, 0);
        assert!(pieces.iter().eq(expected.chunks.iter().map(|p| &p.1)));
    }
}
