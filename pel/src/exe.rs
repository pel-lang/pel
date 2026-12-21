pub use crate::digest::sha256;

pub const CAPACITY: u64 = 1 << 20;

static WORDS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(131072);

pub fn heap_words() -> u64 {
    WORDS.load(std::sync::atomic::Ordering::Relaxed)
}

pub fn settings(root: &std::path::Path) -> Result<(), String> {
    let Ok(text) = std::fs::read_to_string(root.join("pel.toml")) else { return Ok(()) };
    apply_settings(&text, |k, v| {
        if std::env::var(k).is_err() {
            std::env::set_var(k, v);
        }
    })
}

fn apply_settings(text: &str, mut put: impl FnMut(&str, &str)) -> Result<(), String> {
    fn driver(mut put: impl FnMut(&str, &str)) {
        put("PEL_OLD", "0");
        put("PEL_LEAF", "drive");
        put("PEL_ISEL", "1");
    }
    let (mut chosen, mut default_driver) = (false, false);
    for (i, l) in text.lines().enumerate() {
        let Some((k, v)) = l.split('#').next().unwrap_or("").split_once('=') else { continue };
        let (k, v) = (k.trim(), v.trim());
        chosen |= k == "path";
        match (k, v) {
            ("target", "\"command\"" | "\"stream\"") => default_driver = true,
            ("path", "\"driver\"") => driver(&mut put),
            ("path", "\"new\"") => put("PEL_OLD", "0"),
            ("path", "\"old\"") => {}
            ("path", v) => return Err(format!("pel.toml:{}: path = {v}: write path = \"driver\", path = \"new\" or path = \"old\"", i + 1)),
            ("body_seconds", v) => match v.parse::<u64>() {
                Ok(n) if n > 0 => put("PEL_SEP_SECS", &n.to_string()),
                _ => return Err(format!("pel.toml:{}: body_seconds = {v}: write a number of seconds", i + 1)),
            },
            _ => {}
        }
    }
    if default_driver && !chosen {
        driver(put);
    }
    Ok(())
}

#[cfg(test)]
mod settings_tests {
    fn options(text: &str) -> Result<Vec<String>, String> {
        let mut options = vec![];
        super::apply_settings(text, |k, v| options.push(format!("{k}={v}")))?;
        Ok(options)
    }

    #[test]
    fn stream_and_command_default_to_the_driver_only_without_a_path() {
        let driver = ["PEL_OLD=0", "PEL_LEAF=drive", "PEL_ISEL=1"];
        for target in ["stream", "command"] {
            let manifest = format!(" target = \"{target}\" \n");
            assert_eq!(options(&manifest).unwrap(), driver);
            assert_eq!(options(&format!("path = \"driver\"\n{manifest}")).unwrap(), driver);
            assert_eq!(options(&format!("{manifest}path = \"new\"")).unwrap(), ["PEL_OLD=0"]);
            assert!(options(&format!("path = \"old\"\n{manifest}")).unwrap().is_empty());
            assert!(options(&format!("{manifest}path = \"bad\"")).unwrap_err().contains("pel.toml:2"));
        }
        assert!(options("target = \"function\"").unwrap().is_empty());
        assert_eq!(options("body_seconds = 7").unwrap(), ["PEL_SEP_SECS=7"]);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Executable,
    Stream,
    Command,
    Region,
    WordRegion,
    Scope,
    WordScope,
    Atomic,
    Function,
    File,
}

impl Target {
    pub fn scoped(self) -> bool {
        matches!(self, Self::Scope | Self::WordScope)
    }

    pub fn region_words(self) -> bool {
        matches!(self, Self::WordRegion | Self::WordScope)
    }

    pub fn region(self) -> bool {
        self == Self::Region || self.region_words() || self.scoped()
    }
}

pub fn target(root: &std::path::Path) -> Result<Target, String> {
    let text = match std::fs::read_to_string(root.join("pel.toml")) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Target::Executable),
        Err(e) => return Err(format!("pel.toml: {e}")),
    };
    let mut target = None;
    for (i, line) in text.lines().enumerate() {
        let Some((key, value)) = line.split('#').next().unwrap_or("").split_once('=') else { continue };
        if key.trim() != "target" {
            continue;
        }
        if target.is_some() {
            return Err(format!("pel.toml:{}: duplicate target", i + 1));
        }
        target = Some(match value.trim() {
            "\"function\"" => Target::Function,
            "\"executable\"" => Target::Executable,
            "\"file\"" => Target::File,
            "\"stream\"" => Target::Stream,
            "\"command\"" => Target::Command,
            "\"region\"" => Target::Region,
            "\"region64\"" => Target::WordRegion,
            "\"scope\"" => Target::Scope,
            "\"scope64\"" => Target::WordScope,
            "\"atomic\"" => Target::Atomic,
            _ => return Err(format!("pel.toml:{}: expected target = \"function\", \"executable\", \"file\", \"stream\", \"region\", \"region64\", \"scope\", \"scope64\" or \"atomic\"", i + 1)),
        });
    }
    Ok(target.unwrap_or(Target::Executable))
}

pub fn timing_requested(root: &std::path::Path) -> Result<bool, String> {
    let text = match std::fs::read_to_string(root.join("pel.toml")) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("pel.toml: {e}")),
    };
    let mut wanted = None;
    for (i, l) in text.lines().enumerate() {
        let Some((k, v)) = l.split('#').next().unwrap_or("").split_once('=') else { continue };
        if k.trim() != "constant_time" {
            continue;
        }
        if wanted.is_some() {
            return Err(format!("pel.toml:{}: duplicate constant_time", i + 1));
        }
        wanted = Some(match v.trim() {
            "true" => true,
            "false" => false,
            v => return Err(format!("pel.toml:{}: constant_time = {v}: write constant_time = true or false", i + 1)),
        });
    }
    Ok(wanted.unwrap_or(false))
}

pub(crate) fn resource(name: &str) -> Result<std::path::PathBuf, String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let installed = me.ancestors().nth(2).ok_or("cannot locate Pel resources")?.join("share/pel").join(name);
    if me.parent().and_then(|p| p.file_name()).is_some_and(|n| n == "bin") {
        return Ok(installed);
    }
    Ok(me.ancestors().nth(3).map(|d| d.join(name)).unwrap_or(installed))
}

pub(crate) fn timing_tools() -> Result<std::path::PathBuf, String> {
    let script = match std::env::var_os("PEL_CT") {
        Some(path) => std::path::PathBuf::from(path),
        None => {
            for file in ["hol/guard.py", "hol/ctgiven.py", "prover/theories/obs.thy", "prover/theories/obsgiven.thy"] {
                let path = resource(file)?;
                if !path.is_file() {
                    return Err(format!("pel.toml: constant_time = true: {} is not found; install the timing tools or set PEL_CT", path.display()));
                }
            }
            resource("hol/ct.py")?
        }
    };
    if !script.is_file() {
        return Err(format!("pel.toml: constant_time = true: {} is not found; set PEL_CT", script.display()));
    }
    let status = std::process::Command::new("python3").args(["-I", "-c", "import sys; sys.exit(sys.version_info < (3, 10))"])
        .status().map_err(|e| format!("pel.toml: constant_time = true needs python3: {e}"))?;
    if !status.success() {
        return Err("pel.toml: constant_time = true needs Python 3.10 or newer".into());
    }
    Ok(script)
}

pub(crate) fn constant_time(out: &std::path::Path, script: &std::path::Path, functions: &[String]) -> Result<(), String> {
    let proof = out.join("ct/program_ct.holproof");
    match std::fs::remove_file(&proof) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(format!("{}: {e}", proof.display())),
        _ => {}
    }
    let prover = std::env::current_exe().map_err(|e| e.to_string())?.with_file_name("pel-prover");
    let status = std::process::Command::new("python3")
        .args(["-I", "-B"]).arg(script).arg(out)
        .env("PEL_PROVER", prover)
        .env("PEL_CT_FUNCTIONS", functions.join(","))
        .env_remove("CT_KEEP")
        .status().map_err(|e| format!("python3 {}: {e}", script.display()))?;
    let complete = std::fs::read_to_string(&proof).is_ok_and(|t| {
        t.starts_with("pel-hol-3\n") && ["program_ct", "program_leak_reads"].iter()
            .all(|n| t.lines().any(|l| l.starts_with(&format!("lemma {n} "))))
    });
    if !status.success() || !complete {
        return Err("pel.toml says constant_time = true and program_ct is not proved".into());
    }
    Ok(())
}

pub fn set_heap(root: &std::path::Path) -> Result<(), String> {
    let Ok(text) = std::fs::read_to_string(root.join("pel.toml")) else { return Ok(()) };
    for l in text.lines() {
        let Some((k, v)) = l.split('#').next().unwrap_or("").split_once('=') else { continue };
        if k.trim() != "heap_words" {
            continue;
        }
        let n: u64 = v.trim().parse().map_err(|_| format!("pel.toml: heap_words = {}: write a number", v.trim()))?;
        if n == 0 || n % 65536 != 0 || n / 65536 >= 65536 {
            return Err("pel.toml: heap_words must be a multiple of 65536 below 4294967296".into());
        }
        WORDS.store(n, std::sync::atomic::Ordering::Relaxed);
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Op {
    Word(u32),
    Adr(u32, &'static str),
    Cond(u32, &'static str),
    Cbz(u32, &'static str),
    Jump(&'static str),
}

fn movz(d: u32, imm: u32, hw: u32) -> Op {
    Op::Word(0xd2800000 | hw << 21 | imm << 5 | d)
}

fn add(d: u32, n: u32, m: u32) -> Op {
    Op::Word(0x8b000000 | m << 16 | n << 5 | d)
}

fn sub(d: u32, n: u32, m: u32) -> Op {
    Op::Word(0xcb000000 | m << 16 | n << 5 | d)
}

fn cmp(n: u32, m: u32) -> Op {
    Op::Word(0xeb00001f | m << 16 | n << 5)
}

fn mul(d: u32, n: u32, m: u32) -> Op {
    Op::Word(0x9b007c00 | m << 16 | n << 5 | d)
}

fn subi(d: u32, n: u32, imm: u32) -> Op {
    Op::Word(0xd1000000 | imm << 10 | n << 5 | d)
}

fn mov(d: u32, m: u32) -> Op {
    Op::Word(0xaa0003e0 | m << 16 | d)
}

const SVC: Op = Op::Word(0xd4001001);
const SVC0: Op = Op::Word(0xd4000001);

#[derive(Clone, Copy, PartialEq)]
pub enum Os {
    Mac,
    Linux,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Shape {
    Stream,
    Command,
    Whole,
    Split,
    Arena,
    Words,
}

fn start_ops(shape: Shape, os: Os) -> Vec<(Option<&'static str>, Op)> {
    let (reg, read, write, exit, svc, bad) = match os {
        Os::Mac => (16, 3, 4, 1, SVC, vec![(None, Op::Cond(2, "fail"))]),
        Os::Linux => (8, 63, 64, 93, SVC0, vec![(None, cmp(2, 0)), (None, Op::Cond(3, "fail"))]),
    };
    let call = match shape {
        Shape::Stream => return stream_ops(),
        Shape::Command => return command_ops(),
        Shape::Split => vec![
            (Some("done"), mov(0, 19)),
            (None, mov(1, 20)),
            (None, add(24, 19, 21)),
            (None, mov(2, 24)),
            (None, mov(3, 21)),
        ],
        Shape::Arena => vec![
            (Some("done"), mov(0, 19)),
            (None, mov(1, 20)),
            (None, add(24, 19, 21)),
            (None, mov(2, 24)),
            (None, mov(3, 21)),
            (None, add(4, 24, 21)),
            (None, mov(5, 21)),
        ],
        Shape::Words => vec![
            (Some("done"), mov(0, 19)),
            (None, mov(1, 20)),
            (None, add(24, 19, 21)),
            (None, mov(2, 24)),
            (None, mov(3, 21)),
            (None, add(4, 24, 21)),
            (None, movz(5, (heap_words() / 65536) as u32, 1)),
        ],
        Shape::Whole => vec![
            (Some("done"), mov(0, 19)),
            (None, mov(1, 21)),
            (None, mov(2, 20)),
            (None, mov(24, 19)),
        ],
    };
    let head = vec![
        (None, Op::Adr(19, "buffer")),
        (None, movz(21, 1024, 0)),
        (None, mul(21, 21, 21)),
        (None, movz(20, 0, 0)),
        (Some("read"), movz(0, 0, 0)),
        (None, add(1, 19, 20)),
        (None, sub(2, 21, 20)),
        (None, movz(reg, read, 0)),
        (None, svc),
    ];
    let more = vec![
        (None, Op::Cbz(0, "done")),
        (None, add(20, 20, 0)),
        (None, cmp(20, 21)),
        (None, Op::Cond(3, "read")),
        (Some("fail"), movz(0, 2, 0)),
        (None, movz(reg, exit, 0)),
        (None, svc),
    ];
    let tail = vec![
        (None, Op::Adr(9, "main")),
        (None, Op::Word(0xd63f0120)),
        (None, mov(22, 0)),
        (None, cmp(21, 22)),
        (None, Op::Cond(3, "fail")),
        (None, movz(23, 0, 0)),
        (Some("write"), cmp(23, 22)),
        (None, Op::Cond(2, "exit")),
        (None, movz(0, 1, 0)),
        (None, add(1, 24, 23)),
        (None, sub(2, 22, 23)),
        (None, movz(reg, write, 0)),
        (None, svc),
    ];
    let last = vec![
        (None, add(23, 23, 0)),
        (None, Op::Jump("write")),
        (Some("exit"), movz(0, 0, 0)),
        (None, movz(reg, exit, 0)),
        (None, svc),
    ];
    [head, bad.clone(), more, call, tail, bad, last].concat()
}

fn command_ops() -> Vec<(Option<&'static str>, Op)> {
    let mut ops = vec![
        (None, movz(21, 1024, 0)),
        (None, mul(21, 21, 21)),
        (None, Op::Adr(2, "buffer")),
        (None, add(2, 2, 21)),
        (None, Op::Word(0xf94003f9)),
        (None, Op::Word(0x910023fa)),
        (None, movz(3, 0, 0)),
        (None, movz(27, 0, 0)),
        (Some("outer"), cmp(27, 25)),
        (None, Op::Cond(2, "tail")),
        (None, Op::Word(0xf87b7b49)),
        (None, movz(10, 0, 0)),
        (Some("inner"), cmp(3, 21)),
        (None, Op::Cond(2, "argfail")),
        (None, Op::Word(0x386a692b)),
        (None, Op::Word(0x3823684b)),
        (None, Op::Word(0x91000463)),
        (None, Op::Word(0x9100054a)),
        (None, Op::Cbz(11, "next")),
        (None, Op::Jump("inner")),
        (Some("next"), Op::Word(0x9100077b)),
        (None, Op::Jump("outer")),
        (Some("argfail"), movz(0, 2, 0)),
        (None, movz(8, 93, 0)),
        (None, SVC0),
    ];
    let mut tail = stream_ops();
    tail[0].0 = Some("tail");
    ops.extend(tail);
    ops
}

fn stream_ops() -> Vec<(Option<&'static str>, Op)> {
    vec![
        (None, Op::Adr(24, "buffer")),
        (None, movz(21, 1024, 0)),
        (None, mul(21, 21, 21)),
        (None, mov(0, 24)),
        (None, mov(1, 21)),
        (None, Op::Adr(9, "main")),
        (None, Op::Word(0xd63f0120)),
        (None, mov(22, 0)),
        (None, cmp(21, 22)),
        (None, Op::Cond(3, "status")),
        (None, movz(23, 0, 0)),
        (Some("write"), sub(2, 22, 23)),
        (None, Op::Cbz(2, "exit")),
        (None, Op::Cbz(0, "fail")),
        (None, movz(0, 1, 0)),
        (None, add(1, 24, 23)),
        (None, movz(8, 64, 0)),
        (None, SVC0),
        (None, cmp(2, 0)),
        (None, Op::Cond(3, "fail")),
        (None, add(23, 23, 0)),
        (None, Op::Jump("write")),
        (Some("exit"), movz(0, 0, 0)),
        (None, movz(8, 93, 0)),
        (None, SVC0),
        (Some("fail"), movz(0, 2, 0)),
        (None, movz(8, 93, 0)),
        (None, SVC0),
        (Some("status"), sub(0, 22, 21)),
        (None, movz(9, 125, 0)),
        (None, cmp(0, 9)),
        (None, Op::Cond(3, "leave")),
        (None, mov(0, 9)),
        (Some("leave"), movz(8, 93, 0)),
        (None, SVC0),
    ]
}

fn serve_ops(shape: Shape) -> Vec<(Option<&'static str>, Op)> {
    let kept = shape == Shape::Arena;
    let mut ops = vec![
        (None, Op::Adr(19, "buffer")),
        (None, movz(21, 1024, 0)),
        (None, mul(21, 21, 21)),
        (None, add(24, 19, 21)),
        (None, add(25, 24, 21)),
        (Some("read"), movz(0, 0, 0)),
        (None, mov(1, 19)),
        (None, subi(2, 21, 1)),
        (None, movz(8, 63, 0)),
        (None, SVC0),
        (None, cmp(2, 0)),
        (None, Op::Cond(3, "fail")),
        (None, Op::Cbz(0, "exit")),
        (None, mov(20, 0)),
        (None, mov(0, 19)),
        (None, mov(1, 20)),
        (None, mov(2, 24)),
        (None, mov(3, 21)),
        (None, mov(4, 25)),
        (None, mov(5, 21)),
        (None, Op::Adr(9, "main")),
        (None, Op::Word(0xd63f0120)),
        (None, mov(22, 0)),
        (None, cmp(21, 22)),
        (None, Op::Cond(3, "fail")),
        (None, movz(23, 0, 0)),
        (Some("write"), cmp(23, 22)),
        (None, Op::Cond(2, "read")),
        (None, movz(0, 1, 0)),
        (None, add(1, 24, 23)),
        (None, sub(2, 22, 23)),
        (None, movz(8, 64, 0)),
        (None, SVC0),
        (None, cmp(2, 0)),
        (None, Op::Cond(3, "fail")),
        (None, add(23, 23, 0)),
        (None, Op::Jump("write")),
        (Some("fail"), movz(0, 2, 0)),
        (None, movz(8, 93, 0)),
        (None, SVC0),
        (Some("exit"), movz(8, 93, 0)),
        (None, SVC0),
    ];
    if !kept {
        ops.retain(|(_, op)| !matches!(op, Op::Word(w) if [add(25, 24, 21), mov(4, 25), mov(5, 21)].iter().any(|o| matches!(o, Op::Word(v) if v == w))));
    }
    ops
}

fn file_ops() -> Vec<(Option<&'static str>, Op)> {
    let mut ops = vec![
        (None, Op::Adr(19, "buffer")),
        (None, movz(21, 1024, 0)),
        (None, mul(21, 21, 21)),
        (None, add(24, 19, 21)),
        (None, add(25, 24, 21)),
        (None, movz(1, 0, 0)),
        (Some("call"), mov(0, 19)),
        (None, mov(2, 24)),
        (None, movz(3, 1, 0)),
        (None, mov(4, 25)),
        (None, mov(5, 21)),
        (None, Op::Adr(9, "main")),
        (None, Op::Word(0xd63f0120)),
        (None, Op::Cbz(0, "exit")),
    ];
    for (n, label) in ["fail", "stdin", "load", "stdout", "append", "sync", "close"].into_iter().enumerate() {
        ops.extend([(None, movz(10, n as u32 + 2, 0)), (None, cmp(0, 10)), (None, Op::Cond(3, label))]);
    }
    ops.extend([
        (None, subi(1, 0, 8)),
        (None, movz(8, 46, 0)),
        (None, Op::Jump("file")),
        (Some("sync"), movz(8, 82, 0)),
        (None, Op::Jump("file")),
        (Some("close"), movz(8, 57, 0)),
        (Some("file"), movz(0, 3, 0)),
        (None, Op::Jump("svc")),
        (Some("stdin"), movz(0, 0, 0)),
        (None, Op::Jump("read")),
        (Some("load"), movz(0, 3, 0)),
        (Some("read"), mov(1, 19)),
        (None, movz(2, 1, 0)),
        (None, movz(8, 63, 0)),
        (None, Op::Jump("svc")),
        (Some("stdout"), movz(0, 1, 0)),
        (None, Op::Jump("write")),
        (Some("append"), movz(0, 3, 0)),
        (Some("write"), mov(1, 24)),
        (None, movz(2, 1, 0)),
        (None, movz(8, 64, 0)),
        (None, Op::Jump("svc")),
        (Some("fail"), movz(0, 2, 0)),
        (Some("exit"), movz(8, 93, 0)),
        (Some("svc"), SVC0),
        (None, movz(9, 1, 0)),
        (None, cmp(9, 0)),
        (None, Op::Cond(3, "fail")),
        (None, mov(1, 0)),
        (None, Op::Jump("call")),
    ]);
    ops
}

pub fn start_code(buffer: i64, shape: Shape, os: Os) -> Result<Vec<u8>, String> {
    if matches!(shape, Shape::Stream | Shape::Command) && os != Os::Linux {
        return Err("stream entry requires Linux ARM64".into());
    }
    assemble(start_ops(shape, os), buffer)
}

fn assemble(ops: Vec<(Option<&'static str>, Op)>, buffer: i64) -> Result<Vec<u8>, String> {
    let mut labels = std::collections::HashMap::new();
    for (i, (name, _)) in ops.iter().enumerate() {
        if let Some(n) = name {
            labels.insert(*n, 4 * i as i64);
        }
    }
    labels.insert("main", 4 * ops.len() as i64);
    labels.insert("buffer", buffer);
    let mut out = vec![];
    for (i, (_, op)) in ops.iter().enumerate() {
        let at = 4 * i as i64;
        let to = |l: &str| -> Result<i64, String> { Ok(labels.get(l).ok_or("unknown label")? - at) };
        let word = match *op {
            Op::Word(w) => w,
            Op::Adr(d, l) => {
                let off = to(l)?;
                if off.abs() >= 1 << 20 {
                    return Err("the buffer is too far from the code".into());
                }
                0x10000000 | ((off & 3) as u32) << 29 | (((off >> 2) & 0x7ffff) as u32) << 5 | d
            }
            Op::Cond(c, l) => 0x54000000 | (((to(l)? >> 2) & 0x7ffff) as u32) << 5 | c,
            Op::Cbz(t, l) => 0xb4000000 | (((to(l)? >> 2) & 0x7ffff) as u32) << 5 | t,
            Op::Jump(l) => 0x14000000 | ((to(l)? >> 2) & 0x3ffffff) as u32,
        };
        out.extend_from_slice(&word.to_le_bytes());
    }
    Ok(out)
}

pub fn start_len(shape: Shape, os: Os) -> usize {
    4 * start_ops(shape, os).len()
}

fn up(n: u64, to: u64) -> u64 {
    n.div_ceil(to) * to
}

fn pad(v: &mut Vec<u8>, to: usize) {
    v.resize(v.len().div_ceil(to) * to, 0);
}

fn segment(name: &str, vmaddr: u64, vmsize: u64, fileoff: u64, filesize: u64, prot: u32, sects: &[u8], nsects: u32) -> Vec<u8> {
    let mut b = vec![];
    let mut n = [0u8; 16];
    n[..name.len()].copy_from_slice(name.as_bytes());
    b.extend_from_slice(&0x19u32.to_le_bytes());
    b.extend_from_slice(&((72 + sects.len()) as u32).to_le_bytes());
    b.extend_from_slice(&n);
    for v in [vmaddr, vmsize, fileoff, filesize] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    for v in [prot, prot, nsects, 0] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b.extend_from_slice(sects);
    b
}

fn section(name: &str, seg: &str, addr: u64, size: u64, off: u32) -> Vec<u8> {
    let mut b = vec![];
    for s in [name, seg] {
        let mut n = [0u8; 16];
        n[..s.len()].copy_from_slice(s.as_bytes());
        b.extend_from_slice(&n);
    }
    b.extend_from_slice(&addr.to_le_bytes());
    b.extend_from_slice(&size.to_le_bytes());
    for v in [off, 2, 0, 0, 0x80000400, 0, 0, 0] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b
}

fn words(v: &[u32]) -> Vec<u8> {
    v.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn padded(cmd: u32, head: &[u32], text: &str) -> Vec<u8> {
    let mut b = words(&[cmd, 0]);
    b.extend(words(head));
    b.extend_from_slice(text.as_bytes());
    b.push(0);
    pad(&mut b, 8);
    let n = b.len() as u32;
    b[4..8].copy_from_slice(&n.to_le_bytes());
    b
}

const BASE: u64 = 0x100000000;
const PAGE: u64 = 0x4000;
const TEXT: u64 = 0x1000;

fn signature(file: &[u8], exec_limit: u64) -> Vec<u8> {
    let ident = b"pel\0";
    let pages: Vec<[u8; 32]> = file.chunks(4096).map(sha256).collect();
    let hash_offset = 88 + ident.len() as u32;
    let cd_len = hash_offset + 32 * pages.len() as u32;
    let mut cd = vec![];
    for v in [0xfade0c02u32, cd_len, 0x20400, 0x2, hash_offset, 88, 0, pages.len() as u32, file.len() as u32] {
        cd.extend_from_slice(&v.to_be_bytes());
    }
    cd.extend_from_slice(&[32, 2, 0, 12]);
    for v in [0u32, 0, 0, 0] {
        cd.extend_from_slice(&v.to_be_bytes());
    }
    for v in [0u64, 0, exec_limit, 1] {
        cd.extend_from_slice(&v.to_be_bytes());
    }
    cd.extend_from_slice(ident);
    for p in &pages {
        cd.extend_from_slice(p);
    }
    let mut blob = vec![];
    for v in [0xfade0cc0u32, 20 + cd.len() as u32, 1, 0, 20] {
        blob.extend_from_slice(&v.to_be_bytes());
    }
    blob.extend(cd);
    blob
}

pub fn executable(main: &[u8], shape: Shape) -> Result<Vec<u8>, String> {
    let code_len = (start_len(shape, Os::Mac) + main.len()) as u64;
    let text_size = up(TEXT + code_len, PAGE);
    let data_addr = BASE + text_size;
    let data_size = up(
        match shape {
            Shape::Whole | Shape::Stream => CAPACITY,
            Shape::Split | Shape::Command => 2 * CAPACITY,
            Shape::Arena => 3 * CAPACITY,
            Shape::Words => 2 * CAPACITY + 8 * heap_words(),
        },
        PAGE,
    );
    let link_addr = data_addr + data_size;
    let link_off = text_size;
    let mut code = start_code((data_addr - (BASE + TEXT)) as i64, shape, Os::Mac)?;
    code.extend_from_slice(main);
    let pages = (link_off as usize).div_ceil(4096);
    let sig_len = 20 + 88 + 4 + 32 * pages;
    let link_size = up(sig_len as u64, 16);
    let mut cmds: Vec<Vec<u8>> = vec![
        segment("__PAGEZERO", 0, BASE, 0, 0, 0, &[], 0),
        segment("__TEXT", BASE, text_size, 0, text_size, 5, &section("__text", "__TEXT", BASE + TEXT, code_len, TEXT as u32), 1),
        segment("__DATA", data_addr, data_size, 0, 0, 3, &[], 0),
        segment("__LINKEDIT", link_addr, up(link_size, PAGE), link_off, link_size, 1, &[], 0),
        padded(0xe, &[12], "/usr/lib/dyld"),
        {
            let mut b = words(&[0x80000028, 24]);
            b.extend_from_slice(&TEXT.to_le_bytes());
            b.extend_from_slice(&0u64.to_le_bytes());
            b
        },
        padded(0xc, &[24, 2, 0x050c0000, 0x10000], "/usr/lib/libSystem.B.dylib"),
        words(&[0x2, 24, 0, 0, 0, 0]),
        {
            let mut b = words(&[0xb, 80]);
            b.resize(80, 0);
            b
        },
        words(&[0x32, 24, 1, 0x000e0000, 0x000e0000, 0]),
        words(&[0x1d, 16, link_off as u32, sig_len as u32]),
    ];
    let body: Vec<u8> = cmds.drain(..).flatten().collect();
    let mut file = words(&[0xfeedfacf, 0x0100000c, 0, 2, 11, body.len() as u32, 0x1 | 0x4 | 0x80 | 0x200000, 0]);
    file.extend(body);
    if file.len() as u64 > TEXT {
        return Err("the load commands do not fit".into());
    }
    file.resize(TEXT as usize, 0);
    file.extend(code);
    file.resize(link_off as usize, 0);
    let sig = signature(&file, text_size);
    if sig.len() != sig_len {
        return Err("signature size changed".into());
    }
    file.extend(sig);
    file.resize((link_off + link_size) as usize, 0);
    Ok(file)
}

const AT: u64 = 0x400000;
const HEAD: u64 = 0x100;
const ALIGN: u64 = 0x10000;

fn buffer_after(code_len: u64) -> u64 {
    AT + up(HEAD + code_len, ALIGN) - (AT + HEAD)
}

pub fn linux_buffer(main: &[u8], shape: Shape) -> u64 {
    buffer_after((start_len(shape, Os::Linux) + main.len()) as u64)
}

pub fn linux_code(main: &[u8], shape: Shape) -> Result<Vec<u8>, String> {
    let mut code = start_code(linux_buffer(main, shape) as i64, shape, Os::Linux)?;
    code.extend_from_slice(main);
    Ok(code)
}

pub fn serve_buffer(main: &[u8], shape: Shape) -> u64 {
    buffer_after((4 * serve_ops(shape).len() + main.len()) as u64)
}

pub fn serve_code(main: &[u8], shape: Shape) -> Result<Vec<u8>, String> {
    let mut code = assemble(serve_ops(shape), serve_buffer(main, shape) as i64)?;
    code.extend_from_slice(main);
    Ok(code)
}

pub fn serve_elf(main: &[u8], shape: Shape) -> Result<Vec<u8>, String> {
    let size = if shape == Shape::Arena { 3 } else { 2 } * CAPACITY;
    image(serve_code(main, shape)?, size)
}

pub fn file_buffer(main: &[u8]) -> u64 {
    buffer_after((4 * file_ops().len() + main.len()) as u64)
}

pub fn file_code(main: &[u8]) -> Result<Vec<u8>, String> {
    let mut code = assemble(file_ops(), file_buffer(main) as i64)?;
    code.extend_from_slice(main);
    Ok(code)
}

pub fn file_elf(main: &[u8]) -> Result<Vec<u8>, String> {
    image(file_code(main)?, 3 * CAPACITY)
}

pub fn elf(main: &[u8], shape: Shape) -> Result<Vec<u8>, String> {
    let data_size = match shape {
        Shape::Whole | Shape::Stream => CAPACITY,
        Shape::Split | Shape::Command => 2 * CAPACITY,
        Shape::Arena => 3 * CAPACITY,
            Shape::Words => 2 * CAPACITY + 8 * heap_words(),
    };
    image(linux_code(main, shape)?, data_size)
}

fn image(code: Vec<u8>, data_size: u64) -> Result<Vec<u8>, String> {
    let text_size = HEAD + code.len() as u64;
    let data_addr = AT + up(text_size, ALIGN);
    let mut file = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    file.extend(2u16.to_le_bytes());
    file.extend(183u16.to_le_bytes());
    file.extend(1u32.to_le_bytes());
    for v in [AT + HEAD, 64, 0] {
        file.extend(v.to_le_bytes());
    }
    file.extend(0u32.to_le_bytes());
    for v in [64u16, 56, 3, 64, 0, 0] {
        file.extend(v.to_le_bytes());
    }
    let rows: [(u32, u32, [u64; 6]); 3] = [
        (1, 5, [0, AT, AT, text_size, text_size, ALIGN]),
        (1, 6, [0, data_addr, data_addr, 0, data_size, ALIGN]),
        (0x6474e551, 6, [0, 0, 0, 0, 0, 16]),
    ];
    for (kind, flags, rest) in rows {
        file.extend(kind.to_le_bytes());
        file.extend(flags.to_le_bytes());
        for v in rest {
            file.extend(v.to_le_bytes());
        }
    }
    if file.len() as u64 > HEAD {
        return Err("the headers do not fit".into());
    }
    file.resize(HEAD as usize, 0);
    file.extend(code);
    Ok(file)
}
