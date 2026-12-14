use crate::digest::{hex, sha256, Hash};
use crate::{pool, Res};
use std::collections::HashMap;
use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

pub(crate) fn digest(path: &Path) -> Res<[u8; 32]> {
    pool::digest(path).map_err(|e| format!("{}: {e}", path.display()))
}

pub(crate) fn rebind(name: &str, lib: &Path, uses: &[PathBuf]) -> bool {
    use crate::digest::reads;
    let start = std::time::Instant::now();
    let check = || -> Option<bool> {
        let paths: Vec<_> = uses.iter().map(|p| p.to_string_lossy().into_owned()).collect();
        let inputs = paths.iter().zip(uses)
            .map(|(label, path)| Some((label, fs::read_to_string(path).ok()?)))
            .collect::<Option<Vec<_>>>()?;
        let keys = reads::matching(&inputs).ok()?;
        let old = fs::read_to_string(lib).ok()?;
        let current = reads::still(&old, &inputs, &keys).ok()?;
        Some(old == current || fs::write(lib, current).is_ok())
    };
    let kept = check().unwrap_or(false);
    crate::profile::rebind(name, start, kept);
    kept
}

const DIAGNOSTICS: &[&str] = &[
    "PEL_ADMIT",
    "PEL_SKIP_FAILED",
    "PEL_GIVEN",
    "PEL_GIVEN_CHECK",
    "PEL_GOALS",
    "PEL_LABEL_GIVEN",
];

const PROOF_OPTIONS: &[&str] = &["PEL_COMPUTE", "PEL_COUNT", "PEL_ARITH_MEMO", "PEL_MEMO_MB"];

pub(crate) fn isolated() -> bool {
    DIAGNOSTICS.iter().any(|k| std::env::var_os(k).is_some())
}

pub(crate) fn prover(exe: &Path, body: bool) -> std::process::Command {
    let mut cmd = std::process::Command::new(exe);
    if !body {
        for variable in DIAGNOSTICS {
            cmd.env_remove(variable);
        }
    }
    cmd
}

pub(crate) struct Key {
    pub own: String,
    pub full: String,
}

impl Key {
    pub fn generated(parts: &[&[u8]]) -> Self {
        let mut hash = Hash::new();
        hash.field(b"pel-generated-1");
        for part in parts {
            hash.field(part);
        }
        let full = hex(&hash.finish());
        Self {
            own: full.clone(),
            full,
        }
    }

    pub fn new(exe: &Path, name: &str, parts: &[&[u8]], uses: &[PathBuf]) -> Res<Self> {
        let mut hash = Hash::new();
        hash.field(b"pel-proof-5");
        hash.field(&digest(exe)?);
        hash.field(name.as_bytes());
        let body = name.ends_with("_body");
        let diagnostics = if body { DIAGNOSTICS } else { &[] };
        for &variable in PROOF_OPTIONS.iter().chain(diagnostics) {
            hash.field(variable.as_bytes());
            if let Some(v) = std::env::var_os(variable) {
                hash.field(b"set");
                hash.field(v.as_encoded_bytes());
            } else {
                hash.field(b"unset");
            }
        }
        if body || name.ends_with("_facts") || name.ends_with("_steps") {
            for variable in ["PEL_GIVEN_REUSE", "PEL_GIVEN_STEPS", "PEL_GIVEN_SECS"] {
                if let Some(v) = std::env::var_os(variable) {
                    hash.field(variable.as_bytes());
                    hash.field(v.as_encoded_bytes());
                }
            }
        }
        for part in parts {
            hash.field(part);
        }
        let own = hex(&hash.finish());
        let mut hash = Hash::new();
        hash.field(own.as_bytes());
        if !uses.is_empty() {
            hash.field(b"pel-library-imports-1");
        }
        for path in uses {
            let public = pool::interface(path).map_err(|e| format!("{}: {e}", path.display()))?;
            hash.field(&public);
        }
        Ok(Self {
            own,
            full: hex(&hash.finish()),
        })
    }
}

pub(crate) struct Products {
    name: String,
    files: Vec<String>,
    body: Option<String>,
    draft: bool,
}

impl Products {
    pub fn group(name: String, files: Vec<String>) -> Self {
        Self {
            name,
            files,
            body: None,
            draft: false,
        }
    }

    pub fn new(name: &str, outputs: Vec<String>, export: bool) -> Self {
        let mut files = vec![format!("{name}.lib"), format!("{name}.holproof")];
        files.extend(outputs);
        Self {
            name: name.into(),
            files,
            body: name.strip_suffix("_body").map(str::to_owned),
            draft: !export && name.ends_with("_draft"),
        }
    }

    pub fn theory(
        name: &str,
        extras: &[String],
        export: bool,
        reflect: bool,
    ) -> Res<(Self, String)> {
        let mut flags = String::new();
        let mut files = Vec::new();
        if reflect {
            flags.push_str(&format!(
                "reflect\t{:?}\n",
                std::env::var_os("PEL_REFLECT_FUEL")
            ));
        }
        if reflect || name.ends_with("_code") || name.ends_with("_draft") {
            files.push(format!("{name}.out"));
        }
        let mut options = extras.iter();
        while let Some(flag) = options.next() {
            let symbol = options.next().ok_or("incomplete prover option")?;
            if flag == "--require" {
                if symbol.is_empty() || symbol.chars().any(char::is_whitespace) {
                    return Err("invalid required theorem name".into());
                }
                flags.push_str(&format!("{flag}\t{symbol}\n"));
                continue;
            }
            if flag != "--bytes" {
                return Err(format!("unsupported prover option {flag}"));
            }
            let path = options.next().ok_or("incomplete byte output")?;
            let file = Path::new(path)
                .file_name()
                .and_then(|s| s.to_str())
                .ok_or("invalid byte output")?;
            files.push(file.to_string());
            flags.push_str(&format!("{flag}\t{symbol}\t{file}\n"));
        }
        Ok((Self::new(name, files, export), flags))
    }

    fn paths(&self, root: &Path, shared: bool) -> io::Result<Vec<String>> {
        let mut names = self.files.clone();
        if let Some(unit) = &self.body {
            let labels = format!("{}.labels.tsv", self.name);
            if root.join(&labels).try_exists()? {
                names.push(labels);
            }
            if shared {
                let cert = format!("{unit}.cert.run");
                if root.join(&cert).try_exists()? {
                    names.push(cert);
                }
            }
            let goals = format!("{}.goals", self.name);
            if root.join(&goals).try_exists()? {
                if !root.join(&goals).symlink_metadata()?.is_dir() {
                    return Err(ErrorKind::InvalidData.into());
                }
                for e in fs::read_dir(root.join(&goals))? {
                    let file = e?
                        .file_name()
                        .into_string()
                        .map_err(|_| ErrorKind::InvalidData)?;
                    if !file.ends_with(".thy") && !file.ends_with(".script") {
                        return Err(ErrorKind::InvalidData.into());
                    }
                    names.push(format!("{goals}/{file}"));
                }
            }
        }
        names.sort();
        Ok(names)
    }

    fn optional(&self, name: &str) -> bool {
        self.draft && name == self.files[1]
    }

    fn record(&self, root: &Path, key: &Key, shared: bool) -> io::Result<String> {
        let mut text = format!("{} {}\n", key.full, key.own);
        let mut known = HashMap::new();
        for name in self.paths(root, shared)? {
            if name.contains(['\t', '\n', '\r']) {
                return Err(ErrorKind::InvalidData.into());
            }
            let path = root.join(&name);
            if !shared && self.optional(&name) && !path.try_exists()? {
                continue;
            }
            let stamp = identity(&path)?;
            let hash = match known.get(&stamp) {
                Some(h) if !stamp.is_empty() => *h,
                _ => {
                    let hash = pool::digest(&path)?;
                    known.insert(stamp.clone(), hash);
                    hash
                }
            };
            text.push_str(&format!("{name}\t{stamp}\t{}\n", hex(&hash)));
        }
        text.push_str(&hex(&sha256(text.as_bytes())));
        Ok(text)
    }

    fn load(&self, root: &Path) -> Option<String> {
        let path = root.join(format!("{}.seal", self.name));
        if !path.symlink_metadata().ok()?.is_file() {
            return None;
        }
        fs::read_to_string(path).ok()
    }

    fn verify(
        &self,
        text: &str,
        root: &Path,
        key: &Key,
        exact: bool,
        shared: bool,
    ) -> Option<bool> {
        let (list, digest) = text.rsplit_once('\n')?;
        if hex(&sha256(&text.as_bytes()[..=list.len()])) != digest {
            return None;
        }
        let mut lines = list.lines().peekable();
        let (full, own) = lines.next()?.split_once(' ')?;
        if own != key.own || (exact && full != key.full) {
            return None;
        }
        let mut changed = false;
        let mut known = HashMap::<String, String>::new();
        for name in self.paths(root, shared).ok()? {
            let path = root.join(&name);
            if !shared && self.optional(&name) && !path.try_exists().ok()? {
                if lines
                    .peek()
                    .is_some_and(|l| l.split_once('\t').is_some_and(|(n, _)| n == name))
                {
                    lines.next();
                }
                continue;
            }
            let (saved, data) = lines.next()?.split_once('\t')?;
            if saved != name {
                return None;
            }
            let (stamp, hash) = data.split_once('\t')?;
            let now = identity(&path).ok()?;
            if !shared && !now.is_empty() && now == stamp {
                continue;
            }
            changed |= !now.is_empty() && now != stamp;
            let actual = match known.get(&now) {
                Some(h) if !now.is_empty() => h,
                _ => known
                    .entry(now)
                    .insert_entry(hex(&pool::digest(&path).ok()?))
                    .into_mut(),
            };
            if actual != hash {
                return None;
            }
        }
        lines.next().is_none().then_some(changed)
    }

    pub fn valid(&self, root: &Path, key: &Key, exact: bool) -> bool {
        let Some(text) = self.load(root) else {
            return false;
        };
        let Some(changed) = self.verify(&text, root, key, exact, false) else {
            return false;
        };
        if exact && changed {
            let Ok(updated) = self.record(root, key, false) else {
                return false;
            };
            if !entries(&updated)
                .eq(entries(&text)
                    .filter(|(name, _)| !self.optional(name) || root.join(name).exists()))
            {
                return false;
            }
            let _ = self.write_seal(root, &updated);
        }
        true
    }

    fn write_seal(&self, root: &Path, text: &str) -> io::Result<()> {
        use std::io::Write;
        let path = root.join(format!("{}.seal", self.name));
        unlink(&path)?;
        fs::File::create_new(path)?.write_all(text.as_bytes())
    }

    pub fn seal(&self, root: &Path, key: &Key) -> Res<()> {
        let text = self
            .record(root, key, false)
            .map_err(|e| format!("cannot fingerprint {}: {e}", self.name))?;
        self.write_seal(root, &text)
            .map_err(|e| format!("cannot seal {}: {e}", self.name))
    }
}

fn entries(text: &str) -> impl Iterator<Item = (&str, &str)> {
    text.lines().filter_map(|row| {
        let (name, tail) = row.split_once('\t')?;
        let (_, hash) = tail.split_once('\t')?;
        Some((name, hash))
    })
}

fn identity(path: &Path) -> io::Result<String> {
    let m = path.symlink_metadata()?;
    if !m.is_file() {
        return Err(ErrorKind::InvalidData.into());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(format!(
            "{}:{}:{}:{}:{}:{}:{}",
            m.dev(),
            m.ino(),
            m.len(),
            m.ctime(),
            m.ctime_nsec(),
            m.mtime(),
            m.mtime_nsec()
        ))
    }
    #[cfg(not(unix))]
    Ok(String::new())
}

fn budget() -> u64 {
    std::env::var("PEL_PROOF_CACHE_MB")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(4096)
        .saturating_mul(1 << 16)
}

fn bucket(key: &Key) -> PathBuf {
    crate::project::cache_root()
        .join("proofs-v1")
        .join(&key.full[..1])
}

fn lock(bucket: &Path, write: bool) -> io::Result<fs::File> {
    let f = fs::File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(bucket.join(".lock"))?;
    if write {
        f.lock()?;
    } else {
        f.lock_shared()?;
    }
    Ok(f)
}

fn size(path: &Path) -> Option<u64> {
    let text = fs::read_to_string(path).ok()?;
    let (n, check) = text.split_once('\n')?;
    (hex(&sha256(n.as_bytes())) == check)
        .then(|| n.parse().ok())
        .flatten()
}

fn write_size(path: &Path, bytes: u64) -> io::Result<()> {
    let n = bytes.to_string();
    fs::write(path, format!("{n}\n{}", hex(&sha256(n.as_bytes()))))
}

fn maintain(bucket: &Path, capacity: u64) -> io::Result<()> {
    let pending = bucket.join(".pending");
    let ledger = bucket.join(".bytes");
    if !pending.try_exists()? && size(&ledger).is_some_and(|used| used <= capacity) {
        return Ok(());
    }
    let _guard = lock(bucket, true)?;
    remove_tree(&pending)?;
    write_size(&ledger, trim(bucket, capacity)?)
}

pub(crate) fn enforce_budget() {
    let capacity = budget();
    if capacity == 0 {
        return;
    }
    let root = crate::project::cache_root().join("proofs-v1");
    if !root.is_dir() {
        return;
    }
    for id in 0..16 {
        let bucket = root.join(format!("{id:x}"));
        if bucket.symlink_metadata().is_ok_and(|m| m.is_dir()) {
            if let Err(e) = maintain(&bucket, capacity) {
                if std::env::var_os("PEL_TRACE").is_some() {
                    eprintln!("could not maintain {}: {e}", bucket.display());
                }
            }
        }
    }
}

fn trim(bucket: &Path, capacity: u64) -> io::Result<u64> {
    let mut entries = vec![];
    let mut total = 0u64;
    for entry in fs::read_dir(bucket)? {
        let entry = entry?;
        let name = entry.file_name();
        let bytes = name.as_encoded_bytes();
        if bytes.len() != 64
            || !bytes.iter().all(u8::is_ascii_hexdigit)
            || !entry.file_type()?.is_dir()
        {
            continue;
        }
        if let Some(space) = size(&entry.path().join(".size")) {
            entries.push((entry.metadata()?.modified()?, entry.path(), space));
            total = total.saturating_add(space);
        } else {
            fs::remove_dir_all(entry.path())?;
        }
    }
    entries.sort_unstable();
    let mut reserve = capacity / 4;
    let small = budget() / 64;
    let mut candidates = Vec::new();
    for (_, path, space) in entries.into_iter().rev() {
        if space <= small && space <= reserve {
            reserve -= space;
        } else {
            candidates.push((path, space));
        }
    }
    for (path, space) in candidates.into_iter().rev() {
        if total <= capacity {
            break;
        }
        fs::remove_dir_all(path)?;
        total = total.saturating_sub(space);
    }
    Ok(total)
}

fn remove_tree(path: &Path) -> io::Result<()> {
    match fs::remove_dir_all(path) {
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        other => other,
    }
}

fn unlink(path: &Path) -> io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        other => other,
    }
}

fn transfer(from: &Path, to: &Path, names: &[String]) -> io::Result<u64> {
    let mut bytes = 0u64;
    let mut copied = HashMap::new();
    for name in names {
        let source = from.join(name);
        let dest = to.join(name);
        let id = identity(&source)?;
        if let Some(parent) = dest.parent().filter(|p| *p != to) {
            fs::create_dir_all(parent)?;
        }
        unlink(&dest)?;
        if let Some(other) = copied.get(&id) {
            if !id.is_empty() && fs::hard_link(other, &dest).is_ok() {
                continue;
            }
        }
        bytes = bytes.saturating_add(fs::copy(&source, &dest)?);
        copied.insert(id, dest);
    }
    Ok(bytes)
}

pub(crate) struct Saved<'a> {
    key: &'a Key,
    seal: String,
    _guard: fs::File,
    folder: PathBuf,
    names: Vec<String>,
}

impl Saved<'_> {
    pub fn restore(self, out: &Path, products: &Products) -> io::Result<()> {
        unlink(&out.join(format!("{}.seal", products.name)))?;
        if let Some(unit) = &products.body {
            unlink(&out.join(format!("{}.labels.tsv", products.name)))?;
            unlink(&out.join(format!("{unit}.cert.run")))?;
            remove_tree(&out.join(format!("{}.goals", products.name)))?;
        }
        transfer(&self.folder, out, &self.names)?;
        if products
            .verify(&self.seal, out, self.key, true, true)
            .is_none()
        {
            return Err(io::Error::other(
                "restored proof does not match the cache entry",
            ));
        }
        Ok(())
    }
}

impl Products {
    pub fn find<'a>(&self, key: &'a Key) -> Option<Saved<'a>> {
        if budget() == 0 {
            return None;
        }
        let bucket = bucket(key);
        let folder = bucket.join(&key.full);
        if !folder.symlink_metadata().ok()?.is_dir() {
            return None;
        }
        let guard = lock(&bucket, false).ok()?;
        let seal = self.load(&folder)?;
        self.verify(&seal, &folder, key, true, true)?;
        let names = self.paths(&folder, true).ok()?;
        Some(Saved {
            key,
            seal,
            _guard: guard,
            folder,
            names,
        })
    }

    pub fn publish(&self, root: &Path, key: &Key) {
        if budget() > 0 {
            if let Err(e) = self.store(root, key) {
                if std::env::var_os("PEL_TRACE").is_some() {
                    eprintln!("could not cache {}: {e}", self.name);
                }
            }
        }
    }

    fn store(&self, root: &Path, key: &Key) -> io::Result<()> {
        let bucket = bucket(key);
        fs::create_dir_all(&bucket)?;
        let _guard = lock(&bucket, true)?;
        let folder = bucket.join(&key.full);
        if folder.symlink_metadata().is_ok_and(|m| m.is_dir())
            && self
                .load(&folder)
                .is_some_and(|s| self.verify(&s, &folder, key, true, true).is_some())
        {
            return Ok(());
        }
        let pending = bucket.join(".pending");
        let interrupted = pending.try_exists()?;
        remove_tree(&pending)?;
        fs::create_dir(&pending)?;
        let files = self.paths(root, true)?;
        let text = self.record(root, key, true)?;
        let bytes = transfer(root, &pending, &files)?.saturating_add(text.len() as u64);
        if bytes > budget() {
            return remove_tree(&pending);
        }
        fs::write(pending.join(format!("{}.seal", self.name)), text)?;
        write_size(&pending.join(".size"), bytes)?;
        let capacity = budget() - bytes;
        let usage = bucket.join(".bytes");
        let replacing = folder.try_exists()?;
        remove_tree(&folder)?;
        let available = size(&usage).filter(|used| !interrupted && !replacing && *used <= capacity);
        let retained = match available {
            Some(total) => total,
            None => trim(&bucket, capacity)?,
        };
        write_size(&usage, retained + bytes)?;
        fs::rename(pending, folder)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(tag: &str, run: impl FnOnce(&Path)) {
        let dir = std::env::temp_dir().join(format!("pel-products-{}-{tag}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        run(&dir);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn rebind_checks_names_definitions_and_imports_before_writing() {
        fixture("reads", |root| {
            let path = root.join("dep.lib");
            let input = "ta bool\nc one 0\ndefine yes 0\nfact claim true 0\nfact other false 0\n";
            let label = path.to_string_lossy().into_owned();
            let old = [(&label, input.to_string())];
            let names = [('f', "claim".to_string()), ('d', "yes".to_string())].into();
            let summary = crate::digest::reads::summary(&names, &old);
            let lib = root.join("local.lib");
            let body = format!("{summary}ta bool\nc one 0\nfact result false 0\n");
            let uses = [path.clone()];
            let changed = input.replace("other false", "another true");
            fs::write(&path, &changed).unwrap();
            fs::write(&lib, format!("needs {}\n{body}", crate::digest::library(input))).unwrap();
            assert!(rebind("local", &lib, &uses));
            let kept = fs::read_to_string(&lib).unwrap();
            assert_eq!(kept, format!("needs {}\n{body}", crate::digest::library(&changed)));
            for mismatch in [
                input.replace("c one", "c two"),
                input.replace("claim true", "claim false"),
                input.replace("claim", "missing"),
                input.replace("other", "result"),
                format!("needs missing\n{input}"),
            ] {
                fs::write(&path, mismatch).unwrap();
                assert!(!rebind("local", &lib, &uses));
                assert_eq!(fs::read_to_string(&lib).unwrap(), kept);
            }
            fs::write(&path, input).unwrap();
            for invalid in [body.replace("v3", "v2"), body.replace("reads v3 2", "reads v3 1")] {
                fs::write(&lib, &invalid).unwrap();
                assert!(!rebind("local", &lib, &uses));
                assert_eq!(fs::read_to_string(&lib).unwrap(), invalid);
            }
        });
    }

    #[test]
    fn generated_keys_keep_field_boundaries() {
        assert_ne!(
            Key::generated(&[b"a", b"bc"]).full,
            Key::generated(&[b"ab", b"c"]).full
        );
        assert_ne!(
            Key::generated(&[b"abc", b""]).full,
            Key::generated(&[b"abc"]).full
        );
    }

    #[test]
    fn interrupted_or_oversized_shards_reconcile_on_open() {
        fixture("accounting", |root| {
            let usage = root.join(".bytes");
            let pending = root.join(".pending");
            let first = root.join("a".repeat(64));
            let second = root.join("b".repeat(64));
            for path in [&first, &second, &pending] {
                fs::create_dir(path).unwrap();
                write_size(&path.join(".size"), 12).unwrap();
            }
            write_size(&usage, 36).unwrap();
            maintain(root, 40).unwrap();
            assert_eq!(size(&usage), Some(24));
            assert!(!pending.exists());
            maintain(root, 16).unwrap();
            assert_eq!(size(&usage), Some(12));
            assert_ne!(first.exists(), second.exists());
            let remaining = if first.exists() { first } else { second };
            fs::write(&usage, "damaged").unwrap();
            fs::write(remaining.join(".size"), "damaged").unwrap();
            maintain(root, 16).unwrap();
            assert_eq!(size(&usage), Some(0));
            assert!(!remaining.exists());
        });
    }

    #[test]
    fn exported_theorem_names_affect_reuse_while_output_directories_do_not() {
        let key = |args: &[&str]| {
            let args: Vec<_> = args.iter().map(|s| (*s).to_owned()).collect();
            Products::theory("traces", &args, true, false).map(|(_, flags)| flags)
        };
        let plain = key(&["--bytes", "machine", "a/code"]).unwrap();
        let first = key(&["--require", "entry", "--bytes", "machine", "a/code"]).unwrap();
        assert_ne!(first, plain);
        assert_eq!(first, key(&["--require", "entry", "--bytes", "machine", "b/code"]).unwrap());
        assert_ne!(first, key(&["--require", "other", "--bytes", "machine", "a/code"]).unwrap());
        for args in [&["--require"][..], &["--require", "x\ny"], &["--bytes", "machine"]] {
            assert!(key(args).is_err());
        }
    }

    #[test]
    fn imported_interfaces_are_ordered_and_separate_from_own_inputs() {
        fixture("imports", |root| {
            let exe = root.join("prover");
            let first = root.join("a.lib");
            let second = root.join("b.lib");
            fs::write(&exe, b"prover-a").unwrap();
            fs::write(&first, b"needs library\nreads 0\nta a\n").unwrap();
            fs::write(&second, b"ta b\n").unwrap();
            let imports = [first.clone(), second.clone()];
            let key = |deps: &[PathBuf]| Key::new(&exe, "unit", &[b"theory"], deps).unwrap();
            let original = key(&imports);
            assert_ne!(key(&[second, first.clone()]).full, original.full);
            assert_ne!(key(&imports[..1]).full, original.full);
            assert_eq!(key(&[]).own, original.own);
            fs::write(&first, b"needs library\nreads 1\nread x y\nta a\n").unwrap();
            assert_eq!(key(&imports).full, original.full);
            fs::write(&first, b"needs library\nreads 0\nta changed\n").unwrap();
            let changed = key(&imports);
            assert_ne!(changed.full, original.full);
            assert_eq!(changed.own, original.own);
            fs::write(&exe, b"different prover").unwrap();
            assert_ne!(key(&imports).own, original.own);
        });
    }

    #[test]
    fn exact_entries_bind_keys_contents_and_the_set_of_goals() {
        fixture("body", |root| {
            let products = Products::new("m_body", vec![], true);
            let key = Key::generated(&[b"body"]);
            let other = Key {
                own: key.own.clone(),
                full: "0".repeat(64),
            };
            let proof = root.join("m_body.holproof");
            let goals = root.join("m_body.goals");
            fs::create_dir(&goals).unwrap();
            fs::write(&proof, b"abc").unwrap();
            fs::write(root.join("m_body.lib"), b"lib").unwrap();
            fs::write(root.join("m.cert.run"), b"hint").unwrap();
            fs::write(goals.join("label.thy"), b"goal").unwrap();
            products.seal(root, &key).unwrap();
            let shared = products.record(root, &key, true).unwrap();
            assert!(products.valid(root, &key, true));
            assert!(!products.valid(root, &other, true));
            assert!(products.valid(root, &other, false));
            assert!(products.verify(&shared, root, &key, true, true).is_some());
            fs::write(root.join("m.cert.run"), b"another hint").unwrap();
            assert!(products.valid(root, &key, true));
            assert!(products.verify(&shared, root, &key, true, true).is_none());
            fs::write(goals.join("extra.script"), b"unexpected").unwrap();
            assert!(!products.valid(root, &key, true));
            fs::remove_file(goals.join("extra.script")).unwrap();
            let time = fs::metadata(&proof).unwrap().modified().unwrap();
            let replace = |bytes: &[u8]| {
                let tmp = root.join("swap");
                fs::write(&tmp, bytes).unwrap();
                fs::File::options()
                    .write(true)
                    .open(&tmp)
                    .unwrap()
                    .set_modified(time)
                    .unwrap();
                fs::rename(tmp, &proof).unwrap();
            };
            replace(b"xyz");
            assert!(!products.valid(root, &key, false));
            replace(b"abc");
            assert!(products.valid(root, &key, true));
            fs::remove_file(goals.join("label.thy")).unwrap();
            assert!(!products.valid(root, &key, true));
        });
    }

    #[test]
    fn draft_elision_does_not_apply_to_an_exported_proof() {
        fixture("draft", |root| {
            let draft = Products::new("m_draft", vec!["m_draft.out".into()], false);
            let export = Products::new("m_draft", vec!["m_draft.out".into()], true);
            let key = Key::generated(&[b"draft"]);
            for file in &draft.files {
                fs::write(root.join(file), b"output").unwrap();
            }
            draft.seal(root, &key).unwrap();
            assert!(export.valid(root, &key, true));
            fs::remove_file(root.join("m_draft.holproof")).unwrap();
            assert!(draft.valid(root, &key, true));
            assert!(!export.valid(root, &key, true));
            fs::remove_file(root.join("m_draft.out")).unwrap();
            assert!(!draft.valid(root, &key, true));
        });
    }
}
