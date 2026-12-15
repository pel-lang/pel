use std::collections::{BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

const LIMIT: u64 = 48 << 20;

struct Files {
    name: String,
    size: u64,
    items: Vec<(PathBuf, PathBuf)>,
}

impl Files {
    fn take(out: &Path, name: String) -> Option<Self> {
        if !["_face", "_shape", "_code", "_body", "_rules"]
            .iter()
            .any(|ext| name.ends_with(ext))
        {
            return None;
        }
        let mut saved = Self {
            name,
            size: 0,
            items: Vec::new(),
        };
        for ext in ["lib", "holproof", "own", "seal", "key", "out"] {
            if ext == "out" && !saved.name.ends_with("_code") {
                continue;
            }
            let path = out.join(format!("{}.{ext}", saved.name));
            let meta = path.symlink_metadata().ok()?;
            saved.size = saved.size.checked_add(meta.len())?;
            if !meta.is_file() || saved.size > LIMIT {
                return None;
            }
            let held = path.with_extension(format!("{ext}.held"));
            fs::rename(&path, &held).ok()?;
            saved.items.push((path, held));
        }
        Some(saved)
    }

    fn offer(&self, out: &Path, own: &str) {
        let stamp = out.join(format!("{}.own.held", self.name));
        if !fs::read_to_string(stamp).is_ok_and(|text| text == own)
            || self
                .items
                .iter()
                .any(|(p, _)| p.try_exists().unwrap_or(true))
        {
            return;
        }
        for (i, (path, held)) in self.items.iter().enumerate() {
            if fs::rename(held, path).is_err() {
                for (applied, _) in &self.items[..i] {
                    let _ = fs::remove_file(applied);
                }
                return;
            }
        }
    }
}

impl Drop for Files {
    fn drop(&mut self) {
        for (_, held) in &self.items {
            let _ = fs::remove_file(held);
        }
    }
}

#[derive(Default)]
struct State {
    pending: BTreeSet<String>,
    prior: VecDeque<Files>,
}

#[derive(Clone, Default)]
pub(in super::super) struct Deferred(Arc<Mutex<State>>);

impl Deferred {
    pub(in super::super) fn mark(&self, name: &str) {
        self.0.lock().unwrap().pending.insert(name.to_string());
    }

    pub(in super::super) fn offer(&self, out: &Path, name: &str, own: &str) {
        let mut state = self.0.lock().unwrap();
        if let Some(i) = state.prior.iter().position(|f| f.name == name) {
            if let Some(files) = state.prior.remove(i) {
                files.offer(out, own);
            }
        }
    }

    pub(super) fn finish(&self, out: &Path, success: bool) {
        let mut state = self.0.lock().unwrap();
        if !success {
            state.prior.clear();
        }
        for name in std::mem::take(&mut state.pending) {
            if !out.join(format!("{name}.stale")).exists() {
                continue;
            }
            state.prior.retain(|f| f.name != name);
            if success {
                if let Some(files) = Files::take(out, name.clone()) {
                    let mut size = state.prior.iter().map(|f| f.size).sum::<u64>() + files.size;
                    while state.prior.len() >= 64 || size > LIMIT {
                        let Some(old) = state.prior.pop_front() else {
                            break;
                        };
                        size -= old.size;
                    }
                    state.prior.push_back(files);
                }
            }
            super::forget(out, &name);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn temporary_candidates_have_no_active_proof_or_edges_until_selected() {
        let out = std::env::temp_dir().join(format!("pel-quarantine-{}", std::process::id()));
        fs::create_dir(&out).unwrap();
        let saved = Deferred::default();
        let make = |name: &str| {
            for ext in ["stale", "key", "own", "uses", "lib", "holproof", "seal"] {
                fs::write(out.join(format!("{name}.{ext}")), ext).unwrap();
            }
            saved.mark(name);
        };
        let held = out.join("a_face.holproof.held");
        let proof = out.join("a_face.holproof");
        make("a_face");
        make("vocab_x");
        make("b_code");
        saved.finish(&out, true);
        assert!(!proof.exists() && held.exists());
        assert!(!out.join("a_face.uses").exists());
        assert!(!out.join("vocab_x.lib.held").exists());
        assert!(!out.join("b_code.lib.held").exists());
        assert!(!out.join("b_code.lib").exists());
        saved.offer(&out, "a_face", "another input");
        assert!(!proof.exists() && !held.exists());
        make("a_face");
        saved.finish(&out, true);
        fs::remove_file(out.join("a_face.seal.held")).unwrap();
        saved.offer(&out, "a_face", "own");
        assert!(!proof.exists() && !held.exists());
        assert!(!out.join("a_face.lib").exists());
        make("a_face");
        saved.finish(&out, true);
        fs::write(&proof, "active").unwrap();
        saved.offer(&out, "a_face", "own");
        assert_eq!(fs::read_to_string(&proof).unwrap(), "active");
        make("a_face");
        saved.finish(&out, true);
        saved.offer(&out, "a_face", "own");
        assert_eq!(fs::read_to_string(&proof).unwrap(), "holproof");
        assert!(!out.join("a_face.uses").exists());
        make("a_face");
        fs::remove_file(out.join("a_face.stale")).unwrap();
        saved.finish(&out, true);
        assert!(proof.exists() && !held.exists());
        for n in 0..65 {
            make(&format!("t{n:02}_shape"));
        }
        saved.finish(&out, true);
        assert_eq!(saved.0.lock().unwrap().prior.len(), 64);
        assert!(!out.join("t00_shape.lib.held").exists());
        make("a_face");
        saved.finish(&out, false);
        assert!(saved.0.lock().unwrap().prior.is_empty());
        assert_eq!(fs::read_dir(&out).unwrap().count(), 0);
        make("a_face");
        fs::OpenOptions::new()
            .write(true)
            .open(&proof)
            .unwrap()
            .set_len(LIMIT)
            .unwrap();
        saved.finish(&out, true);
        assert_eq!(fs::read_dir(&out).unwrap().count(), 0);
        fs::remove_dir(out).unwrap();
    }
}
