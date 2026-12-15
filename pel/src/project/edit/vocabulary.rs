use crate::pool;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

#[derive(PartialEq, Eq)]
pub(in super::super) struct Vocabulary {
    entries: Vec<(PathBuf, pool::Version, [u8; 32])>,
    options: Vec<(OsString, OsString)>,
}

impl Vocabulary {
    pub(in super::super) fn probe(
        exe: &Path,
        out: &Path,
        imports: &[PathBuf],
        names: impl Iterator<Item = impl AsRef<str>>,
    ) -> Option<Self> {
        if !cfg!(unix) || crate::proof_cache::isolated() || std::env::var("PEL_FRESH").as_deref() == Ok("1")
            || std::env::var("PEL_EDIT_VOCAB").as_deref() == Ok("0")
        {
            return None;
        }
        Self::capture(exe, out, imports, names)
    }

    fn capture(
        exe: &Path,
        out: &Path,
        imports: &[PathBuf],
        names: impl Iterator<Item = impl AsRef<str>>,
    ) -> Option<Self> {
        let mut entries = vec![];
        let mut record = |p: &Path| {
            let file = p.symlink_metadata().ok()?;
            if !file.is_file() {
                return None;
            }
            let version = pool::version(&file).ok()?;
            let digest = pool::digest(p).ok()?;
            entries.push((p.to_owned(), version, digest));
            Some(())
        };
        record(exe)?;
        for path in imports {
            record(path)?;
        }
        for name in names {
            let key = format!("vocab_{}", name.as_ref());
            if ["_body", "_draft", "_code"].iter().any(|s| key.ends_with(s)) {
                return None;
            }
            for ext in ["given", "stale"] {
                if !out.join(format!("{key}.{ext}")).symlink_metadata().is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) {
                    return None;
                }
            }
            for ext in ["thy", "lib", "holproof", "key", "seal", "uses"] {
                record(&out.join(format!("{key}.{ext}")))?;
            }
        }
        let mut options: Vec<_> = std::env::vars_os()
            .filter(|(k, _)| k.as_encoded_bytes().starts_with(b"PEL_"))
            .collect();
        options.sort_unstable();
        Some(Self { entries, options })
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn every_library_and_product_is_bound_in_order() {
        let dir = std::env::temp_dir().join(format!("pel-vocabulary-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let exe = dir.join("prover");
        let inputs = [dir.join("first.lib"), dir.join("second.lib")];
        let probe = |imports: &[PathBuf]| Vocabulary::capture(&exe, &dir, imports, ["a", "b"].into_iter());
        assert!(probe(&inputs).is_none());
        let mut paths = vec![exe.clone(), inputs[0].clone(), inputs[1].clone()];
        for n in ["a", "b"] {
            for suffix in ["thy", "lib", "holproof", "key", "seal", "uses"] {
                paths.push(dir.join(format!("vocab_{n}.{suffix}")));
            }
        }
        for p in &paths {
            fs::write(p, b"original").unwrap();
        }
        let baseline = probe(&inputs).unwrap();
        assert!(probe(&inputs).as_ref() == Some(&baseline));
        assert!(probe(&[inputs[1].clone(), inputs[0].clone()]).as_ref() != Some(&baseline));
        assert!(probe(&inputs[1..]).as_ref() != Some(&baseline));
        assert!(Vocabulary::capture(&exe, &dir, &inputs, ["b", "a"].into_iter()).as_ref() != Some(&baseline));
        for path in paths {
            let before = probe(&inputs).unwrap();
            fs::write(&path, b"modified").unwrap();
            assert!(probe(&inputs).as_ref() != Some(&before));
            fs::remove_file(&path).unwrap();
            assert!(probe(&inputs).is_none());
            fs::write(&path, b"original").unwrap();
            assert!(probe(&inputs).as_ref() != Some(&before));
        }
        for ext in ["stale", "given"] {
            let path = dir.join(format!("vocab_b.{ext}"));
            fs::write(&path, b"").unwrap();
            assert!(probe(&inputs).is_none());
            fs::remove_file(&path).unwrap();
        }
        fs::remove_file(&inputs[0]).unwrap();
        std::os::unix::fs::symlink(&inputs[1], &inputs[0]).unwrap();
        assert!(probe(&inputs).is_none());
        fs::remove_dir_all(dir).unwrap();
    }
}
