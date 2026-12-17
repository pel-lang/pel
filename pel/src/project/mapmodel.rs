use super::{Res, MODEL};
use std::borrow::Cow;
use std::sync::LazyLock;

pub(super) fn requested(text: &str) -> Res<bool> {
    let mut found = false;
    for (i, line) in text.lines().enumerate() {
        let line = line.split('#').next().unwrap_or("").trim();
        let (key, value) = line.split_once('=').unwrap_or((line, ""));
        if key.trim() != "arm_model" {
            continue;
        }
        if found || value.trim() != "\"neon-map-1\"" {
            return Err(format!(
                "pel.toml:{}: expected a single arm_model = \"neon-map-1\"",
                i + 1
            ));
        }
        found = true;
    }
    Ok(found)
}

pub(super) struct Theories {
    pub(super) texts: Vec<(&'static str, Cow<'static, str>)>,
    pub(super) digest: [u8; 32],
}

macro_rules! fragment {
    ($name:literal) => {
        include_str!(concat!("../../../prover/theories/maps/", $name, ".thy"))
    };
}

fn insert(text: &mut Cow<'static, str>, mark: &str, extra: &str) -> Res<()> {
    let mut matches = text.match_indices(mark);
    let Some((at, _)) = matches.next() else {
        return Err(format!("missing ARM model insertion point {mark}"));
    };
    if matches.next().is_some() {
        return Err(format!("ambiguous ARM model insertion point {mark}"));
    }
    text.to_mut().insert_str(at, extra);
    Ok(())
}

fn compose(maps: bool) -> Res<Theories> {
    let mut texts = Vec::new();
    let mut hash = crate::digest::Hash::new();
    for (name, base) in MODEL {
        let mut text = Cow::Borrowed(base);
        if maps {
            match name {
                "arm" => {
                    insert(&mut text, "  | Ext ainstr;", fragment!("instr"))?;
                    insert(
                        &mut text,
                        "  (!x R W (r:num -> num) z c p (h:num -> num) nf vf. go (Ext x)",
                        fragment!("go"),
                    )?;
                }
                "machine" => {
                    insert(
                        &mut text,
                        "  if MOD (DIV w 8388608) 64 = 37 ",
                        fragment!("decode"),
                    )?;
                    insert(&mut text, "  (!x. encode (Ext x)", fragment!("encode"))?;
                    insert(
                        &mut text,
                        "  { intro; rewrite [go_def]; apply ago_memory;",
                        fragment!("memory"),
                    )?;
                }
                "decoding" => text.to_mut().push_str(fragment!("decoding")),
                "modular" => {
                    insert(&mut text, "  (!x. tame (Ext x)", fragment!("tame"))?;
                    insert(
                        &mut text,
                        "  { intro; unfold [go_def]; apply ago_fine;",
                        fragment!("fine"),
                    )?;
                }
                _ => {}
            }
        }
        hash.field(name.as_bytes());
        hash.field(text.as_bytes());
        texts.push((name, text));
    }
    Ok(Theories {
        texts,
        digest: hash.finish(),
    })
}

pub(super) fn get(maps: bool) -> Res<&'static Theories> {
    static BASE: LazyLock<Res<Theories>> = LazyLock::new(|| compose(false));
    static MAPS: LazyLock<Res<Theories>> = LazyLock::new(|| compose(true));
    let data = if maps { &*MAPS } else { &*BASE };
    data.as_ref().map_err(Clone::clone)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_model() {
        let key = r#"arm_model = "neon-map-1""#;
        assert!(!requested(&format!("# {key}")).unwrap());
        assert!(requested(&format!("  {key} # opt in")).unwrap());
        assert!(requested(&format!("{key}\n{key}")).is_err());
        for bad in [
            "arm_model",
            "arm_model=true",
            "arm_model=neon-map-1",
            "arm_model = \"another\"",
        ] {
            assert!(requested(bad).is_err());
        }
    }

    #[test]
    fn distinct_arm_models() {
        let before = get(false).unwrap();
        let after = get(true).unwrap();
        assert_ne!(before.digest, after.digest);
        assert_eq!(before.texts.len(), MODEL.len());
        for (((name, old), (other, new)), (key, raw)) in
            before.texts.iter().zip(&after.texts).zip(MODEL)
        {
            assert_eq!(name, other);
            assert_eq!(*name, key);
            assert_eq!(old, raw);
            assert_eq!(
                old != new,
                matches!(key, "arm" | "machine" | "decoding" | "modular")
            );
        }
    }
}
