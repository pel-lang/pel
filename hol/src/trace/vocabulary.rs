use super::{Recording, RECORDER};
use crate::term::{Signature, Type, SIG};

enum Shape {
    Var(Box<str>),
    App(Box<str>, Box<[Shape]>),
}

fn name(text: &str, remaining: &mut usize) -> Option<Box<str>> {
    *remaining = remaining.checked_sub(64 + text.len())?;
    Some(text.into())
}

impl Shape {
    fn capture(ty: &Type, remaining: &mut usize, depth: u8) -> Option<Self> {
        let depth = depth.checked_sub(1)?;
        Some(match ty {
            Type::Var(n) => Self::Var(name(n, remaining)?),
            Type::App(n, args) => Self::App(
                name(n, remaining)?,
                args.iter()
                    .map(|t| Self::capture(t, remaining, depth))
                    .collect::<Option<_>>()?,
            ),
        })
    }

    fn expand(&self) -> Type {
        match self {
            Self::Var(n) => Type::Var(n.as_ref().into()),
            Self::App(n, args) => {
                Type::App(n.as_ref().into(), args.iter().map(Self::expand).collect())
            }
        }
    }
}

pub struct Vocabulary {
    types: Vec<(Box<str>, usize)>,
    consts: Vec<(Box<str>, Shape)>,
}

fn preparing() -> bool {
    RECORDER.with_borrow(|slot| matches!(slot, Some(Recording::Imports(_))))
}

impl Vocabulary {
    pub fn capture() -> Option<Self> {
        if !preparing() {
            return None;
        }
        let mut remaining = 1usize << 20;
        SIG.with_borrow(|sig| {
            let types = sig
                .types
                .iter()
                .map(|(n, &arity)| Some((name(n, &mut remaining)?, arity)))
                .collect::<Option<_>>()?;
            let consts = sig
                .consts
                .iter()
                .map(|(n, t)| {
                    Some((
                        name(n, &mut remaining)?,
                        Shape::capture(t, &mut remaining, 128)?,
                    ))
                })
                .collect::<Option<_>>()?;
            Some(Self { types, consts })
        })
    }

    pub fn has_constant(&self, name: &str) -> bool {
        self.consts.iter().any(|(n, _)| n.as_ref() == name)
    }

    pub fn install(&self) -> bool {
        if !preparing() {
            return false;
        }
        let next = Signature {
            types: self
                .types
                .iter()
                .map(|(n, k)| (n.as_ref().into(), *k))
                .collect(),
            consts: self
                .consts
                .iter()
                .map(|(n, t)| (n.as_ref().into(), t.expand()))
                .collect(),
        };
        SIG.with_borrow_mut(|sig| {
            if sig.types.iter().any(|(n, k)| next.types.get(n) != Some(k))
                || sig
                    .consts
                    .iter()
                    .any(|(n, t)| next.consts.get(n) != Some(t))
            {
                return false;
            }
            *sig = next;
            true
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{const_type, Term};
    use crate::thm::define;
    use crate::trace::prepare_imports;

    #[test]
    fn snapshots_preserve_polymorphic_type_signatures_and_refuse_conflicts() -> crate::Res<()> {
        assert!(Vocabulary::capture().is_none());
        let captured = std::thread::spawn(|| -> crate::Res<_> {
            prepare_imports()?;
            let x = Term::var("x", Type::Var("'x".into()))?;
            define("identity", &Term::abs(&x, &x)?)?;
            let y = Term::var("y", Type::bool())?;
            define("other", &Term::abs(&y, &y)?)?;
            Ok(Vocabulary::capture().unwrap())
        })
        .join()
        .unwrap()?;
        assert!(!captured.install());
        std::thread::scope(|scope| {
            scope
                .spawn(|| -> crate::Res<_> {
                    prepare_imports()?;
                    assert!(captured.install());
                    let a = Type::Var("'x".into());
                    assert_eq!(const_type("identity"), Some(Type::fun(a.clone(), a)));
                    Ok(())
                })
                .join()
                .unwrap()
        })?;
        prepare_imports()?;
        let z = Term::var("z", Type::bool())?;
        define("identity", &Term::abs(&z, &z)?)?;
        assert!(!captured.install());
        assert_eq!(const_type("other"), None);
        assert_eq!(
            const_type("identity"),
            Some(Type::fun(Type::bool(), Type::bool()))
        );
        Ok(())
    }

    #[test]
    fn a_large_or_deep_type_cannot_exhaust_the_capture_budget() {
        let mut remaining = 127;
        assert!(
            Shape::capture(&Type::fun(Type::bool(), Type::bool()), &mut remaining, 128).is_none()
        );
        let mut ty = Type::bool();
        for _ in 0..128 {
            ty = Type::fun(Type::bool(), ty);
        }
        let mut remaining = 1 << 20;
        assert!(Shape::capture(&ty, &mut remaining, 128).is_none());
    }
}
