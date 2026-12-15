use super::{ExprKind, Parser, Res, Tok};
use crate::lower::limit;

const MARK: &str = "__pel_";

pub(super) fn specialize(name: &str, types: &str) -> String {
    format!("{name}{MARK}{types}")
}

pub(crate) fn template(name: &str) -> &str {
    name.rsplit_once(MARK)
        .filter(|(base, types)| !base.is_empty() && types.split('_').all(|t| limit(t).is_some()))
        .map_or(name, |(base, _)| base)
}

fn source_name(line: u32, name: &str) -> Res<()> {
    if template(name) != name {
        let base = template(name);
        return Err(format!(
            "line {line}: {name} names a generated instance of {base}, use {base}::<...>"
        ));
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Instance {
    base: String,
    types: Vec<String>,
    formal: Vec<String>,
}

impl Instance {
    pub(super) fn new(name: &str) -> Self {
        let base = template(name);
        if name == base {
            return Self::default();
        }
        let types = name[base.len() + MARK.len()..]
            .split('_')
            .map(str::to_owned)
            .collect();
        Self {
            base: base.to_owned(),
            types,
            formal: Vec::new(),
        }
    }

    pub(super) fn resolve(&self, name: &str) -> Option<String> {
        self.formal
            .iter()
            .position(|x| x == name)
            .map(|i| self.types[i].clone())
    }

    pub(super) fn leave(&mut self) {
        self.formal.clear();
    }
}

impl Parser {
    pub(super) fn executable(&mut self, line: u32, name: String) -> Res<String> {
        source_name(line, &name)?;
        let specific = self.instance.base == name;
        if !self.generic_next() {
            if specific {
                return Err(format!("line {line}: {name} takes no type arguments"));
            }
            if self.eat("<") {
                self.list(">", |p| p.life().map_or_else(|| p.fail("a lifetime"), Ok))?;
            }
            return Ok(name);
        }
        let formal = self.type_names()?;
        if formal.is_empty() {
            return Err(format!("line {line}: expected a type parameter for {name}"));
        }
        if !specific {
            return Err(format!(
                "line {line}: {name} needs explicit type arguments, use {name}::<{}>(...)",
                formal.join(", ")
            ));
        }
        if formal.len() != self.instance.types.len() {
            return Err(format!(
                "line {line}: {name} expects {} type argument{}, got {}",
                formal.len(),
                if formal.len() == 1 { "" } else { "s" },
                self.instance.types.len()
            ));
        }
        self.instance.formal = formal;
        Ok(specialize(&name, &self.instance.types.join("_")))
    }

    pub(super) fn invocation(&mut self, line: u32, mut name: String) -> Res<ExprKind> {
        source_name(line, &name)?;
        if self.eat("::") {
            self.need("<")?;
            let types = self.list(">", |p| {
                let line = p.line();
                let ty = p.scalar()?;
                if limit(&ty).is_none() {
                    return Err(format!(
                        "line {line}: unsupported executable type argument {ty} for {name}"
                    ));
                }
                Ok(ty)
            })?;
            if types.is_empty() {
                return Err(format!("line {line}: expected a type argument for {name}"));
            }
            name = specialize(&name, &types.join("_"));
        }
        self.need("(")?;
        Ok(ExprKind::Call(name, self.list(")", Self::expr)?))
    }

    pub(super) fn is_call(&self) -> bool {
        self.at("(")
            || self.at("::") && matches!(self.toks.get(self.pos + 1), Some((Tok::Sym("<"), _)))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{parse_as, ExprKind, Item, StmtKind, Type};
    use super::template;

    #[test]
    fn type_and_local_names_are_distinct() {
        let source = "pub fn keep<T>(T: T) -> (r: T) ensures r == T { return T; }";
        let items = parse_as(source, "keep__pel_u32").unwrap();
        let Item::Fn(f) = &items[0] else { panic!() };
        assert_eq!(f.name, "keep__pel_u32");
        assert_eq!(
            f.params[0],
            ("T".to_owned(), Type::Name("u32".to_owned(), None))
        );
        let body = f.body.as_ref().unwrap();
        let StmtKind::Return(v) = &body[0].kind else {
            panic!()
        };
        assert_eq!(v.kind, ExprKind::Var("T".into()));
    }

    #[test]
    fn instances_preserve_order_and_do_not_leak() {
        let src = "pub fn map<A, B>(x: A) -> (r: B) ensures r == x { return cast::<B, A>(x); }";
        for (id, target) in [
            ("map__pel_u8_u64", "cast__pel_u64_u8"),
            ("map__pel_u64_u8", "cast__pel_u8_u64"),
        ] {
            let items = parse_as(src, id).unwrap();
            let Item::Fn(f) = &items[0] else { panic!() };
            let body = f.body.as_ref().unwrap();
            let StmtKind::Let(_, _, _, v) = &body[0].kind else {
                panic!()
            };
            assert!(matches!(&v.kind, ExprKind::Call(n, _) if n == target));
            assert_eq!(template(&f.name), "map");
        }
        assert!(parse_as(src, "map")
            .unwrap_err()
            .contains("needs explicit type arguments"));
        assert_eq!(template("client__pel_unknown"), "client__pel_unknown");
    }
}
