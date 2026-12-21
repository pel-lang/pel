use super::{Expr, ExprKind, Parser, Res, Tok};
use crate::lower::limit;

const MARK: &str = "__pel_";

pub(super) fn specialize(name: &str, types: &str) -> String {
    format!("{name}{MARK}{types}")
}

fn encode(ty: &str) -> String {
    if limit(ty).is_some() {
        ty.to_owned()
    } else {
        format!("l{}", pel_digest::hex(ty.as_bytes()))
    }
}

fn decode(arg: &str) -> Option<String> {
    if limit(arg).is_some() {
        return Some(arg.to_owned());
    }
    let hex = arg.strip_prefix('l')?;
    if hex.is_empty() || hex.len() % 2 != 0 || !hex.is_ascii() {
        return None;
    }
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).ok())
        .collect::<Option<Vec<_>>>()?;
    let ty = String::from_utf8(bytes).ok()?;
    if ty == "_"
        || ty.starts_with(|c: char| c.is_ascii_digit())
        || !ty.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric())
        || encode(&ty) != arg
    {
        return None;
    }
    Some(ty)
}

pub(crate) fn template(name: &str) -> &str {
    name.rsplit_once(MARK)
        .filter(|(base, types)| !base.is_empty() && types.split('_').all(|t| decode(t).is_some()))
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
            .map(|arg| decode(arg).unwrap())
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
        for ty in &self.instance.types {
            if limit(ty).is_none() && !self.layouts.contains_key(ty) {
                return Err(format!(
                    "line {line}: unsupported executable type argument {ty} for {name}"
                ));
            }
        }
        self.instance.formal = formal;
        let args = self
            .instance
            .types
            .iter()
            .map(|ty| encode(ty))
            .collect::<Vec<_>>();
        Ok(specialize(&name, &args.join("_")))
    }

    pub(super) fn callee(&mut self, line: u32, mut name: String) -> Res<String> {
        source_name(line, &name)?;
        if self.eat("::") {
            self.need("<")?;
            let types = self.list(">", |p| {
                let line = p.line();
                let ty = p.scalar()?;
                if limit(&ty).is_none() && !p.layouts.contains_key(&ty) {
                    return Err(format!(
                        "line {line}: unsupported executable type argument {ty} for {name}"
                    ));
                }
                Ok(encode(&ty))
            })?;
            if types.is_empty() {
                return Err(format!("line {line}: expected a type argument for {name}"));
            }
            name = specialize(&name, &types.join("_"));
            if name.len() > 200 {
                return Err(format!(
                    "line {line}: executable instance name exceeds 200 bytes"
                ));
            }
        }
        self.need("(")?;
        Ok(name)
    }

    pub(super) fn arguments<A>(&mut self, function: &str,
        mut map: impl FnMut(bool, Expr) -> Res<A>) -> Res<Vec<A>> {
        let mut index = 0;
        let mut position = 0;
        self.list(")", |p| {
            position += 1;
            let mut start = 0;
            while p.ahead(start, &["("]) {
                start += 1;
            }
            let reference = p.ahead(start, &["&"]);
            let write = reference && p.ahead(start + 1, &["mut"]);
            let arg = p.expr()?;
            if let (true, ExprKind::Var(x)) = (reference, &arg.kind) {
                p.call_refs.push(super::CallRef {
                    line: arg.line, function: function.to_string(), index, position, argument: x.clone(), write,
                });
            }
            index += 1;
            index += match &arg.kind {
                ExprKind::Var(x) => p.record_arguments.get(x).copied().unwrap_or_default(),
                ExprKind::Call(f, _) if super::own::Pass::of_marker(f).is_some() => 1,
                _ => 0,
            };
            map(reference, arg)
        })
    }

    pub(super) fn invocation(&mut self, line: u32, name: String) -> Res<ExprKind> {
        let name = self.callee(line, name)?;
        let args = self.arguments(&name, |_, arg| Ok(arg))?;
        Ok(ExprKind::Call(name, args))
    }

    pub(super) fn is_call(&self) -> bool {
        self.at("(")
            || self.at("::") && matches!(self.toks.get(self.pos + 1), Some((Tok::Sym("<"), _)))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{parse_as, ExprKind, Item, StmtKind, Type};
    use super::{decode, encode, template};

    #[test]
    fn layouts_have_canonical_distinct_instance_names() {
        let names = [
            "A",
            "a",
            "_A",
            "A_B",
            "A__pel_u16",
            "L5f",
            "A_0",
            "A_00",
            "u64",
        ];
        let mut used = std::collections::HashSet::new();
        for ty in names {
            let arg = encode(ty);
            assert_eq!(decode(&arg).as_deref(), Some(ty));
            assert!(used.insert(arg.to_ascii_lowercase()));
            assert_eq!(template(&format!("at__pel_u16_{arg}")), "at");
        }
        for bad in [
            "l", "l5", "l4A", "l5f", "l78_77", "l2f", "l30", "l7538", "lff", "lβ",
        ] {
            assert_eq!(decode(bad), None);
            let name = format!("at__pel_{bad}");
            assert_eq!(template(&name), name);
        }
    }

    #[test]
    fn executable_layouts_substitute_members_and_forward_arguments() {
        let src = "layout A_B { key: u8, n: u32 } pub fn slot<T>(x: usize) -> (r: usize) ensures r == T::size() { return next::<u16, T>(x, T::align()); }";
        let id = "slot__pel_l415f42";
        let items = parse_as(src, id).unwrap();
        let Item::Fn(f) = &items[0] else { panic!() };
        assert_eq!(f.name, id);
        let StmtKind::Let(_, _, _, e) = &f.body.as_ref().unwrap()[0].kind else {
            panic!()
        };
        let ExprKind::Call(name, args) = &e.kind else {
            panic!()
        };
        assert_eq!(name, "next__pel_u16_l415f42");
        assert_eq!(args[1].kind, ExprKind::Num(4));
        assert!(parse_as(src, "slot__pel_l41")
            .unwrap_err()
            .contains("unsupported executable"));
        let src = "pub fn size<T>() -> (r: usize) ensures r == T::size() { return T::size(); }";
        for (ty, width) in [("u8", 1), ("u16", 2), ("u32", 4), ("usize", 8), ("u64", 8)] {
            let items = parse_as(src, &format!("size__pel_{ty}")).unwrap();
            let Item::Fn(f) = &items[0] else { panic!() };
            let StmtKind::Return(e) = &f.body.as_ref().unwrap()[0].kind else {
                panic!()
            };
            assert_eq!(e.kind, ExprKind::Num(width));
            let high = src.replace("T::size()", "T::max()");
            let items = parse_as(&high, &format!("size__pel_{ty}")).unwrap();
            let Item::Fn(f) = &items[0] else { panic!() };
            let StmtKind::Return(e) = &f.body.as_ref().unwrap()[0].kind else { panic!() };
            assert_eq!(e.kind, ExprKind::Num((1i128 << (8 * width)) - 1));
            assert!(parse_as(&src.replace("T::size()", "T::max(x)"), &format!("size__pel_{ty}")).is_err());
        }
        assert!(
            parse_as(&src.replace("T::size()", "T::offset(tag)"), "size__pel_u32")
                .unwrap_err()
                .contains("scalar")
        );
    }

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
