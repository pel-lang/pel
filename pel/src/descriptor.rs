use super::{own, Expr, ExprKind, Parser, Res, Tok, Type};
use crate::flat::Structs;
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub(super) struct Field {
    pub path: String,
    pub slot: usize,
    pub header: String,
    pub storage: Option<String>,
}

#[derive(Clone, Debug)]
pub(super) struct Record {
    pub name: String,
    pub header: String,
    pub fields: Vec<Field>,
}

#[derive(Clone, Default)]
pub(super) struct Records {
    pub values: Arc<Vec<Record>>,
    pub empty: BTreeSet<String>,
}

fn value(line: u32, x: &str, old: bool) -> Expr {
    Expr { line, kind: if old { ExprKind::Old(x.into()) } else { ExprKind::Var(x.into()) } }
}

pub(super) fn num(line: u32, n: usize) -> Expr {
    Expr { line, kind: ExprKind::Num(n as i128) }
}

fn bin(line: u32, op: &'static str, a: Expr, b: Expr) -> Expr {
    Expr { line, kind: ExprKind::Bin(op, Box::new(a), Box::new(b)) }
}

fn length(line: u32, name: &str) -> Expr {
    Expr { line, kind: ExprKind::Len(Box::new(value(line, name, false))) }
}

fn held(ty: &Type) -> Option<&str> {
    match ty {
        Type::Name(t, None) => t.strip_prefix("own [")?.strip_suffix(']'),
        _ => None,
    }
}

pub(super) fn owning(structs: &Structs, name: &str) -> bool {
    structs.iter().any(|(n, fields)| n == name && fields.iter().any(|(_, t)| held(t).is_some()))
}

pub(crate) fn header(name: &str) -> Option<(usize, usize, &str)> {
    position(name.strip_prefix("pel__record_")?)
}

pub(crate) fn storage(name: &str) -> Option<(usize, usize, &str)> {
    position(name.strip_prefix("pel__field_")?)
}

fn position(mark: &str) -> Option<(usize, usize, &str)> {
    let (word, tail) = mark.split_once('_')?;
    let (pos, name) = tail.split_once('_')?;
    Some((word.parse().ok()?, pos.parse().ok()?, name))
}

pub(crate) fn spare<'a>(name: &str, from: &'a Expr) -> Option<(&'a str, usize)> {
    let (word, owner, _) = storage(name)?;
    let ExprKind::Index(a, i) = &from.kind else { return None };
    let (ExprKind::Var(x), ExprKind::Num(at)) = (&a.kind, &i.kind) else { return None };
    let (words, pos, _) = header(x)?;
    let length = word.checked_add(1)?;
    (owner == pos && length as i128 == *at && length.checked_add(1)? < words).then_some((x, length))
}

fn layout(name: &str, fields: &[(String, Type)]) -> String {
    let mut text = format!("{}_{name}", name.len());
    for (field, ty) in fields {
        let kind = match held(ty) {
            Some("u8") => 'b',
            Some(_) => 'w',
            None if matches!(ty, Type::Name(n, _) if n == "usize") => 'n',
            None => 'u',
        };
        text += &format!("_{kind}_{}_{field}", field.len());
    }
    text
}

pub(crate) fn tag(params: &[(String, Type)]) -> String {
    let markers = params.iter().filter_map(|(n, _)| (header(n).is_some() || storage(n).is_some()).then_some(n.as_str()))
        .collect::<Vec<_>>();
    if markers.is_empty() { String::new() } else { format!(" records [{}]", markers.join(", ")) }
}

fn local_header(name: &str) -> Option<(usize, usize, &str)> {
    position(name.strip_prefix("pel__record_local_")?)
}

pub(crate) fn fits_slot(expected: &str, actual: &Expr, previous: Option<&Expr>) -> bool {
    let name = match &actual.kind {
        ExprKind::Var(x) => x.as_str(),
        _ => "",
    };
    let shape = |(w, _, ty): (usize, usize, &str)| (w, ty.to_owned());
    if matches!(actual.kind, ExprKind::Part(_, _, _, true)) && matches!(storage(expected), Some((0, _, "storage"))) {
        return matches!(previous.map(|e| &e.kind), Some(ExprKind::Var(x)) if local_header(x).is_some());
    }
    header(expected).map(shape) == header(name).or_else(|| local_header(name)).map(shape)
        && storage(expected).map(shape) == storage(name).map(shape)
}

impl Parser {
    pub(super) fn record_field(&mut self) -> Res<(String, Type)> {
        if !matches!(self.peek(), Tok::Id(_)) || !self.ahead(1, &[":", "own", "["]) {
            return self.param();
        }
        let line = self.line();
        let name = self.fresh()?;
        self.need(":")?;
        self.need("own")?;
        self.need("[")?;
        let t = self.scalar()?;
        self.need("]")?;
        if !matches!(t.as_str(), "u8" | "u64") {
            return Err(format!("line {line}: an owned field needs u8 or u64 elements"));
        }
        Ok((name, Type::Name(format!("own [{t}]"), None)))
    }
}

impl Field {
    pub fn arena(&self) -> bool {
        !self.path.contains('.')
    }

    pub fn word(&self, line: u32, at: usize, old: bool) -> Expr {
        Expr {
            line,
            kind: ExprKind::Index(Box::new(value(line, &self.header, old)), Box::new(num(line, self.slot + at))),
        }
    }
}

impl Records {
    pub fn expand(
        line: u32,
        structs: &Structs,
        params: &mut Vec<(String, Type)>,
        result: &Option<(String, Type)>,
        requires: &mut Vec<Expr>,
        ensures: &mut Vec<Expr>,
    ) -> Res<Self> {
        if !params.iter().any(|(_, ty)| matches!(ty, Type::Name(t, _) if t.starts_with("#arena ")))
            && !structs.iter().any(|(_, fs)| fs.iter().any(|(_, t)| held(t).is_some())) {
            return Ok(Self::default());
        }
        if let Some((_, Type::Name(name, _))) = result {
            if owning(structs, name) {
                return Err(format!("line {line}: return {name} through a mutable record parameter"));
            }
        }
        let mut values = vec![];
        let mut initial = vec![];
        let mut final_state = vec![];
        for (pos, (x, ty)) in std::mem::take(params).into_iter().enumerate() {
            let name = match &ty {
                Type::Slice(_, t, _) => t.trim_start_matches(['&', '[']).trim_end_matches(']'),
                Type::Name(t, _) => t,
            };
            let arena = name.strip_prefix("#arena ");
            let implicit;
            let (name, shape) = if let Some(elem) = arena {
                let tag = if elem == "u8" { "PelArenaU8" } else { "PelArenaU64" };
                if structs.iter().any(|(n, _)| n == tag) {
                    return Err(format!("line {line}: {tag} conflicts with the arena layout"));
                }
                implicit = vec![("storage".into(), Type::Name(format!("own [{elem}]"), None))];
                (tag, &implicit)
            } else {
                if !owning(structs, name) {
                    params.push((x, ty));
                    continue;
                }
                if !matches!(&ty, Type::Slice(true, t, _) if t.starts_with('&')) {
                    return Err(format!("line {line}: {name} has an owned field and must be passed as &mut {name}"));
                }
                (name, &structs.iter().find(|(n, _)| n == name).unwrap().1)
            };
            if values.iter().any(|r: &Record| r.name == x) || params.iter().any(|(n, _)| *n == x) {
                return Err(format!("line {line}: duplicate record parameter {x}"));
            }
            let words = shape.len() + 2 * shape.iter().filter(|(_, t)| held(t).is_some()).count();
            if words > u16::MAX as usize {
                return Err(format!("line {line}: the owner record {name} is too large"));
            }
            let header = format!("pel__record_{words}_{pos}_{}", layout(name, shape));
            params.push((header.clone(), Type::Slice(true, "u64".into(), None)));
            initial.push(bin(line, "==", length(line, &header), num(line, words)));
            let mut slot = 0;
            let mut fields = vec![];
            for (part, ty) in shape {
                let path = if arena.is_some() { x.clone() } else { format!("{x}.{part}") };
                let mut field = Field { path, slot, header: header.clone(), storage: None };
                if let Some(t) = held(ty) {
                    let store = format!("pel__field_{slot}_{pos}_{part}");
                    params.push((store.clone(), Type::Slice(true, t.into(), None)));
                    initial.push(bin(line, "==", field.word(line, 2, false), length(line, &store)));
                    initial.push(bin(line, "<=", field.word(line, 1, false), field.word(line, 2, false)));
                    for at in [0, 2] {
                        final_state.push(bin(line, "==", field.word(line, at, false), field.word(line, at, true)));
                    }
                    final_state.push(bin(line, "<=", field.word(line, 1, false), field.word(line, 2, false)));
                    field.storage = Some(store);
                    slot += 3;
                } else if matches!(ty, Type::Name(s, None) if matches!(s.as_str(), "usize" | "u64")) {
                    slot += 1;
                } else {
                    return Err(format!("line {line}: field {name}.{part} needs usize, u64 or an owned buffer"));
                }
                fields.push(field);
            }
            values.push(Record { name: x, header, fields });
        }
        let records = Self { values: Arc::new(values), empty: BTreeSet::new() };
        if !records.values.is_empty() {
            for r in &*records.values {
                if params.iter().any(|(n, _)| *n == r.name) || result.as_ref().is_some_and(|(n, _)| *n == r.name) {
                    return Err(format!("line {line}: cannot shadow the owner record {}", r.name));
                }
            }
            for e in ensures.iter_mut() {
                *e = own::map(e, &mut |sub| {
                    let ExprKind::Call(op, args) = &sub.kind else { return Ok(None) };
                    if op != "#keeps_spare" {
                        return Ok(None);
                    }
                    let field = match args.as_slice() {
                        [Expr { kind: ExprKind::Var(path), .. }] => records.field(path),
                        _ => None,
                    };
                    let Some(f) = field.filter(|f| f.storage.is_some() && !f.arena()) else {
                        return Err(format!("line {}: use keeps_spare() on an output buffer field", sub.line));
                    };
                    Ok(Some(own::keeps_spare(sub.line, f.storage.as_ref().unwrap(), f.word(sub.line, 1, false))))
                })?;
            }
            for e in requires.iter_mut().chain(ensures.iter_mut()) {
                *e = records.contract(e)?;
            }
            initial.append(requires);
            *requires = initial;
            ensures.extend(final_state);
        }
        Ok(records)
    }

    pub fn local(&mut self, name: String, elem: &str, at: usize) -> Field {
        let tag = if elem == "u8" { "PelArenaU8" } else { "PelArenaU64" };
        let ty = layout(tag, &[("storage".into(), Type::Name(format!("own [{elem}]"), None))]);
        let header = format!("pel__record_local_3_{at}_{ty}");
        let storage = Some(format!("pel__field_0_{at}_storage"));
        let field = Field { path: name.clone(), slot: 0, header: header.clone(), storage };
        Arc::make_mut(&mut self.values).push(Record { name, header, fields: vec![field.clone()] });
        field
    }

    pub fn loop_invariants(&self, line: u32, inv: &mut Vec<Expr>) {
        for field in self.values.iter().flat_map(|record| &record.fields) {
            let Some(storage) = &field.storage else { continue };
            let cap = field.word(line, 2, false);
            inv.push(bin(line, "==", cap.clone(), length(line, storage)));
            inv.push(bin(line, "<=", field.word(line, 1, false), cap));
            if !field.header.starts_with("pel__record_local_") {
                inv.push(bin(line, "==", field.word(line, 0, false), field.word(line, 0, true)));
            }
        }
    }

    pub fn arena(&self, name: &str) -> Option<&Field> {
        self.field(name).filter(|f| f.arena())
    }

    pub fn field(&self, path: &str) -> Option<&Field> {
        self.values.iter().flat_map(|x| &x.fields).find(|f| f.path == path)
    }

    pub fn record(&self, x: &str) -> Option<&Record> {
        self.values.iter().find(|r| r.name == x)
    }

    pub fn complete(&self, line: u32) -> Res<()> {
        if let Some(path) = self.empty.first() {
            return Err(format!("line {line}: refill {path} before leaving its scope"));
        }
        Ok(())
    }

    pub fn contract(&self, e: &Expr) -> Res<Expr> {
        for f in self.values.iter().flat_map(|r| &r.fields).filter(|f| f.storage.is_some()) {
            if f.arena() {
                own::guard_arena(e, &f.path)?;
                continue;
            }
            let prior = format!("old.{}", f.path);
            let normalized = own::map(e, &mut |sub| {
                Ok(match &sub.kind {
                    ExprKind::Old(n) if *n == f.path => Some(value(sub.line, &prior, false)),
                    _ => None,
                })
            })?;
            own::guard(&normalized, &f.path, &[])?;
            own::guard(&normalized, &prior, &[])?;
        }
        self.expression(e, &mut |a, f, old| Ok(value(a.line, f.storage.as_ref().unwrap(), old)), false)
    }

    pub fn expression(
        &self,
        e: &Expr,
        access: &mut impl FnMut(&Expr, &Field, bool) -> Res<Expr>,
        calls: bool,
    ) -> Res<Expr> {
        let field = |a: &Expr| match &a.kind {
            ExprKind::Old(path) => Some((self.field(path)?, true)),
            ExprKind::Var(path) => Some((self.field(path)?, false)),
            _ => None,
        };
        own::map(e, &mut |part| {
            let line = part.line;
            let Some((f, old)) = (match &part.kind {
                ExprKind::Len(a) | ExprKind::Index(a, _) => field(a),
                ExprKind::Call(g, args) if matches!(g.as_str(), "#capacity" | "#prefix") && args.len() == 1 => field(&args[0]),
                _ => field(part),
            }) else {
                match &part.kind {
                    ExprKind::Var(x) | ExprKind::Old(x) | ExprKind::Part(x, ..) if self.record(x).is_some() || self.field(x).is_some() => {
                        return Err(format!("line {line}: cannot copy or slice the owner record or field {x}"));
                    }
                    ExprKind::Call(g, args) if calls && args.iter().any(|a| matches!(&a.kind, ExprKind::Var(x) if self.record(x).is_some())) => {
                        let actuals = self.arguments(args, access)?;
                        return Ok(Some(Expr { line, kind: ExprKind::Call(g.clone(), actuals) }));
                    }
                    _ => {}
                }
                return Ok(None);
            };
            if !old && self.empty.contains(&f.path) {
                return Err(format!("line {line}: {} is empty after move", f.path));
            }
            let out = match &part.kind {
                ExprKind::Var(_) | ExprKind::Old(_) if f.storage.is_none() => f.word(line, 0, old),
                ExprKind::Len(_) if f.storage.is_some() => f.word(line, 1, old),
                ExprKind::Call(g, args) if g == "#prefix" && f.storage.is_some() => {
                    if calls || f.arena() {
                        return Err(format!("line {line}: seq() is for owned buffers in contracts"));
                    }
                    own::prefix(line, access(&args[0], f, old)?, f.word(line, 1, old))
                }
                ExprKind::Call(_, _) if f.storage.is_some() => f.word(line, 2, old),
                ExprKind::Index(_, _) if f.arena() && calls => {
                    return Err(format!("line {line}: access {} through an allocation", f.path));
                }
                ExprKind::Index(a, i) if f.storage.is_some() => Expr {
                    line,
                    kind: ExprKind::Index(Box::new(access(a, f, old)?), Box::new(self.expression(i, access, calls)?)),
                },
                _ => return Err(format!("line {line}: {} is a field, use its value or move its owner", f.path)),
            };
            Ok(Some(out))
        })
    }

    pub fn arguments(
        &self,
        args: &[Expr],
        access: &mut impl FnMut(&Expr, &Field, bool) -> Res<Expr>,
    ) -> Res<Vec<Expr>> {
        let mut built = vec![];
        let mut sent = BTreeSet::new();
        for a in args {
            if let ExprKind::Var(x) = &a.kind {
                if let Some(r) = self.record(x) {
                    if !sent.insert(x) {
                        return Err(format!("line {}: duplicate exclusive borrow of {x}", a.line));
                    }
                    if let Some(f) = r.fields.iter().find(|f| self.empty.contains(&f.path)) {
                        return Err(format!("line {}: refill {} before passing {x}", a.line, f.path));
                    }
                    built.push(value(a.line, &r.header, false));
                    built.extend(r.fields.iter().filter_map(|f| f.storage.as_ref().map(|s| value(a.line, s, false))));
                    continue;
                }
            }
            built.push(self.expression(a, access, true)?);
        }
        Ok(built)
    }
}

#[path = "arena_result.rs"]
mod arena_result;

#[cfg(test)]
mod tests {
    use super::super::{parse, FnDef, Item, StmtKind};
    use super::*;

    const LINE: &str = "struct Line { text: own [u8], cut: usize }";
    const PAIR: &str = "struct Pair { mark: usize, low: own [u8], high: own [u64] }";

    fn function(def: &str, body: &str) -> Res<FnDef> {
        let mut items = parse(&format!("{def} pub fn main{body}"))?;
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        Ok(f)
    }

    #[test]
    fn written_references_follow_all_storage_arguments() -> Res<()> {
        for (def, ty) in [(LINE, "Line"), (PAIR, "Pair")] {
            let source = |input: &str| format!("{def}
                pub fn read(x: &mut {ty}, src: &[u8]) -> (r: usize) {{ return src.len(); }}
                pub fn main(x: &mut {ty}, src: &mut [u8]) -> (r: usize) {{
                    let n = read(&mut x, {input});
                    return n;
                }}");
            let items = parse(&source("&src"))?;
            crate::elab::check("storage", &items)?;
            let reason = parse(&source("&mut src")).unwrap_err();
            assert!(reason.contains("read takes argument 2 as &; write &src"), "{reason}");
        }
        Ok(())
    }

    #[test]
    fn word_layout_and_frame() -> Res<()> {
        let f = function(LINE, "(x: &mut Line) -> (r: usize)
            ensures r == x.text.len(), x.cut == r,
            forall i in 0..x.text.len(): i < old(x.text).len() ==> x.text[i] == old(x.text)[i]
            { let b = move x.text; x.cut = b.len(); x.text = move b; return x.cut; }")?;
        assert_eq!(f.params, [("pel__record_4_0_4_Line_b_4_text_n_3_cut".to_string(), Type::Slice(true, "u64".into(), None)),
                             ("pel__field_0_0_text".to_string(), Type::Slice(true, "u8".into(), None))]);
        assert_eq!(f.requires.len(), 3);
        assert_eq!(f.ensures.len(), 6);
        let saved: Vec<_> = f.body.unwrap().into_iter().filter_map(|s| match s.kind {
            StmtKind::Store(_, Expr { kind: ExprKind::Num(i), .. }, _) => Some(i),
            _ => None,
        }).collect();
        assert_eq!(saved, [3, 1]);
        let f = function(PAIR, "(x: &mut Pair, i: usize) -> (r: usize) {
            let lo = move x.low; let hi = move x.high;
            x.high = move hi; x.low = move lo; return x.mark + i;
        }")?;
        let names: Vec<_> = f.params.iter().map(|p| p.0.as_str()).collect();
        assert_eq!(names, ["pel__record_7_0_4_Pair_n_4_mark_b_3_low_w_4_high", "pel__field_1_0_low", "pel__field_4_0_high", "i"]);
        assert_eq!(f.ensures.len(), 6);
        Ok(())
    }

    #[test]
    fn storage_survives_moves_and_joins() -> Res<()> {
        function(LINE, "(x: &mut Line) -> (r: usize) {
            let a = move x.text;
            if a.len() == 0 { let b = move a; x.text = move b; } else { x.text = move a; }
            return x.text.len();
        }")?;
        function(LINE, "(x: &mut Line) -> (r: usize) {
            let b = move x.text;
            if b.try_push(42) { x.text = move b; return 1; } else { x.text = move b; return 0; }
        }")?;
        function(LINE, "(x: &mut Line) -> (r: usize) requires 0 < x.text.len() {
            let c = x.text[0]; return c as usize;
        }")?;
        Ok(())
    }

    #[test]
    fn holes_cannot_escape() {
        for (body, why) in [
            ("let y = x;", "cannot copy"),
            ("let y = x.text;", "move its owner"),
            ("let a = move x.text; let b = move x.text;", "empty after move"),
            ("let a = move x.text; x.cut = x.text.len();", "empty after move"),
            ("let a = move x.text; let y = take(x);", "before passing"),
            ("let a = move x.text;", "refill x.text"),
            ("let a = move x.text; x.text = a;", "refill x.text with move"),
            ("let a = move x.text; x.text = other(move a);", "refill x.text with move"),
            ("let a = move x.text; x.text = move a; x.text = move a;", "overwrite the live owner"),
            ("let a = move x.text; x.text = move a; x.cut = a.len();", "was moved"),
            ("if x.cut > 0 { let a = move x.text; }", "inconsistent owner fields"),
            ("let y = call(x, x);", "duplicate exclusive borrow"),
            ("x.text[0] = 3;", "move the buffer"),
            ("let pel__record_3_0_t = 0;", "reserved for owner records"),
        ] {
            let body = format!("(x: &mut Line) -> (r: usize) {{ {body} return 0; }}");
            let err = function(LINE, &body).unwrap_err();
            assert!(err.contains(why), "{body}: {err}");
        }
        for params in ["x: Line", "x: &Line", "x: &mut [Line]"] {
            assert!(function(LINE, &format!("({params}) -> (r: usize) {{ return 0; }}")).unwrap_err().contains("&mut Line"));
        }
        let code = "(x: &mut Pair) -> (r: usize) { let a = move x.low; let b = move x.high; x.low = move b; x.high = move a; return 0; }";
        assert!(function(PAIR, code).unwrap_err().contains("original storage"));
    }

    #[test]
    fn contracts_distinguish_entry_and_current_length() {
        for claim in ["x.text[0] == 0", "forall i in 0..x.text.capacity(): x.text[i] == 0",
                      "forall i in 0..old(x.text).len(): x.text[i] == 0",
                      "forall i in 0..x.text.len(): old(x.text)[i] == 0"] {
            let body = format!("(x: &mut Line) -> (r: usize) ensures {claim} {{ return 0; }}");
            assert!(function(LINE, &body).unwrap_err().contains("spare capacity"), "{claim}");
        }
    }

    #[test]
    fn index_bounds_survive_line_breaks_but_not_shadowing() -> Res<()> {
        function(LINE, "(x: &mut Line, k: usize) -> (r: usize)
            ensures forall i in 0..x.text.len():
                i + k < old(x.text).len() ==>
                x.text[i] == old(x.text)[i + k]
            { return 0; }")?;
        for bad in ["forall i in 0..x.text.len(): forall i in 0..x.text.capacity(): x.text[i] == 1",
                    "k + 1 < x.text.len() ==> x.text[k + 2] == 1",
                    "k < old(x.text).len() ==> x.text[k] == 1",
                    "k < x.text.len() ==> old(x.text)[k] == 1"] {
            let code = format!("(x: &mut Line, k: usize) -> (r: usize) ensures {bad} {{ return k; }}");
            assert!(function(LINE, &code).unwrap_err().contains("spare capacity"), "{bad}");
        }
        Ok(())
    }
}
