use super::{callgraph, Expr, ExprKind, FnDef, HashMap, Interfaces, Item, Res, Stmt, StmtKind, Type, Unit};

pub(crate) const WORDS: &str = "pel__arguments_words";

#[derive(Clone, Debug, Eq, PartialEq)]
struct Plan {
    parameters: usize,
    positions: Vec<usize>,
    types: Vec<String>,
}

fn num(line: u32, value: usize) -> Expr {
    Expr { line, kind: ExprKind::Num(value as i128) }
}

fn var(line: u32, name: &str) -> Expr {
    Expr { line, kind: ExprKind::Var(name.into()) }
}

fn index(line: u32, at: usize, ty: &str) -> Expr {
    let value = Expr { line, kind: ExprKind::Index(Box::new(var(line, WORDS)), Box::new(num(line, at))) };
    if ty != "u64" {
        Expr { line, kind: ExprKind::Cast(Box::new(value), ty.into()) }
    } else {
        value
    }
}

pub(super) fn stack_words(f: &FnDef) -> Option<usize> {
    (f.name == "main" && (9..=262).contains(&f.params.len())
        && f.params.iter().all(|(_, ty)| matches!(ty, Type::Name(t, None) if t == "usize"))
        && matches!(&f.result, Some((_, Type::Name(t, None))) if t == "usize" || t == "u64")
        && !f.ghost && f.conv.is_none() && f.given.is_none() && f.reads.is_none()
        && f.signed_abi.is_none() && f.storage_paths.is_empty()).then(|| f.params.len() - 8)
}

pub(super) fn entry_stack(text: &str) -> Res<(usize, usize)> {
    let stack = text.split_once("theorem program_machine_code:").and_then(|(_, rest)| rest.split_once("stack R W r "))
        .and_then(|(_, rest)| rest.split_whitespace().next()).and_then(|n| n.parse::<usize>().ok())
        .ok_or("missing program stack bound at the ARM64 stack entry")?;
    let frame = stack.checked_add(32).ok_or("stack argument frame size overflow")?;
    Ok((stack, frame))
}

pub(super) fn stack_entry(text: &str, words: usize) -> Res<String> {
    let (stack, frame) = entry_stack(text)?;
    Ok(include_str!("../stackentry.thy").replace("@FRAME_LEMMAS@", include_str!("../entryframe.thy").trim_end())
        .replace("@NEED@", &stack.to_string()).replace("@FRAME@", &frame.to_string())
        .replace("@COUNT@", &(words + 2).to_string()).replace("@TAIL@", &words.to_string()))
}

impl Plan {
    fn new(f: &FnDef) -> Option<Self> {
        if (f.name == "main" && stack_words(f).is_none()) || f.ghost || f.given.is_some() || f.conv.is_some() || f.reads.is_some()
            || f.signed_abi.is_some() || !f.storage_paths.is_empty()
        {
            return None;
        }
        let parameters = f.params.len();
        let slots = parameters + f.params.iter().filter(|(_, t)| matches!(t, Type::Slice(..))).count();
        if slots <= 8 {
            return None;
        }
        let mut positions = vec![];
        for (i, (name, ty)) in f.params.iter().enumerate() {
            if crate::syntax::own::param_owner(name).is_some() {
                positions.clear();
            }
            match ty {
                Type::Name(n, None) if crate::lower::limit(n).is_some() => positions.push(i),
                Type::Slice(_, t, _) if t == "u8" || t == "u64" => {}
                _ => return None,
            }
        }
        let count = slots - 6;
        if count > positions.len() || count > 256 {
            return None;
        }
        positions.drain(..positions.len() - count);
        let types = positions.iter().map(|i| match &f.params[*i].1 {
            Type::Name(t, _) => t.clone(),
            _ => unreachable!(),
        }).collect();
        Some(Self { parameters, positions, types })
    }

    fn fields<T>(&self, input: &mut Vec<T>, slot: T) -> Vec<T> {
        let mut fields = Vec::with_capacity(self.positions.len());
        let mut pending = self.positions.iter().copied().peekable();
        for (i, p) in std::mem::take(input).into_iter().enumerate() {
            if pending.peek() == Some(&i) {
                pending.next();
                fields.push(p);
            } else {
                input.push(p);
            }
        }
        input.insert(self.positions[0], slot);
        fields
    }

    fn signature(&self, f: &mut FnDef) -> Res<()> {
        if Self::new(f).as_ref() != Some(self) {
            return Err(format!("line {}: {} and its interface disagree on the argument block", f.line, f.name));
        }
        let values = self.fields(&mut f.params, (WORDS.into(), Type::Slice(false, "u64".into(), None)));
        let mut names = HashMap::new();
        let mut entry = vec![];
        let line = f.line;
        for (i, (x, t)) in values.iter().enumerate() {
            let Type::Name(t, _) = t else { unreachable!() };
            names.insert(x.as_str(), (i, t.as_str()));
            entry.push(Stmt { line, kind: StmtKind::Let(false, x.clone(), Some(t.clone()), index(line, i, t)) });
        }
        let extra = f.free.iter_mut().filter_map(|(_, e)| e.as_mut());
        for e in f.requires.iter_mut().chain(&mut f.ensures).chain(&mut f.measure).chain(&mut f.within).chain(extra) {
            *e = substitute(e, &names);
        }
        let length = Expr { line, kind: ExprKind::Len(Box::new(var(line, WORDS))) };
        f.requires.push(Expr { line, kind: ExprKind::Bin("==", Box::new(length), Box::new(num(line, values.len()))) });
        for (i, ty) in self.types.iter().enumerate() {
            if let Some(limit) = crate::lower::limit(ty).and_then(|v| v.parse::<usize>().ok()) {
                let word = index(line, i, "u64");
                f.requires.push(Expr { line, kind: ExprKind::Bin("<", Box::new(word), Box::new(num(line, limit))) });
            }
        }
        if let Some(body) = &mut f.body {
            body.splice(..0, entry);
        }
        Ok(())
    }

    fn call(&self, line: u32, args: &mut Vec<Expr>, serial: &mut usize, out: &mut Vec<Stmt>) -> Res<()> {
        if args.len() != self.parameters {
            return Err(format!("line {line}: inconsistent argument count before packing"));
        }
        let block = format!("pel__arguments_call_{}", *serial);
        *serial += 1;
        let fields = self.fields(args, var(line, &block));
        out.push(Stmt { line, kind: StmtKind::Array(block.clone(), fields.len(), true) });
        for (i, mut field) in fields.into_iter().enumerate() {
            let ty = &self.types[i];
            if matches!(ty.as_str(), "u8" | "u16" | "u32") {
                let local = format!("{block}_{i}");
                out.push(Stmt { line, kind: StmtKind::Let(false, local.clone(), Some(ty.clone()), field) });
                field = var(line, &local);
            }
            let word = Expr { line: field.line, kind: ExprKind::Cast(Box::new(field), "u64".into()) };
            out.push(Stmt { line, kind: StmtKind::Store(block.clone(), num(line, i), word) });
        }
        Ok(())
    }
}

fn substitute(e: &Expr, names: &HashMap<&str, (usize, &str)>) -> Expr {
    crate::lower::rebuild(e, &|x| {
        let line = x.line;
        match &x.kind {
            ExprKind::Var(v) | ExprKind::Old(v) => names.get(v.as_str()).map(|(i, t)| index(line, *i, t)),
            ExprKind::Quant(all, v, lo, hi, part) if names.contains_key(v.as_str()) => {
                let mut nested = names.clone();
                nested.remove(v.as_str());
                let bounds = |b| Box::new(substitute(b, names));
                Some(Expr { line, kind: ExprKind::Quant(*all, v.clone(), bounds(lo), bounds(hi), Box::new(substitute(part, &nested))) })
            }
            ExprKind::Match(a, arms) => {
                let arms = arms.iter().map(|(p, b)| {
                    let mut nested = names.clone();
                    for x in &p.binds {
                        nested.remove(x.as_str());
                    }
                    (p.clone(), substitute(b, &nested))
                }).collect();
                Some(Expr { line, kind: ExprKind::Match(Box::new(substitute(a, names)), arms) })
            }
            _ => None,
        }
    })
}

fn block(body: &mut Vec<Stmt>, plans: &HashMap<String, Plan>, serial: &mut usize) -> Res<()> {
    for mut stmt in std::mem::take(body) {
        match &mut stmt.kind {
            StmtKind::Call(f, args)
            | StmtKind::Let(_, _, _, Expr { kind: ExprKind::Call(f, args), .. })
            | StmtKind::Assign(_, Expr { kind: ExprKind::Call(f, args), .. })
            | StmtKind::Return(Expr { kind: ExprKind::Call(f, args), .. }) => {
                if let Some(plan) = plans.get(f) {
                    plan.call(stmt.line, args, serial, body)?;
                }
            }
            StmtKind::If(_, yes, no) => {
                block(yes, plans, serial)?;
                block(no, plans, serial)?;
            }
            StmtKind::While(_, _, _, b) => block(b, plans, serial)?,
            StmtKind::Match(_, arms) => {
                for (_, b) in arms {
                    block(b, plans, serial)?;
                }
            }
            _ => {}
        }
        body.push(stmt);
    }
    Ok(())
}

pub(super) fn lower(units: &mut [Unit], calls: &callgraph::Graph, interfaces: &mut Interfaces) -> Res<()> {
    let mut plans = HashMap::new();
    for u in units.iter().filter(|u| !u.trusted && u.given.is_none()) {
        if let Some(f) = u.face.iter().find_map(|item| match item {
            Item::Fn(f) if !f.ghost && f.name == u.name => Some(f),
            _ => None,
        }) {
            if let Some(plan) = Plan::new(f) {
                plans.insert(u.name.clone(), plan);
            }
        }
    }
    if plans.is_empty() {
        return Ok(());
    }
    let affected = |u: &Unit| plans.contains_key(&u.name) || u.calls.iter().any(|name| plans.contains_key(name));
    for (i, u) in units.iter().enumerate().filter(|(_, u)| affected(u) && !u.items.is_empty()) {
        interfaces.check(&calls.callees(i, units), &u.items).map_err(|e| format!("{}: {e}", u.file))?;
    }
    for u in units.iter_mut().filter(|u| affected(u)) {
        for item in u.face.iter_mut().chain(&mut u.items) {
            if let Item::Fn(f) = item {
                if f.ghost || f.name != u.name {
                    continue;
                }
                if let Some(plan) = plans.get(&f.name) {
                    plan.signature(f)?;
                }
                if let Some(body) = &mut f.body {
                    block(body, &plans, &mut 0)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> FnDef {
        let src = include_str!("../../../examples/stackargs/weigh_flags.pel");
        let Item::Fn(f) = crate::syntax::parse(src).unwrap().remove(0) else { panic!() };
        f
    }

    #[test]
    fn fits_exactly_and_proves_bounds_on_the_original_words() {
        let mut f = sample();
        let plan = Plan::new(&f).unwrap();
        assert_eq!(plan.positions, vec![6, 7, 8]);
        assert_eq!(plan.types, ["u8", "u16", "u32"]);
        let old = f.requires.len();
        plan.signature(&mut f).unwrap();
        assert_eq!(f.params.len(), 7);
        assert_eq!(f.params[6].0, WORDS);
        assert!(Plan::new(&f).is_none());
        assert_eq!(f.requires.len(), old + 4);
        for (i, bound) in [256, 65536, 4294967296].into_iter().enumerate() {
            let ExprKind::Bin("<", word, n) = &f.requires[old + 1 + i].kind else { panic!() };
            assert_eq!(**n, num(f.line, bound));
            assert_eq!(**word, index(f.line, i, "u64"));
        }
        assert!(matches!(&f.body.unwrap()[1].kind, StmtKind::Let(false, x, Some(t), _) if x=="h" && t=="u16"));
    }

    #[test]
    fn caller_preserves_owner_position_and_external_boundaries() {
        let mut f = sample();
        f.params[1] = ("pel__own_buffer".into(), Type::Slice(true, "u64".into(), None));
        assert_eq!(Plan::new(&f).unwrap().positions, vec![5, 6, 7, 8]);
        f.params.swap(1, 6);
        assert!(Plan::new(&f).is_none());
        let mut f = sample();
        f.name = "main".into();
        assert!(Plan::new(&f).is_none());
        let mut f = sample();
        f.params.pop();
        assert!(Plan::new(&f).is_none());
        f.params.resize(263, ("a".into(), Type::Name("usize".into(), None)));
        assert!(Plan::new(&f).is_none());
        f.params.truncate(262);
        assert_eq!(Plan::new(&f).unwrap().positions.len(), 256);
    }

    #[test]
    fn native_stack_tail_is_contiguous_and_all_words() {
        let mut f = sample();
        f.name = "main".into();
        for (_, ty) in &mut f.params {
            *ty = Type::Name("usize".into(), None);
        }
        assert_eq!(stack_words(&f), Some(1));
        assert_eq!(Plan::new(&f).unwrap().positions, [6, 7, 8]);
        let mut packed = f.clone();
        Plan::new(&f).unwrap().signature(&mut packed).unwrap();
        assert_eq!(packed.params[6].0, WORDS);
        assert_eq!(packed.params.len(), 7);
        assert!(stack_words(&packed).is_none());
        f.params[8].1 = Type::Name("u32".into(), None);
        assert!(Plan::new(&f).is_none());
        f.params.pop();
        assert!(Plan::new(&f).is_none());
    }

    #[test]
    fn quantifier_shadows_in_the_body_only() {
        let e = Expr { line: 1, kind: ExprKind::Quant(true, "g".into(), Box::new(num(1, 0)), Box::new(var(1, "g")), Box::new(var(1, "g"))) };
        let ExprKind::Quant(_, _, _, hi, body) = substitute(&e, &HashMap::from([("g", (0, "u8"))])).kind else { panic!() };
        assert_eq!(*hi, index(1, 0, "u8"));
        assert_eq!(*body, var(1, "g"));
    }

    #[test]
    fn both_branches_pack_inside_the_branch_and_reject_incorrect_arity() {
        let f = sample();
        let plan = Plan::new(&f).unwrap();
        assert!(plan.call(1, &mut vec![], &mut 0, &mut vec![]).is_err());
        let args = (0..9).map(|i| num(2, i)).collect();
        let call = Stmt { line: 2, kind: StmtKind::Return(Expr { line: 2, kind: ExprKind::Call(f.name.clone(), args) }) };
        let mut body = vec![Stmt { line: 1, kind: StmtKind::If(var(1, "ok"), vec![call.clone()], vec![call]) }];
        block(&mut body, &HashMap::from([(f.name, plan)]), &mut 0).unwrap();
        assert_eq!(body.len(), 1);
        let StmtKind::If(_, yes, no) = &body[0].kind else { panic!() };
        for (i, branch) in [yes, no].into_iter().enumerate() {
            let StmtKind::Array(name, 3, true) = &branch[0].kind else { panic!() };
            assert_eq!(name, &format!("pel__arguments_call_{i}"));
            let StmtKind::Return(Expr { kind: ExprKind::Call(_, args), .. }) = &branch.last().unwrap().kind else { panic!() };
            assert_eq!(args.len(), 7);
            assert_eq!(args[6], var(2, name));
        }
    }
}
