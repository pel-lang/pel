use crate::core::*;
use crate::expand::expand;
use crate::logic::*;
use crate::semantics::refinement;
use crate::check::Sequent;
use crate::sha256::hex_digest;
use crate::Res;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

const RESERVED: [&str; 12] = [
    "true", "false", "not", "and", "or", "implies", "forall", "exists", "old", "len", "if", "else",
];

fn distinct<'a>(names: impl Iterator<Item = &'a String>) -> Res<()> {
    let mut seen = BTreeSet::new();
    for n in names {
        if RESERVED.contains(&n.as_str()) || !seen.insert(n) {
            return Err(format!("the name {n} is reserved or used twice in the interface"));
        }
    }
    Ok(())
}

fn ty(t: Ty) -> String {
    match t {
        Ty::U8 => "u8".into(),
        Ty::U16 => "u16".into(),
        Ty::U32 => "u32".into(),
        Ty::U64 => "u64".into(),
        Ty::Usize => "usize".into(),
        Ty::I64 => "i64".into(),
        Ty::Tag(n) => format!("tag{n}"),
        Ty::Int => "int".into(),
    }
}

struct Show<'a> {
    module: &'a Module,
    names: Vec<String>,
    returns: Option<(u32, &'a Enum)>,
}

impl Show<'_> {
    fn slot(&self, s: u32) -> Res<String> {
        let name = |s: u32| self.names.get(s as usize).cloned().ok_or("unknown slot".to_string());
        match s.checked_sub(OLD) {
            Some(s) => Ok(format!("old({})", name(s)?)),
            None => name(s),
        }
    }

    fn args(&self, args: &[Arg], depth: u32) -> Res<String> {
        let mut out = vec![];
        for a in args {
            out.push(match a {
                Arg::Int(t) => self.term(t, depth)?,
                Arg::Arr(a) => self.slot(*a)?,
            });
        }
        Ok(out.join(", "))
    }

    fn variant(&self, a: &Term, b: &Term) -> Option<String> {
        let (Term::Var(v), Term::Lit(n), Some((tag, e))) = (a, b, self.returns) else { return None };
        let (name, _) = e.variants.get(usize::try_from(*n).ok()?)?;
        let result = self.names.get(*v as usize)?.strip_suffix(".tag")?;
        (*v == tag).then(|| format!("({result} is {name})"))
    }

    fn term(&self, t: &Term, depth: u32) -> Res<String> {
        let go = |t: &Term| self.term(t, depth);
        Ok(match t {
            Term::Lit(n) => n.to_string(),
            Term::Var(v) => self.slot(*v)?,
            Term::Bound(i) => format!("${}", depth.checked_sub(i + 1).ok_or("loose variable")?),
            Term::Len(a) => format!("len({})", self.slot(*a)?),
            Term::Add(a, b) => match &**b {
                Term::Mul(m, c) if **m == lit(-1) => format!("({} - {})", go(a)?, go(c)?),
                _ => format!("({} + {})", go(a)?, go(b)?),
            },
            Term::Mul(a, b) => format!("({} * {})", go(a)?, go(b)?),
            Term::Div(a, k) => format!("({} / {k})", go(a)?),
            Term::Mod(a, k) => format!("({} % {k})", go(a)?),
            Term::Sel(a, i) => format!("{}[{}]", self.slot(*a)?, go(i)?),
            Term::App(f, args) => {
                let spec = self.module.specs.get(*f as usize).ok_or("unknown spec fn")?;
                format!("{}({})", spec.name, self.args(args, depth)?)
            }
        })
    }

    fn formula(&self, f: &Formula, depth: u32) -> Res<String> {
        let go = |f: &Formula| self.formula(f, depth);
        Ok(match f {
            Formula::True => "true".into(),
            Formula::False => "false".into(),
            Formula::Le(a, b) => match a {
                Term::Add(a, one) if **one == lit(1) => {
                    format!("({} < {})", self.term(a, depth)?, self.term(b, depth)?)
                }
                _ => format!("({} <= {})", self.term(a, depth)?, self.term(b, depth)?),
            },
            Formula::Eq(a, b) => match self.variant(a, b) {
                Some(text) => text,
                None => format!("({} == {})", self.term(a, depth)?, self.term(b, depth)?),
            },
            Formula::Pred(p, args) => {
                let pred = self.module.preds.get(*p as usize).ok_or("unknown predicate")?;
                format!("{}({})", pred.name, self.args(args, depth)?)
            }
            Formula::Not(a) => format!("not({})", go(a)?),
            Formula::And(a, b) => format!("({} and {})", go(a)?, go(b)?),
            Formula::Or(a, b) => format!("({} or {})", go(a)?, go(b)?),
            Formula::Imp(a, b) => format!("({} implies {})", go(a)?, go(b)?),
            Formula::All(a) => format!("(forall ${depth}: {})", self.formula(a, depth + 1)?),
            Formula::Ex(a) => format!("(exists ${depth}: {})", self.formula(a, depth + 1)?),
        })
    }

    fn layout(&self, f: &Formula, depth: u32, indent: usize, out: &mut String) -> Res<()> {
        let pad = "  ".repeat(indent);
        match f {
            Formula::And(a, b) => {
                self.layout(a, depth, indent, out)?;
                self.layout(b, depth, indent, out)
            }
            Formula::Imp(a, b) => {
                out.push_str(&format!("{pad}if {}:\n", self.formula(a, depth)?));
                self.layout(b, depth, indent + 1, out)
            }
            Formula::All(a) => {
                out.push_str(&format!("{pad}forall ${depth}:\n"));
                self.layout(a, depth + 1, indent + 1, out)
            }
            _ => {
                out.push_str(&format!("{pad}{}\n", self.formula(f, depth)?));
                Ok(())
            }
        }
    }

    fn tree(&self, t: &Tree, indent: usize, out: &mut String) -> Res<()> {
        let pad = "  ".repeat(indent);
        match t {
            Tree::Leaf(t) => out.push_str(&format!("{pad}{}\n", self.term(t, 0)?)),
            Tree::If(c, a, b) => {
                out.push_str(&format!("{pad}if {}\n", self.formula(c, 0)?));
                self.tree(a, indent + 1, out)?;
                out.push_str(&format!("{pad}else\n"));
                self.tree(b, indent + 1, out)?;
            }
        }
        Ok(())
    }
}

fn layout(result: &str, e: &Enum) -> Vec<(String, Slot)> {
    let mut out = vec![(format!("{result}.tag"), Slot::Int(Ty::Tag(e.variants.len() as u8)))];
    for (v, fields) in &e.variants {
        for (i, slot) in fields.iter().enumerate() {
            out.push((format!("{result}.{v}.{i}"), *slot));
        }
    }
    out
}

fn contract(module: &Module, f: &Func, out: &mut String) -> Res<()> {
    let np = f.params as usize;
    let slots = &f.slots[..np + f.results as usize];
    distinct(slots.iter().map(|s| &s.0))?;
    let mut lives: Vec<u32> = vec![];
    let mut parts = vec![];
    for ((name, slot), region) in slots.iter().zip(&f.regions) {
        parts.push(match slot {
            Slot::Int(t) => format!("{name}: {}", ty(*t)),
            Slot::MutSlice(t) => format!("{name}: &mut [{}]", ty(*t)),
            Slot::Slice(t) => {
                let n = lives.iter().position(|r| r == region).unwrap_or(lives.len());
                if n == lives.len() {
                    lives.push(*region);
                }
                format!("{name}: &'{n} [{}]", ty(*t))
            }
        });
    }
    let mut returns = None;
    if let Some(e) = f.returns {
        let e = module.enums.get(e as usize).ok_or("unknown enum")?;
        let first = slots.get(np).ok_or("an enum result needs a tag")?;
        let result = first.0.strip_suffix(".tag").ok_or("an enum result needs a tag")?;
        if layout(result, e) != slots[np..] {
            return Err(format!("the result of {} does not match {}", f.name, e.name));
        }
        returns = Some((f.params, e));
    }
    let public = if f.public { "pub " } else { "" };
    let trust = if f.body == Body::Trusted { "trust " } else { "" };
    let ghost = if f.ghost { "proof " } else { "" };
    let (params, results) = (parts[..np].join(", "), parts[np..].join(", "));
    out.push_str(&format!("\n{public}{trust}{ghost}fn {}({params}) -> ({results})", f.name));
    if let Some((_, e)) = returns {
        out.push_str(&format!(" as {}", e.name));
    }
    out.push('\n');
    let show = Show { module, names: slots.iter().map(|s| s.0.clone()).collect(), returns };
    for (word, list) in [("requires", &f.requires), ("ensures", &f.ensures)] {
        for g in list {
            out.push_str(&format!("  {word}\n"));
            show.layout(g, 0, 2, out)?;
        }
    }
    Ok(())
}

#[derive(Default)]
struct Used {
    specs: RefCell<BTreeSet<u32>>,
    preds: RefCell<BTreeSet<u32>>,
}

impl Subst for Used {
    fn var(&self, v: u32) -> Res<Term> {
        Ok(Term::Var(v))
    }
    fn arr(&self, a: u32) -> Res<u32> {
        Ok(a)
    }
    fn spec(&self, f: u32) -> u32 {
        self.specs.borrow_mut().insert(f);
        f
    }
    fn pred(&self, p: u32) -> u32 {
        self.preds.borrow_mut().insert(p);
        p
    }
}

pub struct Visible<'a> {
    pub funcs: Vec<&'a Func>,
    pub specs: BTreeSet<u32>,
    pub preds: BTreeSet<u32>,
    pub enums: BTreeSet<u32>,
}

pub fn visible(module: &Module) -> Res<Visible<'_>> {
    let shown = |f: &&Func| f.public || f.body == Body::Trusted;
    let mut funcs: Vec<&Func> = module.funcs.iter().filter(shown).collect();
    funcs.sort_by_key(|f| &f.name);
    let used = Used::default();
    for f in &funcs {
        for g in f.requires.iter().chain(&f.ensures) {
            g.subst(&used, 0)?;
        }
    }
    let (mut specs, mut preds) = (BTreeSet::new(), BTreeSet::new());
    loop {
        let spec = used.specs.borrow().difference(&specs).next().copied();
        let pred = used.preds.borrow().difference(&preds).next().copied();
        if let Some(i) = spec {
            specs.insert(i);
            module.specs.get(i as usize).ok_or("unknown spec fn")?.body.subst(&used)?;
        } else if let Some(i) = pred {
            preds.insert(i);
            module.preds.get(i as usize).ok_or("unknown predicate")?.body.subst(&used, 0)?;
        } else {
            break;
        }
    }
    let enums = funcs.iter().filter_map(|f| f.returns).collect();
    Ok(Visible { funcs, specs, preds, enums })
}

fn head(name: &str, params: &[Kind]) -> (String, Vec<String>) {
    let names: Vec<String> = (0..params.len()).map(|i| format!("${i}arg")).collect();
    let show = |(n, k): (&String, &Kind)| match k {
        Kind::Int => format!("{n}: int"),
        Kind::Arr(t) => format!("{n}: [{}]", ty(*t)),
    };
    let list: Vec<String> = names.iter().zip(params).map(show).collect();
    (format!("{name}({})", list.join(", ")), names)
}

pub fn interface(module: &Module) -> Res<String> {
    let seen = visible(module)?;
    let mut imports: Vec<&(String, Hash)> = module.imports.iter().collect();
    imports.sort();
    let mut enums: Vec<&Enum> = vec![];
    for i in seen.enums {
        enums.push(module.enums.get(i as usize).ok_or("unknown enum")?);
    }
    enums.sort_by_key(|e| &e.name);
    let mut specs: Vec<&SpecFn> = seen.specs.iter().map(|i| &module.specs[*i as usize]).collect();
    specs.sort_by_key(|s| &s.name);
    let mut preds: Vec<&Pred> = seen.preds.iter().map(|i| &module.preds[*i as usize]).collect();
    preds.sort_by_key(|p| &p.name);
    distinct(imports.iter().map(|i| &i.0))?;
    distinct(enums.iter().map(|e| &e.name))?;
    distinct(specs.iter().map(|s| &s.name).chain(preds.iter().map(|p| &p.name)))?;
    let mut out = String::from("pel-interface-2\n");
    for (name, Hash(hash)) in imports {
        out.push_str(&format!("\nimport {name} {hash}\n"));
    }
    for e in enums {
        if e.variants.is_empty() || e.variants.len() > 255 {
            return Err(format!("{} needs 1 to 255 variants", e.name));
        }
        distinct(e.variants.iter().map(|v| &v.0))?;
        out.push_str(&format!("\nenum {}\n", e.name));
        for (name, fields) in &e.variants {
            let mut parts = vec![];
            for f in fields {
                parts.push(match f {
                    Slot::Int(t) => ty(*t),
                    Slot::Slice(t) => format!("&[{}]", ty(*t)),
                    Slot::MutSlice(_) => return Err("an enum cannot hold a mutable slice".into()),
                });
            }
            out.push_str(&format!("  {name}({})\n", parts.join(", ")));
        }
    }
    for p in preds {
        let (text, names) = head(&p.name, &p.params);
        out.push_str(&format!("\npred {text}\n"));
        Show { module, names, returns: None }.layout(&p.body, 0, 1, &mut out)?;
    }
    for s in specs {
        let (text, names) = head(&s.name, &s.params);
        out.push_str(&format!("\nspec {text}\n"));
        Show { module, names, returns: None }.tree(&s.body, 1, &mut out)?;
    }
    for f in seen.funcs {
        contract(module, f, &mut out)?;
    }
    Ok(out)
}

pub fn hash(module: &Module) -> Res<String> {
    Ok(hex_digest(interface(module)?.as_bytes()))
}

struct Rename<'a>(&'a BTreeMap<u32, u32>);

impl Subst for Rename<'_> {
    fn var(&self, v: u32) -> Res<Term> {
        Ok(Term::Var(v))
    }
    fn arr(&self, a: u32) -> Res<u32> {
        Ok(a)
    }
    fn spec(&self, f: u32) -> u32 {
        self.0.get(&f).copied().unwrap_or(u32::MAX)
    }
}

fn merge(all: &mut Vec<SpecFn>, module: &Module) -> Res<BTreeMap<u32, u32>> {
    let mut map = BTreeMap::new();
    for (i, spec) in module.specs.iter().enumerate() {
        let mut place = all.len();
        for (k, seen) in all.iter().enumerate() {
            map.insert(i as u32, k as u32);
            if seen.params == spec.params && seen.body == spec.body.subst(&Rename(&map))? {
                place = k;
                break;
            }
        }
        map.insert(i as u32, place as u32);
        if place == all.len() {
            let body = spec.body.subst(&Rename(&map))?;
            let measure = spec.measure.as_ref().map(|m| m.subst(&Rename(&map), 0)).transpose()?;
            let name = spec.name.clone();
            all.push(SpecFn { name, params: spec.params.clone(), measure, body });
        }
    }
    Ok(map)
}

fn contracts(all: &mut Vec<SpecFn>, module: &Module) -> Res<Vec<Func>> {
    let module = expand(module)?;
    let map = merge(all, &module)?;
    let go = |list: &[Formula]| list.iter().map(|g| g.subst(&Rename(&map), 0)).collect::<Res<_>>();
    let mut out = vec![];
    for f in module.funcs {
        out.push(Func { requires: go(&f.requires)?, ensures: go(&f.ensures)?, ..f });
    }
    Ok(out)
}

fn lenders(f: &Func, result: usize) -> BTreeSet<usize> {
    let shared = |i: &usize| matches!(f.slots[*i].1, Slot::Slice(_));
    (0..f.params as usize).filter(shared).filter(|i| f.regions[*i] == f.regions[result]).collect()
}

fn shape(old: &Func, new: &Func) -> Res<()> {
    let kinds = |f: &Func| -> Vec<Slot> {
        f.slots[..(f.params + f.results) as usize].iter().map(|s| s.1).collect()
    };
    if old.ghost != new.ghost || old.params != new.params || kinds(old) != kinds(new) {
        return Err("the signature changed".into());
    }
    for i in old.params as usize..(old.params + old.results) as usize {
        let slice = matches!(old.slots[i].1, Slot::Slice(_));
        if slice && !lenders(new, i).is_subset(&lenders(old, i)) {
            return Err("the result borrows from more parameters".into());
        }
    }
    Ok(())
}

fn same_contract(a: &Func, b: &Func) -> bool {
    shape(a, b).is_ok()
        && shape(b, a).is_ok()
        && a.requires == b.requires
        && a.ensures == b.ensures
}

pub fn check_import(user: &Module, index: usize, dep: &Module) -> Res<()> {
    let mut all = vec![];
    let offered = contracts(&mut all, dep)?;
    let wanted = contracts(&mut all, user)?;
    for f in wanted.iter().filter(|f| f.body == Body::Import(index as u32)) {
        let target = offered.iter().find(|g| g.public && f.name == format!("{}.{}", dep.name, g.name));
        if !target.is_some_and(|g| same_contract(f, g)) {
            return Err(format!("{} does not match its package", f.name));
        }
    }
    Ok(())
}

fn returned<'a>(module: &'a Module, f: &Func) -> Option<&'a Enum> {
    module.enums.get(f.returns? as usize)
}

pub fn compat_goals(old: &[&Module], new: &[&Module]) -> Res<(Vec<SpecFn>, Vec<Sequent>)> {
    let (Some(old_root), Some(new_root)) = (old.last(), new.last()) else {
        return Err("no packages".into());
    };
    if old_root.name != new_root.name {
        return Err("the packages have different names".into());
    }
    let mut specs = vec![];
    let mut read = |list: &[&Module]| -> Res<Vec<(String, Vec<Func>)>> {
        list.iter().map(|m| Ok((m.name.clone(), contracts(&mut specs, m)?))).collect()
    };
    let (before, after) = (read(old)?, read(new)?);
    let mut goals = vec![];
    for f in before[before.len() - 1].1.iter().filter(|f| f.public) {
        let root = &after[after.len() - 1].1;
        let Some(g) = root.iter().find(|g| g.public && g.name == f.name) else {
            return Err(format!("{}: removed from the interface", f.name));
        };
        shape(f, g).map_err(|e| format!("{}: {e}", f.name))?;
        if returned(old_root, f) != returned(new_root, g) {
            return Err(format!("{}: the returned enum changed", f.name));
        }
        goals.extend(refinement(&specs, f, g)?);
    }
    for (name, funcs) in &after {
        for g in funcs.iter().filter(|g| g.body == Body::Trusted) {
            let same = |f: &Func| f.body == Body::Trusted && f.name == g.name && same_contract(f, g);
            if !before.iter().any(|(n, list)| n == name && list.iter().any(same)) {
                return Err(format!("{name}.{}: adds or changes a trusted assumption", g.name));
            }
        }
    }
    Ok((specs, goals))
}
