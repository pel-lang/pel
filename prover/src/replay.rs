use crate::derive::{fresh, gen, prove_hyp, sym};
use crate::script::Script;
use crate::syntax::{Parser, Tok};
use crate::Res;
use pel_hol::term::{const_type, type_arity, Kind, Name, Term, Type};
use pel_hol::thm::{define, define_type, eta_axiom, infinity_axiom, logic, select_axiom, Thm};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone)]
enum Con {
    Ours(Name),
    Image(Term),
}

#[derive(Clone)]
enum Obj {
    Num(i64),
    Name(Rc<str>),
    List(Rc<Vec<Obj>>),
    Op(Name),
    Type(Type),
    Const(Con),
    Var(Term),
    Term(Term),
    Thm(Thm),
}

#[derive(Default)]
struct Map {
    types: HashMap<String, Name>,
    consts: HashMap<String, (Con, Option<String>)>,
    uses: Vec<String>,
}

thread_local! {
    static DEFS: RefCell<Vec<Thm>> = const { RefCell::new(vec![]) };
}

fn unescape(raw: &str) -> String {
    let mut out = String::new();
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' { chars.next().unwrap_or('\\') } else { c });
    }
    out
}

fn quoted(text: &str) -> Res<(String, &str)> {
    let body = text.trim_start().strip_prefix('"').ok_or("expected a quoted name")?;
    let mut escaped = false;
    for (i, c) in body.char_indices() {
        match c {
            '\\' if !escaped => escaped = true,
            '"' if !escaped => return Ok((body[..i].to_string(), &body[i + 1..])),
            _ => escaped = false,
        }
    }
    Err("unclosed quoted name".into())
}

fn read_map(text: &str) -> Res<Map> {
    let mut map = Map::default();
    for (n, line) in text.lines().enumerate() {
        let line = line.trim();
        let fail = |e: String| format!("line {}: {e}", n + 1);
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let words: Vec<&str> = line.split_whitespace().collect();
        match words[0] {
            "use" if words.len() == 2 => map.uses.push(words[1].into()),
            "type" => {
                let (raw, rest) = quoted(&line[4..]).map_err(fail)?;
                let rest: Vec<&str> = rest.split_whitespace().collect();
                match rest[..] {
                    ["as", ours] => map.types.insert(raw, ours.into()),
                    _ => return Err(fail("expected type \"name\" as name".into())),
                };
            }
            "const" => {
                let (raw, rest) = quoted(&line[5..]).map_err(fail)?;
                let rest = rest.trim();
                if let Some(text) = rest.strip_prefix('=') {
                    let t = crate::syntax::term(text.trim()).map_err(fail)?;
                    map.consts.insert(raw, (Con::Image(t), None));
                    continue;
                }
                let rest: Vec<&str> = rest.split_whitespace().collect();
                let entry = match rest[..] {
                    ["as", ours] => (Con::Ours(ours.into()), None),
                    ["as", ours, "by", bridge] => (Con::Ours(ours.into()), Some(bridge.to_string())),
                    _ => return Err(fail("expected const \"name\" as name [by theorem]".into())),
                };
                map.consts.insert(raw, entry);
            }
            _ => return Err(fail(format!("unexpected {}", words[0]))),
        }
    }
    Ok(map)
}

fn tmatch(p: &Term, t: &Term, map: &mut Vec<(Name, Type)>) -> bool {
    match (p.kind(), t.kind()) {
        (Kind::Var(a), Kind::Var(b)) | (Kind::Const(a), Kind::Const(b)) => a == b && p.ty().matches(t.ty(), map),
        (Kind::Bound(i), Kind::Bound(j)) => i == j && p.ty().matches(t.ty(), map),
        (Kind::App(f, x), Kind::App(g, y)) => tmatch(f, g, map) && tmatch(x, y, map),
        (Kind::Abs(_, a), Kind::Abs(_, b)) => p.ty().matches(t.ty(), map) && tmatch(a, b, map),
        _ => false,
    }
}

fn instantiate(th: &Thm, target: &Term) -> Res<Option<Thm>> {
    let mut map = vec![];
    if !th.hyps().is_empty() || !tmatch(th.concl(), target, &mut map) {
        return Ok(None);
    }
    map.retain(|(n, t)| *t != Type::Var(n.clone()));
    let th = if map.is_empty() { th.clone() } else { Thm::inst_type(&map, th)? };
    Ok((th.concl() == target).then_some(th))
}

fn instance_of(img: &Term, ty: &Type) -> Res<Term> {
    if img.ty() == ty {
        return Ok(img.clone());
    }
    let mut map = vec![];
    if !img.ty().matches(ty, &mut map) {
        return Err("bad type for a mapped constant".into());
    }
    let th = Thm::inst_type(&map, &Thm::refl(img)?)?;
    Ok(th.concl().dest_eq().ok_or("instance")?.0.clone())
}

fn rhs(th: &Thm) -> Res<Term> {
    Ok(th.concl().dest_eq().ok_or("expected an equation")?.1.clone())
}

struct Replay<'a> {
    s: &'a mut Script,
    map: Map,
    stack: Vec<Obj>,
    dict: Vec<Option<Obj>>,
    pending: Option<String>,
    images: Vec<Term>,
    candidates: Vec<Thm>,
    steps: u64,
    saved: usize,
}

impl Replay<'_> {
    fn pop(&mut self) -> Res<Obj> {
        self.stack.pop().ok_or_else(|| "the stack is empty".into())
    }

    fn num(&mut self) -> Res<i64> {
        match self.pop()? {
            Obj::Num(n) => Ok(n),
            _ => Err("expected a number".into()),
        }
    }

    fn name(&mut self) -> Res<Rc<str>> {
        match self.pop()? {
            Obj::Name(n) => Ok(n),
            _ => Err("expected a name".into()),
        }
    }

    fn list(&mut self) -> Res<Rc<Vec<Obj>>> {
        match self.pop()? {
            Obj::List(l) => Ok(l),
            _ => Err("expected a list".into()),
        }
    }

    fn ty(&mut self) -> Res<Type> {
        match self.pop()? {
            Obj::Type(t) => Ok(t),
            _ => Err("expected a type".into()),
        }
    }

    fn term(&mut self) -> Res<Term> {
        match self.pop()? {
            Obj::Term(t) => Ok(t),
            _ => Err("expected a term".into()),
        }
    }

    fn var(&mut self) -> Res<Term> {
        match self.pop()? {
            Obj::Var(t) => Ok(t),
            _ => Err("expected a variable".into()),
        }
    }

    fn thm(&mut self) -> Res<Thm> {
        match self.pop()? {
            Obj::Thm(t) => Ok(t),
            _ => Err("expected a theorem".into()),
        }
    }

    fn slot(&mut self) -> Res<usize> {
        usize::try_from(self.num()?).map_err(|_| "bad dictionary key".into())
    }

    fn push_thm(&mut self, th: Thm) {
        self.steps += 1;
        self.stack.push(Obj::Thm(th));
    }

    fn terms(list: &[Obj]) -> Res<Vec<Term>> {
        list.iter().map(|o| match o { Obj::Term(t) => Ok(t.clone()), _ => Err("expected terms".into()) }).collect()
    }

    fn type_op(&self, raw: &str) -> Res<Name> {
        if let Some(ours) = self.map.types.get(raw) {
            return Ok(ours.clone());
        }
        let ours = match raw {
            "bool" | "ind" => raw.to_string(),
            "->" => "fun".into(),
            _ => format!("hl_{}", unescape(raw)),
        };
        match type_arity(&ours) {
            Some(_) => Ok(ours.into()),
            None => Err(format!("unmapped type operator {}", unescape(raw))),
        }
    }

    fn constant(&self, raw: &str) -> Res<Con> {
        if let Some((c, _)) = self.map.consts.get(raw) {
            return Ok(c.clone());
        }
        let ours = match raw {
            "=" => "=".to_string(),
            "select" => "@".into(),
            _ => format!("hl_{}", unescape(raw)),
        };
        match const_type(&ours) {
            Some(_) => Ok(Con::Ours(ours.into())),
            None => Err(format!("unmapped constant {}", unescape(raw))),
        }
    }

    fn is_image(&self, f: &Term) -> bool {
        matches!(f.kind(), Kind::Abs(..)) && self.images.iter().any(|i| tmatch(i, f, &mut vec![]))
    }

    fn conv(&self, t: &Term) -> Res<Option<Thm>> {
        match t.kind() {
            Kind::App(f, x) => {
                let (cf, cx) = (self.conv(f)?, self.conv(x)?);
                let mut th = match (&cf, &cx) {
                    (None, None) => None,
                    _ => {
                        let a = match cf { Some(c) => c, None => Thm::refl(f)? };
                        let b = match cx { Some(c) => c, None => Thm::refl(x)? };
                        Some(Thm::comb(&a, &b)?)
                    }
                };
                let cur = match &th { Some(th) => rhs(th)?, None => t.clone() };
                if let Kind::App(g, _) = cur.kind() {
                    if self.is_image(g) {
                        let b = Thm::beta(&cur)?;
                        let mut step = match th { Some(th) => Thm::trans(&th, &b)?, None => b };
                        if let Some(more) = self.conv(&rhs(&step)?)? {
                            step = Thm::trans(&step, &more)?;
                        }
                        th = Some(step);
                    }
                }
                Ok(th)
            }
            Kind::Abs(hint, _) => {
                let x = fresh(hint, t.ty().dest_fun().ok_or("bad abstraction")?.0)?;
                match self.conv(&t.open(&x)?)? {
                    Some(c) => Ok(Some(Thm::abs(&x, &c)?)),
                    None => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn norm(&self, t: &Term) -> Res<(Term, Option<Thm>)> {
        if self.images.is_empty() {
            return Ok((t.clone(), None));
        }
        match self.conv(t)? {
            Some(th) => Ok((rhs(&th)?, Some(th))),
            None => Ok((t.clone(), None)),
        }
    }

    fn bridge(&self, ours: &str, name: &str) -> Res<Thm> {
        match name {
            "logic" => logic(ours),
            _ => self.s.ctx.thms.get(name).cloned().ok_or_else(|| format!("unknown bridge theorem {name}")),
        }
    }

    fn define_const(&mut self, raw: &str, t: &Term) -> Res<(Con, Thm)> {
        let shown = unescape(raw);
        match self.map.consts.get(raw).cloned() {
            Some((Con::Ours(c), bridge)) => {
                let bridge = bridge.ok_or_else(|| format!("{shown} is mapped to {c} but no bridge theorem is given"))?;
                let b = self.bridge(&c, &bridge)?;
                let (tn, e) = self.norm(t)?;
                let target = Term::eq(&Term::constant(&c, t.ty().clone())?, &tn)?;
                let b = instantiate(&b, &target)?
                    .ok_or_else(|| format!("the bridge {bridge} does not state the HOL Light definition of {shown}"))?;
                let th = match e { Some(e) => Thm::trans(&b, &sym(&e)?)?, None => b };
                Ok((Con::Ours(c), th))
            }
            Some((Con::Image(i), _)) => {
                let img = instance_of(&i, t.ty())?;
                let (tn, e) = self.norm(t)?;
                if img != tn {
                    return Err(format!("the image of {shown} is not its HOL Light definition"));
                }
                let th = Thm::refl(&img)?;
                let th = match e { Some(e) => Thm::trans(&th, &sym(&e)?)?, None => th };
                Ok((Con::Image(i), th))
            }
            None => {
                let name = format!("hl_{shown}");
                let th = define(&name, t)?;
                DEFS.with(|d| d.borrow_mut().push(th.clone()));
                Ok((Con::Ours(name.into()), th))
            }
        }
    }

    fn axiom(&mut self, phi: &Term) -> Res<Thm> {
        let (target, e) = self.norm(phi)?;
        let mut found = None;
        for c in &self.candidates {
            if let Some(th) = instantiate(c, &target)? {
                found = Some(th);
                break;
            }
        }
        let th = found.ok_or_else(|| format!("no bridge or imported theorem proves the assumption {}", crate::syntax::show(&target)))?;
        match e {
            Some(e) => Thm::eq_mp(&sym(&e)?, &th),
            None => Ok(th),
        }
    }

    fn theorem(&mut self, phi: &Term, hyps: &[Term], th: &Thm) -> Res<()> {
        if th.concl() != phi {
            return Err("the theorem does not prove the stated proposition".into());
        }
        if th.hyps().iter().any(|h| !hyps.contains(h)) {
            return Err("the theorem has an undeclared hypothesis".into());
        }
        self.saved += 1;
        let name = format!("hl_{}", self.pending.take().unwrap_or_else(|| format!("thm{}", self.saved)));
        let th = match self.norm(phi)?.1 {
            Some(e) => Thm::eq_mp(&e, th)?,
            None => th.clone(),
        };
        let mut free = vec![];
        th.concl().free_vars(&mut free);
        if !th.hyps().is_empty() || !free.is_empty() {
            return Err(format!("{name} has hypotheses or free variables and cannot be a library fact"));
        }
        self.s.save(&name, &th, false)
    }

    fn define_type_op(&mut self) -> Res<()> {
        let th = self.thm()?;
        let params = self.list()?;
        let (rep, abs, n) = (self.name()?, self.name()?, self.name()?);
        if self.map.types.contains_key(&*n) {
            return Err(format!("type {} is mapped: a mapped type definition is not supported", unescape(&n)));
        }
        let (name, absn, repn) = (format!("hl_{}", unescape(&n)), format!("hl_{}", unescape(&abs)), format!("hl_{}", unescape(&rep)));
        let Kind::App(pred, _) = th.concl().kind() else { return Err("bad witness".into()) };
        let mut ours = BTreeSet::new();
        pred.type_vars(&mut ours);
        let given: Res<Vec<String>> = params.iter().map(|o| match o { Obj::Name(n) => Ok(unescape(n)), _ => Err("expected names".into()) }).collect();
        if given? != ours.iter().map(|n| n.to_string()).collect::<Vec<_>>() {
            return Err(format!("the type variables of {name} are not in the order of our kernel"));
        }
        let (a, b) = define_type(&name, &absn, &repn, &th)?;
        let first = Thm::abs(&rhs(&a)?, &a)?;
        let r = rhs(&b)?.dest_eq().ok_or("typedef")?.1.clone();
        let second = Thm::abs(&r, &sym(&b)?)?;
        DEFS.with(|d| d.borrow_mut().extend([first.clone(), second.clone()]));
        self.stack.push(Obj::Op(name.into()));
        self.stack.push(Obj::Const(Con::Ours(absn.into())));
        self.stack.push(Obj::Const(Con::Ours(repn.into())));
        self.push_thm(first);
        self.push_thm(second);
        Ok(())
    }

    fn define_const_list(&mut self) -> Res<()> {
        let th = self.thm()?;
        let pairs = self.list()?;
        let (mut consts, mut inst, mut defs) = (vec![], vec![], vec![]);
        for pair in pairs.iter() {
            let Obj::List(pair) = pair else { return Err("expected a pair".into()) };
            let (Some(Obj::Name(n)), Some(Obj::Var(v))) = (pair.first(), pair.get(1)) else { return Err("expected a name and a variable".into()) };
            let t = th.hyps().iter().find_map(|h| h.dest_eq().filter(|(l, _)| *l == v).map(|(_, r)| r.clone()));
            let t = t.ok_or("a constant has no defining hypothesis")?;
            let (c, d) = self.define_const(n, &t)?;
            let ct = match &c { Con::Ours(c) => Term::constant(c, v.ty().clone())?, Con::Image(i) => instance_of(i, v.ty())? };
            consts.push(Obj::Const(c));
            inst.push((v.clone(), ct));
            defs.push(d);
        }
        let mut out = Thm::inst(&inst, &th)?;
        for d in &defs {
            out = prove_hyp(d, &out)?;
        }
        if !out.hyps().is_empty() {
            return Err("defineConstList left a hypothesis".into());
        }
        self.stack.push(Obj::List(Rc::new(consts)));
        self.push_thm(out);
        Ok(())
    }

    fn command(&mut self, cmd: &str) -> Res<()> {
        match cmd {
            "absTerm" => {
                let (b, v) = (self.term()?, self.var()?);
                self.stack.push(Obj::Term(Term::abs(&v, &b)?));
            }
            "absThm" => {
                let (th, v) = (self.thm()?, self.var()?);
                self.push_thm(Thm::abs(&v, &th)?);
            }
            "appTerm" => {
                let (x, f) = (self.term()?, self.term()?);
                self.stack.push(Obj::Term(Term::app(&f, &x)?));
            }
            "appThm" => {
                let (b, a) = (self.thm()?, self.thm()?);
                self.push_thm(Thm::comb(&a, &b)?);
            }
            "assume" => {
                let t = self.term()?;
                self.push_thm(Thm::assume(&t)?);
            }
            "axiom" => {
                let phi = self.term()?;
                self.list()?;
                let th = self.axiom(&phi)?;
                self.push_thm(th);
            }
            "betaConv" => {
                let t = self.term()?;
                self.push_thm(Thm::beta(&t)?);
            }
            "cons" => {
                let (t, h) = (self.list()?, self.pop()?);
                let mut out = Vec::with_capacity(t.len() + 1);
                out.push(h);
                out.extend(t.iter().cloned());
                self.stack.push(Obj::List(Rc::new(out)));
            }
            "const" => {
                let n = self.name()?;
                let c = self.constant(&n)?;
                self.stack.push(Obj::Const(c));
            }
            "constTerm" => {
                let ty = self.ty()?;
                let t = match self.pop()? {
                    Obj::Const(Con::Ours(c)) => Term::constant(&c, ty)?,
                    Obj::Const(Con::Image(i)) => instance_of(&i, &ty)?,
                    _ => return Err("expected a constant".into()),
                };
                self.stack.push(Obj::Term(t));
            }
            "deductAntisym" => {
                let (b, a) = (self.thm()?, self.thm()?);
                self.push_thm(Thm::deduct(&a, &b)?);
            }
            "def" => {
                let k = self.slot()?;
                let top = self.stack.last_mut().ok_or("the stack is empty")?;
                if let Obj::Thm(th) = top {
                    *th = pel_hol::trace::seal(th)?;
                }
                let top = top.clone();
                if self.dict.len() <= k {
                    self.dict.resize(k + 1, None);
                }
                self.dict[k] = Some(top);
            }
            "defineConst" => {
                let (t, n) = (self.term()?, self.name()?);
                let (c, th) = self.define_const(&n, &t)?;
                self.stack.push(Obj::Const(c));
                self.push_thm(th);
            }
            "defineConstList" => self.define_const_list()?,
            "defineTypeOp" => self.define_type_op()?,
            "eqMp" => {
                let (b, a) = (self.thm()?, self.thm()?);
                self.push_thm(Thm::eq_mp(&a, &b)?);
            }
            "hdTl" => {
                let l = self.list()?;
                let (h, t) = l.split_first().ok_or("hdTl of an empty list")?;
                self.stack.push(h.clone());
                self.stack.push(Obj::List(Rc::new(t.to_vec())));
            }
            "nil" => self.stack.push(Obj::List(Rc::new(vec![]))),
            "opType" => {
                let args = self.list()?;
                let Obj::Op(op) = self.pop()? else { return Err("expected a type operator".into()) };
                let args: Res<Vec<Type>> = args.iter().map(|o| match o { Obj::Type(t) => Ok(t.clone()), _ => Err("expected types".into()) }).collect();
                let t = Type::App(op, args?.into());
                t.check()?;
                self.stack.push(Obj::Type(t));
            }
            "pop" => {
                self.pop()?;
            }
            "pragma" => {
                if let Obj::Name(n) = self.pop()? {
                    if let Some(rest) = n.strip_prefix("pel.name.") {
                        self.pending = Some(unescape(rest));
                    }
                }
            }
            "proveHyp" => {
                let (b, a) = (self.thm()?, self.thm()?);
                self.push_thm(prove_hyp(&a, &b)?);
            }
            "ref" | "remove" => {
                let k = self.slot()?;
                let entry = self.dict.get_mut(k).ok_or("unknown dictionary key")?;
                let x = if cmd == "ref" { entry.clone() } else { entry.take() };
                self.stack.push(x.ok_or("unknown dictionary key")?);
            }
            "refl" => {
                let t = self.term()?;
                self.push_thm(Thm::refl(&t)?);
            }
            "subst" => {
                let th = self.thm()?;
                let sigma = self.list()?;
                let (Some(Obj::List(tys)), Some(Obj::List(tms))) = (sigma.first(), sigma.get(1)) else { return Err("bad substitution".into()) };
                let mut tymap = vec![];
                for p in tys.iter() {
                    let Obj::List(p) = p else { return Err("bad substitution".into()) };
                    let (Some(Obj::Name(n)), Some(Obj::Type(t))) = (p.first(), p.get(1)) else { return Err("bad substitution".into()) };
                    tymap.push((Name::from(unescape(n)), t.clone()));
                }
                let mut map = vec![];
                for p in tms.iter() {
                    let Obj::List(p) = p else { return Err("bad substitution".into()) };
                    let (Some(Obj::Var(v)), Some(Obj::Term(t))) = (p.first(), p.get(1)) else { return Err("bad substitution".into()) };
                    map.push((v.clone(), t.clone()));
                }
                let mut th = th;
                if !tymap.is_empty() {
                    th = Thm::inst_type(&tymap, &th)?;
                }
                if !map.is_empty() {
                    th = Thm::inst(&map, &th)?;
                }
                self.push_thm(th);
            }
            "sym" => {
                let th = self.thm()?;
                self.push_thm(sym(&th)?);
            }
            "thm" => {
                let phi = self.term()?;
                let hyps = Self::terms(&self.list()?)?;
                let th = self.thm()?;
                self.theorem(&phi, &hyps, &th)?;
            }
            "trans" => {
                let (b, a) = (self.thm()?, self.thm()?);
                self.push_thm(Thm::trans(&a, &b)?);
            }
            "typeOp" => {
                let n = self.name()?;
                let op = self.type_op(&n)?;
                self.stack.push(Obj::Op(op));
            }
            "var" => {
                let (ty, n) = (self.ty()?, self.name()?);
                self.stack.push(Obj::Var(Term::var(&unescape(&n), ty)?));
            }
            "varTerm" => {
                let v = self.var()?;
                self.stack.push(Obj::Term(v));
            }
            "varType" => {
                let n = self.name()?;
                self.stack.push(Obj::Type(Type::Var(unescape(&n).into())));
            }
            "version" => {
                if self.num()? != 6 {
                    return Err("only version 6 articles are read".into());
                }
            }
            _ => return Err(format!("unknown command {cmd}")),
        }
        Ok(())
    }
}

fn candidates(s: &Script, map: &Map) -> Res<Vec<Thm>> {
    let eta = eta_axiom()?;
    let f = eta.concl().dest_eq().ok_or("eta")?.1.clone();
    let select = select_axiom()?;
    let mut fv = vec![];
    select.concl().free_vars(&mut fv);
    let (p, x): (Vec<Term>, Vec<Term>) = fv.into_iter().partition(|v| v.ty().dest_fun().is_some());
    let (Some(p), Some(x)) = (p.first(), x.first()) else { return Err("select".into()) };
    let mut out = vec![gen(&f, &eta)?, gen(p, &gen(x, &select)?)?, infinity_axiom()?];
    for (raw, (c, bridge)) in &map.consts {
        if let (Con::Ours(c), Some(b)) = (c, bridge) {
            let th = match b.as_str() {
                "logic" => logic(c)?,
                _ => s.ctx.thms.get(b).cloned().ok_or_else(|| format!("unknown bridge {b} for {raw}"))?,
            };
            out.push(th);
        }
    }
    for name in &map.uses {
        out.push(s.ctx.thms.get(name).cloned().ok_or_else(|| format!("unknown theorem {name}"))?);
    }
    let mut imported: Vec<(&String, &Thm)> = s.ctx.thms.iter().filter(|(n, _)| n.starts_with("hl_")).collect();
    imported.sort_by(|a, b| a.0.cmp(b.0));
    out.extend(imported.into_iter().map(|(_, th)| th.clone()));
    DEFS.with(|d| out.extend(d.borrow().iter().cloned()));
    Ok(out)
}

fn string(p: &mut Parser) -> Res<String> {
    match p.peek() {
        Some(Tok::Str(s)) => {
            let s = s.clone();
            p.pos += 1;
            Ok(s)
        }
        other => Err(format!("line {}: expected a file name, found {other:?}", p.line())),
    }
}

pub fn import(s: &mut Script, p: &mut Parser) -> Res<()> {
    let art = string(p)?;
    p.need("with")?;
    let mapping = string(p)?;
    p.need(";")?;
    let read = |path: &str| std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"));
    let map = read_map(&read(&mapping)?).map_err(|e| format!("{mapping}: {e}"))?;
    let text = read(&art)?;
    let start = std::time::Instant::now();
    let images = map.consts.values().filter_map(|(c, _)| match c { Con::Image(t) => Some(t.clone()), _ => None }).collect();
    let candidates = candidates(s, &map)?;
    let mut r = Replay { s, map, stack: vec![], dict: vec![], pending: None, images, candidates, steps: 0, saved: 0 };
    for (n, line) in text.lines().enumerate() {
        let line = line.trim_end();
        let done = if line.is_empty() || line.starts_with('#') {
            Ok(())
        } else if let Some(body) = line.strip_prefix('"') {
            match body.strip_suffix('"') {
                Some(raw) => {
                    r.stack.push(Obj::Name(raw.into()));
                    Ok(())
                }
                None => Err("bad name".into()),
            }
        } else if line.as_bytes()[0] == b'-' || line.as_bytes()[0].is_ascii_digit() {
            line.parse().map(|k| r.stack.push(Obj::Num(k))).map_err(|_| "bad number".to_string())
        } else {
            r.command(line)
        };
        done.map_err(|e| format!("{art}: line {}: {line}: {e}", n + 1))?;
    }
    let secs = start.elapsed().as_secs_f64();
    println!("import {art}: {} inferences, {} theorems, {:.3} s, {:.0} inferences per second", r.steps, r.saved, secs, r.steps as f64 / secs.max(1e-9));
    Ok(())
}
