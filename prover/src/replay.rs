use crate::derive::{gen_free, choose, conj, conjunct1, conjunct2, disch, disj1, disj2, disj_cases, exists, fresh, gen, mp, open_quant, prove_hyp, spec, sym, truth};
use crate::script::Script;
use crate::syntax::{Parser, Tok};
use crate::Res;
use pel_hol::term::{const_type, type_arity, Kind, Name, Term, Type};
use pel_hol::thm::{define, define_type, eta_axiom, infinity_axiom, logic, select_axiom, Thm};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::io::BufRead;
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
    typedefs: HashMap<String, Vec<String>>,
    consts: HashMap<String, (Con, Option<String>)>,
    news: HashMap<String, String>,
    uses: Vec<String>,
}

thread_local! {
    static DEFS: RefCell<Vec<Thm>> = const { RefCell::new(vec![]) };
    static OURS: RefCell<HashMap<Name, Thm>> = RefCell::new(HashMap::new());
}

pub fn remember(def: &Thm) {
    if let Some(Kind::Const(c)) = def.concl().dest_eq().map(|(l, _)| l.kind()) {
        OURS.with(|o| o.borrow_mut().insert(c.clone(), def.clone()));
    }
}

pub fn forget(name: &str) {
    OURS.with(|o| o.borrow_mut().remove(name));
}

pub fn definition(fact: &str) -> Option<Thm> {
    let name = fact.strip_suffix("_def")?;
    const_type(name)?;
    OURS.with(|o| o.borrow().get(name).cloned())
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
                    ["as", ours, "by", ref thms @ ..] if thms.len() == 2 || thms.len() == 3 => {
                        map.typedefs.insert(raw.clone(), thms.iter().map(|t| t.to_string()).collect());
                        map.types.insert(raw, ours.into())
                    }
                    _ => return Err(fail("expected type \"name\" as name [by abs_rep rep_abs [predicate]]".into())),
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
                if let ["new", ours] = rest[..] {
                    map.news.insert(raw, ours.to_string());
                    continue;
                }
                let entry = match rest[..] {
                    ["as", ours] => (Con::Ours(ours.into()), None),
                    ["as", ours, "by", bridge] => (Con::Ours(ours.into()), Some(bridge.to_string())),
                    ["as", ours, "by", "def", bridge] => (Con::Ours(ours.into()), Some(format!("def {bridge}"))),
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
    candidates: Vec<(String, Thm)>,
    assumed: BTreeSet<String>,
    bridged: BTreeSet<String>,
    known: HashMap<Term, Thm>,
    typedefs: HashMap<String, (Term, Thm, Thm)>,
    defined: HashMap<String, (Term, Con, Thm)>,
    refused: Vec<String>,
    closed: usize,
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
            "bool" | "ind" | "fun" => raw.to_string(),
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
            "select" | "@" => "@".into(),
            _ => match self.map.news.get(raw) {
                Some(n) => n.clone(),
                None => format!("hl_{}", unescape(raw)),
            },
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
        find_bridge(self.s, ours, name)
    }

    fn define_const(&mut self, raw: &str, t: &Term) -> Res<(Con, Thm)> {
        let shown = unescape(raw);
        match self.map.consts.get(raw).cloned() {
            Some((Con::Ours(c), bridge)) => {
                let bridge = bridge.ok_or_else(|| format!("{shown} is mapped to {c} but no bridge theorem is given"))?;
                let b = self.bridge(&c, &bridge)?;
                self.bridged.insert(format!("{shown} as {c} by {bridge}"));
                let (tn, e) = self.norm(t)?;
                let target = Term::eq(&Term::constant(&c, t.ty().clone())?, &tn)?;
                let b = instantiate(&b, &target)?.ok_or_else(|| {
                    format!("the bridge {bridge} does not state the HOL Light definition of {shown}: {}", crate::syntax::show(&target))
                })?;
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
                let name = self.map.news.get(raw).cloned().unwrap_or_else(|| format!("hl_{shown}"));
                let th = define(&name, t)?;
                DEFS.with(|d| d.borrow_mut().push(th.clone()));
                Ok((Con::Ours(name.into()), th))
            }
        }
    }

    fn axiom(&mut self, phi: &Term) -> Res<Thm> {
        let (target, e) = self.norm(phi)?;
        let mut found = self.known.get(&target).cloned();
        if found.is_some() {
            self.assumed.insert("a theorem of this import".into());
        }
        for (name, c) in self.candidates.iter().take_while(|_| found.is_none()) {
            if let Some(th) = instantiate(c, &target)? {
                found = Some(th);
                self.assumed.insert(name.clone());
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
        let name = format!("hl_{}", self.pending.take().unwrap_or_else(|| format!("thm{}", self.saved + 1)));
        let th = match self.norm(phi)?.1 {
            Some(e) => Thm::eq_mp(&e, th)?,
            None => th.clone(),
        };
        if !th.hyps().is_empty() {
            self.refused.push(format!("{name}: hypotheses"));
            return Ok(());
        }
        let mut free = vec![];
        th.concl().free_vars(&mut free);
        let th = if free.is_empty() { th } else { self.closed += 1; gen_free(&th)? };
        if self.s.ctx.thms.contains_key(&name) {
            self.refused.push(format!("{name}: the name is taken"));
            return Ok(());
        }
        self.saved += 1;
        self.known.insert(phi.clone(), th.clone());
        self.s.save(&name, &th, false)
    }

    fn type_def(&mut self, n: &str, abs: &str, rep: &str, th: &Thm) -> Res<(Term, Thm, Thm)> {
        let Kind::App(pred, _) = th.concl().kind() else { return Err("bad witness".into()) };
        let pred = pred.clone();
        let Some(by) = self.map.typedefs.get(n).cloned() else {
            if self.map.types.contains_key(n) {
                return Err(format!("type {} is mapped without its type definition theorems", unescape(n)));
            }
            let (name, absn, repn) = (format!("hl_{}", unescape(n)), format!("hl_{}", unescape(abs)), format!("hl_{}", unescape(rep)));
            let mut free = vec![];
            th.concl().free_vars(&mut free);
            let mut map = vec![];
            for v in free {
                let x = fresh("x", v.ty())?;
                map.push((v, crate::derive::select(&x, &Term::constant("T", Type::bool())?)?));
            }
            let witness = if map.is_empty() { th.clone() } else { Thm::inst(&map, th)? };
            let (a, b) = define_type(&name, &absn, &repn, &witness)?;
            DEFS.with(|d| d.borrow_mut().extend([a.clone(), b.clone()]));
            return Ok((pred, a, b));
        };
        self.bridged.insert(format!("type {} as {} by {}", unescape(n), self.map.types.get(n).map(|t| t.to_string()).unwrap_or_default(), by.join(" ")));
        let get = |s: &Script, name: &str| s.ctx.thms.get(name).cloned().ok_or_else(|| format!("unknown theorem {name}"));
        let (a, b) = (get(self.s, &by[0])?, get(self.s, &by[1])?);
        let mut theirs = BTreeSet::new();
        pred.type_vars(&mut theirs);
        let mut ours = BTreeSet::new();
        a.concl().type_vars(&mut ours);
        if ours.len() != theirs.len() {
            return Err(format!("type {} has another number of parameters", unescape(n)));
        }
        let tymap: Vec<(Name, Type)> = ours.into_iter().zip(theirs.iter().map(|t| Type::Var(t.clone()))).collect();
        let (a, b) = (Thm::inst_type(&tymap, &a)?, Thm::inst_type(&tymap, &b)?);
        let at = |th: &Thm, x: &str| -> Res<Thm> {
            let (v, _) = open_quant("!", th.concl()).ok_or("expected a universal type definition theorem")?;
            spec(&Term::var(x, v.ty().clone())?, th)
        };
        let (a, mut b) = (at(&a, "a")?, at(&b, "r")?);
        if let Some(bridge) = by.get(2) {
            let (l, _) = b.concl().dest_eq().ok_or("typedef")?;
            let Kind::App(q, r) = l.kind() else { return Err("typedef".into()) };
            let target = Term::eq(q, &pred)?;
            let br = get(self.s, bridge)?;
            let br = instantiate(&br, &target)?.ok_or_else(|| format!("the bridge {bridge} does not state {}", crate::syntax::show(&target)))?;
            b = Thm::trans(&sym(&crate::derive::ap_thm(&br, r)?)?, &b)?;
        }
        let (absc, repc) = (self.constant(abs)?, self.constant(rep)?);
        let (Con::Ours(absc), Con::Ours(repc)) = (absc, repc) else { return Err("bad type definition constants".into()) };
        let named = |t: &Term, c: &str| matches!(t.kind(), Kind::Const(x) if **x == *c);
        let shape = match a.concl().dest_eq().map(|(l, _)| l.kind()) {
            Some(Kind::App(f, x)) => named(f, &absc) && matches!(x.kind(), Kind::App(g, _) if named(g, &repc)),
            _ => false,
        };
        if !shape {
            return Err(format!("the type definition theorems of {} do not use {absc} and {repc}", unescape(n)));
        }
        match b.concl().dest_eq() {
            Some((l, _)) if matches!(l.kind(), Kind::App(p, _) if *p == pred) => Ok((pred, a, b)),
            _ => Err(format!("the type definition of {} has another predicate: {}", unescape(n), crate::syntax::show(&pred))),
        }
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
            "truth" => self.push_thm(truth()?),
            "conj" => {
                let (b, a) = (self.thm()?, self.thm()?);
                self.push_thm(conj(&a, &b)?);
            }
            "conjunct1" => {
                let a = self.thm()?;
                self.push_thm(conjunct1(&a)?);
            }
            "conjunct2" => {
                let a = self.thm()?;
                self.push_thm(conjunct2(&a)?);
            }
            "mp" => {
                let (b, a) = (self.thm()?, self.thm()?);
                self.push_thm(mp(&a, &b)?);
            }
            "disch" => {
                let (a, t) = (self.thm()?, self.term()?);
                self.push_thm(disch(&t, &a)?);
            }
            "spec" => {
                let (a, t) = (self.thm()?, self.term()?);
                let f = crate::derive::dest_unary("!", a.concl()).ok_or("spec: expected a universal statement")?;
                let th = spec(&t, &a)?;
                let th = match f.kind() {
                    Kind::Abs(..) => Thm::eq_mp(&sym(&Thm::beta(&Term::app(&f, &t)?)?)?, &th)?,
                    _ => th,
                };
                self.push_thm(th);
            }
            "gen" => {
                let (a, x) = (self.thm()?, self.var()?);
                self.push_thm(gen(&x, &a)?);
            }
            "exists" => {
                let (a, t, p) = (self.thm()?, self.term()?, self.term()?);
                let goal = Term::app(&Term::constant("?", Type::fun(p.ty().clone(), Type::bool()))?, &p)?;
                self.push_thm(exists(&goal, &t, &a)?);
            }
            "choose" => {
                let (b, a, v) = (self.thm()?, self.thm()?, self.var()?);
                self.push_thm(choose(&v, &a, &b)?);
            }
            "disj1" => {
                let (a, t) = (self.thm()?, self.term()?);
                self.push_thm(disj1(&a, &t)?);
            }
            "disj2" => {
                let (a, t) = (self.thm()?, self.term()?);
                self.push_thm(disj2(&t, &a)?);
            }
            "disjCases" => {
                let (c, b, a) = (self.thm()?, self.thm()?, self.thm()?);
                self.push_thm(disj_cases(&a, &b, &c)?);
            }
            "typeDef" => {
                let which = self.num()?;
                let th = self.thm()?;
                let (rep, abs, n) = (self.name()?, self.name()?, self.name()?);
                let (pred, a, b) = match self.typedefs.get(&*n) {
                    Some(d) => d.clone(),
                    None => {
                        let d = self.type_def(&n, &abs, &rep, &th)?;
                        self.typedefs.insert(n.to_string(), d.clone());
                        d
                    }
                };
                if !matches!(th.concl().kind(), Kind::App(p, _) if *p == pred) {
                    return Err("another witness for a defined type".into());
                }
                self.push_thm(if which == 0 { a } else { b });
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
                let (c, th) = match self.defined.get(&*n) {
                    Some((d, c, th)) if *d == t => (c.clone(), th.clone()),
                    Some(_) => return Err(format!("{} is defined again with another term", unescape(&n))),
                    None => {
                        let (c, th) = self.define_const(&n, &t)?;
                        self.defined.insert(n.to_string(), (t, c.clone(), th.clone()));
                        (c, th)
                    }
                };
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

fn find_bridge(s: &Script, ours: &str, name: &str) -> Res<Thm> {
    let get = |name: &str| s.ctx.thms.get(name).cloned().ok_or_else(|| format!("unknown bridge theorem {name}"));
    match name {
        "logic" => logic(ours),
        "def" => OURS.with(|o| o.borrow().get(ours).cloned()).ok_or_else(|| format!("the definition of {ours} is not known")),
        _ => match name.strip_prefix("def ") {
            Some(b) => {
                let def = OURS.with(|o| o.borrow().get(ours).cloned()).ok_or_else(|| format!("the definition of {ours} is not known"))?;
                let (c, _) = def.concl().dest_eq().ok_or("bad definition")?;
                mp(&spec(c, &get(b)?)?, &def)
            }
            None => get(name),
        },
    }
}

fn candidates(s: &Script, map: &Map) -> Res<Vec<(String, Thm)>> {
    let eta = eta_axiom()?;
    let f = eta.concl().dest_eq().ok_or("eta")?.1.clone();
    let select = select_axiom()?;
    let mut fv = vec![];
    select.concl().free_vars(&mut fv);
    let (p, x): (Vec<Term>, Vec<Term>) = fv.into_iter().partition(|v| v.ty().dest_fun().is_some());
    let (Some(p), Some(x)) = (p.first(), x.first()) else { return Err("select".into()) };
    let mut out = vec![
        ("axiom eta".to_string(), gen(&f, &eta)?),
        ("axiom select".to_string(), gen(p, &gen(x, &select)?)?),
        ("axiom infinity".to_string(), infinity_axiom()?),
    ];
    for (raw, (c, bridge)) in &map.consts {
        if let (Con::Ours(c), Some(b)) = (c, bridge) {
            let th = find_bridge(s, c, b).map_err(|e| format!("{raw}: {e}"))?;
            out.push((format!("bridge {b}"), th));
        }
    }
    for name in &map.uses {
        out.push((format!("theorem {name}"), s.ctx.thms.get(name).cloned().ok_or_else(|| format!("unknown theorem {name}"))?));
    }
    let mut imported: Vec<(&String, &Thm)> = s.ctx.thms.iter().filter(|(n, _)| n.starts_with("hl_")).collect();
    imported.sort_by(|a, b| a.0.cmp(b.0));
    out.extend(imported.into_iter().map(|(n, th)| (format!("theorem {n}"), th.clone())));
    DEFS.with(|d| out.extend(d.borrow().iter().map(|th| ("an earlier imported definition".to_string(), th.clone()))));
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

fn line(r: &mut Replay, line: &str) -> Res<()> {
    if line.is_empty() || line.starts_with('#') {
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
    }
}

fn articles(art: &str) -> Res<Vec<(String, String)>> {
    if !art.ends_with(".list") {
        return Ok(vec![(art.to_string(), art.to_string())]);
    }
    let text = std::fs::read_to_string(art).map_err(|e| format!("{art}: {e}"))?;
    let dir = std::path::Path::new(art).parent().unwrap_or(std::path::Path::new("."));
    let mut out = vec![];
    for l in text.lines().filter(|l| !l.trim().is_empty()) {
        let mut words = l.split_whitespace();
        let file = words.next().unwrap_or_default();
        let label = words.next().unwrap_or(file);
        out.push((dir.join(file).to_string_lossy().to_string(), label.to_string()));
    }
    Ok(out)
}

pub fn import(s: &mut Script, p: &mut Parser) -> Res<()> {
    let art = string(p)?;
    p.need("with")?;
    let mapping = string(p)?;
    p.need(";")?;
    let map = std::fs::read_to_string(&mapping).map_err(|e| format!("{mapping}: {e}"))?;
    let map = read_map(&map).map_err(|e| format!("{mapping}: {e}"))?;
    let start = std::time::Instant::now();
    let images = map.consts.values().filter_map(|(c, _)| match c { Con::Image(t) => Some(t.clone()), _ => None }).collect();
    let candidates = candidates(s, &map)?;
    let mut r = Replay {
        s,
        map,
        stack: vec![],
        dict: vec![],
        pending: None,
        images,
        candidates,
        assumed: BTreeSet::new(),
        bridged: BTreeSet::new(),
        known: HashMap::new(),
        typedefs: HashMap::new(),
        defined: HashMap::new(),
        refused: vec![],
        closed: 0,
        steps: 0,
        saved: 0,
    };
    let files = articles(&art)?;
    let many = files.len() > 1;
    let mut all = BTreeSet::new();
    for (path, label) in &files {
        let (t0, s0, n0, f0) = (std::time::Instant::now(), r.steps, r.saved, r.refused.len());
        let file = std::fs::File::open(path).map_err(|e| format!("{path}: {e}"))?;
        let mut input = std::io::BufReader::with_capacity(1 << 20, file);
        let mut buf = String::new();
        let mut n = 0usize;
        loop {
            buf.clear();
            if input.read_line(&mut buf).map_err(|e| format!("{path}: {e}"))? == 0 {
                break;
            }
            n += 1;
            let l = buf.trim_end();
            line(&mut r, l).map_err(|e| format!("{path}: line {n}: {l}: {e}"))?;
        }
        let assumed = std::mem::take(&mut r.assumed);
        if many {
            let secs = t0.elapsed().as_secs_f64();
            let shown = match assumed.is_empty() { true => "none".to_string(), false => assumed.iter().cloned().collect::<Vec<_>>().join(", ") };
            println!("import {label}: {} inferences, {} theorems, {} refused, {secs:.2} s, assumes: {shown}", r.steps - s0, r.saved - n0, r.refused.len() - f0);
            if let Some(bad) = assumed.iter().find(|a| !a.starts_with("axiom ")) {
                return Err(format!("{path}: an assumption that is not one of the three axioms: {bad}"));
            }
        }
        all.extend(assumed);
    }
    for why in &r.refused {
        println!("refused {why}");
    }
    let secs = start.elapsed().as_secs_f64();
    println!("import {art}: assumes {}", all.iter().cloned().collect::<Vec<_>>().join(", "));
    for b in &r.bridged {
        println!("import {art}: bridged {b}");
    }
    if r.closed > 0 {
        println!("import {art}: {} theorems with free variables were closed by their universal closure", r.closed);
    }
    println!("import {art}: {} inferences, {} theorems, {:.3} s, {:.0} inferences per second", r.steps, r.saved, secs, r.steps as f64 / secs.max(1e-9));
    Ok(())
}
