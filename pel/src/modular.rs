use crate::lower::{
    fixed, function, join, limit, may_return, must_return, no, number, signature, slice, spec,
    spec_fn, test, Lower, Place, Signature,
};
use crate::syntax::{Expr, ExprKind, FnDef, Item, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;

fn kind(f: &FnDef) -> Res<&str> {
    match &f.result {
        Some((_, Type::Name(t, None))) if t == "bool" || limit(t).is_some() => Ok(t),
        _ => no(f.line, "the result type"),
    }
}

pub(crate) fn post(f: &FnDef, args: &str, value: &str) -> Res<String> {
    let name = format!("pel_{}_ensures {args}", f.name);
    Ok(match kind(f)? {
        "bool" => format!("{name} ({value} = 1) /\\ ({value} = 0 \\/ {value} = 1)"),
        "usize" => format!("{name} {value}"),
        t => format!("{name} {value} /\\ {value} < {}", limit(t).unwrap_or("0")),
    })
}

pub(crate) fn declared(items: &[Item]) -> Res<&FnDef> {
    let mut found = items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f) } else { None });
    match (found.next(), found.next()) {
        (Some(f), None) if f.body.is_none() && !f.ghost && f.measure.is_none() => Ok(f),
        _ => Err("an interface needs exactly one trust fn, without a body".into()),
    }
}

fn spec_names(items: &[Item]) -> Vec<&str> {
    items
        .iter()
        .filter_map(|i| if let Item::Spec(d) = i { d.measure.is_none().then_some(d.name.as_str()) } else { None })
        .collect()
}

pub(crate) fn unfolds(sets: &[&[Item]]) -> String {
    let mut names: Vec<&str> = vec![];
    for name in sets.iter().flat_map(|s| spec_names(s)) {
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names.iter().map(|n| format!("spec_{n}_def, ")).collect()
}

pub(crate) fn clear(sets: &[&[Item]]) -> String {
    let mut names: Vec<&str> = vec![];
    for item in sets.iter().flat_map(|s| s.iter()) {
        if let Item::Spec(d) = item {
            if d.measure.is_none() && !d.opaque && !names.contains(&d.name.as_str()) {
                names.push(&d.name);
            }
        }
    }
    names.iter().map(|n| format!("spec_{n}_def, ")).collect()
}

fn checked(f: &FnDef) -> Res<Signature> {
    signature(f)
}

pub(crate) fn mutable(f: &FnDef, g: &Signature) -> Option<(usize, String)> {
    f.params.iter().find_map(|(x, _)| match &g.before[x] {
        Place::Unique(n, _) => Some((*n, x.clone())),
        _ => None,
    })
}

pub(crate) fn perms_of(g: &Signature) -> String {
    let unique = g.unique.iter().fold("(\\y. Dead)".to_string(), |p, n| format!("(UPDATE {p} {n} Unique)"));
    g.shared.iter().fold(unique, |p, n| format!("(UPDATE {p} {n} Shared)"))
}

fn no_unique(g: &Signature) -> String {
    g.shared.iter().fold("intro1; simp".to_string(), |p, _| format!("apply no_unique_add; {p}"))
}

pub(crate) fn given(f: &FnDef, g: &Signature) -> (Vec<String>, Vec<String>, Vec<String>) {
    let (mut names, mut facts, mut actual) = (vec![], vec![], vec![]);
    for (x, ty) in &f.params {
        match (&g.before[x], ty) {
            (Place::Slice(n, _) | Place::Unique(n, _), _) => {
                names.push(format!("v_{x}"));
                facts.push(format!("reads U h (r {n}) (r {}) v_{x}", n + 1));
                if matches!(g.before[x], Place::Unique(..)) {
                    facts.push(format!("(!i. i < r {} ==> V (r {n} + i))", n + 1));
                }
                actual.push(format!("(r {}) v_{x}", n + 1));
            }
            (Place::Param(n), Type::Name(t, _)) => {
                if let Some(bound) = limit(t).filter(|b| *b != "WORD") {
                    facts.push(format!("r {n} < {bound}"));
                }
                actual.push(format!("(r {n})"));
            }
            _ => {}
        }
    }
    if let Some(u) = g.unique.first() {
        for n in &g.shared {
            facts.push(format!(
                "(!i j. i < r {} ==> j < r {} ==> ~(r {u} + i = r {n} + j))",
                u + 1,
                n + 1
            ));
        }
    }
    (names, facts, actual)
}

pub fn interface(items: &[Item], known: &[Item]) -> Res<String> {
    if !items.iter().any(|i| matches!(i, Item::Fn(_))) {
        return private(items, &[known]);
    }
    let f = declared(items)?;
    let g = checked(f)?;
    let name = format!("pel_{}", f.name);
    let mut out = private(items, &[known])?;
    let mut after = g.after.clone();
    let result = f.result.as_ref().map(|(x, _)| x.clone()).unwrap_or_default();
    if after.insert(result.clone(), Place::Logic).is_some() {
        return no(f.line, "the result name");
    }
    let clauses = |list: &[Expr], scope| -> Res<String> {
        let parts: Res<Vec<_>> = list.iter().map(|e| spec(e, scope, false)).collect();
        Ok(join(&parts?, "/\\", "T"))
    };
    let (requires, ensures) = (clauses(&f.requires, &g.before)?, clauses(&f.ensures, &after)?);
    let (args, list) = (g.args.join(" "), &g.list);
    let ty = if kind(f)? == "bool" { "bool" } else { "num" };
    let (names, facts, actual) = given(f, &g);
    let binder = mutable(f, &g).map(|(_, x)| format!(" (w_{x}:num -> num)")).unwrap_or_default();
    let perms = perms_of(&g);
    out += &format!("define {name}_requires{list} =\n  {requires};\n\n");
    out += &format!("define {name}_ensures{list}{binder} (v_{result}:{ty}) =\n  {ensures};\n\n");
    out += &format!("define {name}_writes = \\r p. owned {perms} (lens r) r p;\n\n");
    let (qpost, then) = match mutable(f, &g) {
        Some((n, _)) => {
            if n + 1 < 7 {
                let only = g.shared.iter().fold("apply only_one".to_string(), |p, _| format!("apply only_add; {p}"));
                out += &format!(
                    "theorem {name}_writes_low: !r1 r2 q. (!j. j < 7 ==> r1 j = r2 j) /\\ {name}_writes r1 q ==> {name}_writes r2 q\n\
                     proof\n  intro1; intro1; intro1; intro\n  \
                     have ag \"!j. j < 7 ==> (r1:num -> num) j = r2 j\" {{ assumption }}\n  \
                     have w \"{name}_writes r1 q\" {{ assumption }}\n  \
                     unfold_at w [{name}_writes_def, owned_def]\n  \
                     have only \"!y. {perms} y = Unique ==> y = {n}\" {{ {only} }}\n  \
                     have xu \"x = {n}\" {{ apply only; assumption }}\n  \
                     have e0 \"(r1:num -> num) {n} = r2 {n}\" {{ apply ag; simp }}\n  \
                     have e1 \"(r1:num -> num) {m} = r2 {m}\" {{ apply ag; simp }}\n  \
                     have il \"i < (r2:num -> num) {m}\" {{ have t \"i < lens r1 x\" {{ assumption }}; simp_at t [lens_def, xu]; assumption }}\n  \
                     have qe \"q = (r1:num -> num) x + i\" {{ assumption }}\n  \
                     unfold [{name}_writes_def, owned_def]; exists \"x\" \"i\"; conjs\n  \
                     {{ assumption }}\n  {{ unfold [lens_def]; rewrite [xu]; simp; assumption }}\n  \
                     {{ rewrite [qe, xu, e0] }}\nqed\n\n",
                    m = n + 1
                );
            }
            out += &format!(
                "define {name}_call{list} (Q:num -> (num -> num) -> bool) =\n  \
                 contract2 ({name}_requires {args}) (\\w v. {}) Q;\n\n",
                post(f, &format!("{args} w"), "v")?
            );
            (
                format!("(\\v w. !h1. (!i. i < r {} ==> h1 (r {n} + i) = w i) ==> Q v h1)", n + 1),
                String::new(),
            )
        }
        None => {
            out += &format!(
                "define {name}_call{list} (Q:num -> bool) =\n  contract ({name}_requires {args}) (\\v. {}) Q;\n\n",
                post(f, &args, "v")?
            );
            (
                "(\\v. !h1. Q v h1)".to_string(),
                format!(
                    "theorem {name}_reads_only: !r q. ~{name}_writes r q\nproof\n  \
                     intro1; intro1; unfold [{name}_writes_def]; apply owned_none; {}\nqed\n\n",
                    no_unique(&g)
                ),
            )
        }
    };
    out += &format!(
        "define {name}_spec (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (Q:num -> (num -> num) -> bool) =\n  \
         ?{}. {} /\\\n    {name}_call {} {qpost};\n\n",
        names.join(" "),
        facts.join(" /\\ "),
        actual.join(" ")
    );
    let witnesses: Vec<String> = names.iter().map(|n| format!("\"{n}\"")).collect();
    out += &format!(
        "theorem {name}_spec_grows: grows {name}_spec\nproof\n  unfold [grows_def]; intro\n  \
         have t \"{name}_spec U V r h Q\" {{ assumption }}; unfold_at t [{name}_spec_def]\n  \
         unfold [{name}_spec_def]\n  exists {}\n  \
         conjs >> {{ assumption | {{ apply reads_grow \"U\" >> assumption }} | {{ intro1; intro; auto }} }}\nqed\n\n",
        witnesses.join(" ")
    );
    out += &then;
    Ok(out)
}

struct Opening {
    script: String,
    start: String,
    contents: String,
    views: String,
    actual: String,
}

fn opening(f: &FnDef, g: &Signature) -> Res<Opening> {
    let name = format!("pel_{}", f.name);
    let (_, _, actual) = given(f, g);
    let actual = actual.join(" ");
    let qt = "(Q:num -> (num -> num) -> bool)";
    let fact = match mutable(f, g) {
        Some((n, _)) => format!(
            "!w v. {} ==> (!h1. (!i. i < r {} ==> h1 (r {n} + i) = w i) ==> {qt} v h1)",
            post(f, &format!("{actual} w"), "v")?,
            n + 1
        ),
        None => format!("!v. {} ==> (!h1. {qt} v h1)", post(f, &actual, "v")?),
    };
    let mut script = format!(
        "    intro1; intro1; intro1; intro1; intro1; intro1\n    \
         have fn \"fine r h\" {{ assumption }}\n    unfold_at fn [fine_def]\n    \
         have words \"!y. (r:num -> num) y < WORD\" {{ assumption }}\n    \
         have bytes \"!q. (h:num -> num) q < 256\" {{ assumption }}\n    \
         have open \"{name}_spec U V r h Q\" {{ assumption }}\n    \
         unfold_at open [{name}_spec_def, {name}_call_def, contract_def, contract2_def]\n    \
         have post \"{fact}\" {{ assumption }}\n"
    );
    let (mut start, mut contents) = (Vec::new(), "(\\x i. 0)".to_string());
    let (mut perms, mut views) = ("(\\y. Dead)".to_string(), "apply views_none".to_string());
    let mut none = "intro1; simp".to_string();
    let mut only = "apply only_one".to_string();
    let unique_first = f.params.iter().filter(|(x, _)| matches!(g.before[x], Place::Unique(..)));
    let rest = f.params.iter().filter(|(x, _)| !matches!(g.before[x], Place::Unique(..)));
    let owner = g.unique.first().copied();
    for (x, _) in unique_first.chain(rest) {
        match &g.before[x] {
            Place::Slice(n, _) | Place::Unique(n, _) => {
                let m = n + 1;
                script += &format!(
                    "    have \"r {m} < WORD\" {{ apply words }}\n    \
                     have \"!i. i < r {m} ==> v_{x} i < 256\"\n      \
                     {{ intro\n        have rd \"reads U h (r {n}) (r {m}) v_{x}\" {{ assumption }}\n        \
                     unfold_at rd [reads_def]\n        \
                     have each \"!i. i < r {m} ==> (U:num -> bool) (r {n} + i) /\\ h (r {n} + i) = v_{x} i\" {{ assumption }}\n        \
                     use each \"i\"\n        have eq \"h (r {n} + i) = (v_{x}:num -> num) i\" {{ assumption }}\n        \
                     note b bytes \"r {n} + i\"; unfold_at b [eq]; assumption }}\n"
                );
                if matches!(g.before[x], Place::Unique(..)) {
                    views = format!(
                        "apply views_unique \"U\" \"V\" \"r\" \"lens r\" \"h\" \"{contents}\" \"{n}\" \"r {m}\" \"v_{x}\"\n      \
                         {{ simp [lens_def] }}\n      {{ assumption }}\n      {{ assumption }}"
                    );
                    perms = format!("(UPDATE {perms} {n} Unique)");
                } else if let Some(u) = owner {
                    views = format!(
                        "apply views_add_shared \"U\" \"V\" \"r\" \"lens r\" \"h\" \"{perms}\" \"{contents}\" \"{n}\" \"r {m}\" \"v_{x}\" \"{u}\"\n      \
                         {{ {views} }}\n      {{ {only} }}\n      {{ simp [lens_def] }}\n      {{ assumption }}\n      \
                         {{ simp [lens_def]; assumption }}"
                    );
                    only = format!("apply only_add; {only}");
                    perms = format!("(UPDATE {perms} {n} Shared)");
                } else {
                    views = format!(
                        "apply views_add \"U\" \"V\" \"r\" \"lens r\" \"h\" \"{perms}\" \"{contents}\" \"{n}\" \"r {m}\" \"v_{x}\"\n      \
                         {{ {views} }}\n      {{ simp [lens_def] }}\n      {{ assumption }}\n      {{ {none} }}"
                    );
                    none = format!("apply no_unique_add; {none}");
                    perms = format!("(UPDATE {perms} {n} Shared)");
                }
                contents = format!("(UPDATE {contents} {n} v_{x})");
            }
            Place::Param(n) => {
                script += &format!("    have \"r {n} < WORD\" {{ apply words }}\n");
            }
            _ => {}
        }
    }
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(n, _) | Place::Unique(n, _) => start.extend([format!("l {n} = r {}", n + 1), format!("a {n} = v_{x}")]),
            Place::Param(n) => start.push(format!("s {n} = r {n}")),
            _ => {}
        }
    }
    Ok(Opening { script, start: start.join(" /\\ "), contents, views, actual })
}

fn weaken(f: &FnDef, g: &Signature, actual: &str, reg: &str, d: &str, leaf: bool) -> Res<String> {
    let perms = perms_of(g);
    let lead = match (mutable(f, g), leaf) {
        (Some((n, _)), true) => format!(
            "have hv \"!g. (!i. i < r {m} ==> g i = a {n} i) ==> {}\" {{ assumption }}\n      \
             have e1 \"{}\" {{ apply hv; intro; simp }}\n      ",
            post(f, &format!("{actual} g"), &format!("({reg})"))?,
            post(f, &format!("{actual} (a {n})"), &format!("({reg})"))?,
            m = n + 1
        ),
        _ => String::new(),
    };
    Ok(match mutable(f, g) {
        Some((n, _)) => format!(
            "{{ {lead}note pv post \"{d} {n}\" \"{reg}\"\n      \
             have all \"!h1. (!i. i < r {m} ==> h1 (r {n} + i) = {d} {n} i) ==> (Q:num -> (num -> num) -> bool) ({reg}) h1\" {{ apply pv; assumption }}\n      \
             apply all; apply matches_one \"{perms}\" \"{n}\" \"{m}\" \"r\" \"{d}\" \"h1\" {{ simp }} {{ simp [UPDATE_def] }} {{ assumption }} }}",
            m = n + 1
        ),
        None => format!(
            "{{ note pv post \"{reg}\"\n      \
             have all \"!h1. (Q:num -> (num -> num) -> bool) ({reg}) h1\" {{ apply pv; assumption }}\n      \
             apply all }}"
        ),
    })
}

pub(crate) fn leaf_contract(f: &FnDef, g: &Signature, perms: &str, reg: usize) -> Res<String> {
    let name = format!("pel_{}", f.name);
    let o = opening(f, g)?;
    let com = format!("({name}_com {})", o.actual);
    let start = format!("(\\s l a. {})", o.start);
    let verified = match mutable(f, g) {
        Some((n, _)) => format!(
            "(!g. (!i. i < r {} ==> g i = a {n} i) ==> {})",
            n + 1,
            post(f, &format!("{} g", o.actual), &format!("(s {reg})"))?
        ),
        None => post(f, &o.actual, &format!("(s {reg})"))?,
    };
    let weak = weaken(f, g, &o.actual, &format!("s {reg}"), "a", true)?;
    Ok(format!(
        "theorem {name}_bytes: blen {name}_machine = {name}_size\n\
         proof simp [{name}_machine_def, {name}_size_def] qed\n\n\
         theorem {name}_contract: !f q n. installed {name}_code f q /\\ q + {name}_size < WORD ==>\n  \
         meets f q n {name}_writes {name}_spec\nproof\n  intro; unfold [{name}_writes_def]\n  \
         apply leaf_meets \"f\" \"q\" \"n\" \"{name}_code\" \"{perms}\" \"{name}_slices\" \"{reg}\"\n  \
         {{ apply {name}_layout }}\n  {{ simp [{name}_scalars] }}\n  {{ assumption }}\n  \
         {{ rewrite [{name}_sized]; assumption }}\n  {{\n{}    \
         exists \"{com}\" \"{start}\" \"{}\"\n    \
         split {{ apply {name}_compiled }}\n    {{ split {{ apply {name}_checked }}\n    \
         {{ split {{ apply {name}_fits }}\n    \
         {{ split\n    {{ apply total_weak \"{start}\" \"{com}\" \"\\s l a. {verified}\"\n      \
         {{ apply soundness; apply {name}_verified >> assumption }}\n      \
         {{ intro1; intro1; intro1; intro1; intro1; intro\n      {weak} }} }}\n    \
         {{ split\n    {{ conjs >> simp [lens_def, UPDATE_def] }}\n    {{ {} }} }} }} }} }} }}\nqed",
        o.script,
        o.contents,
        o.views
    ))
}

fn implementation<'a>(face: &FnDef, items: &'a [Item]) -> Res<&'a FnDef> {
    let found = items.iter().find_map(|item| match item {
        Item::Fn(f) if f.name == face.name && f.body.is_some() => Some(f),
        _ => None,
    });
    let f = found.ok_or_else(|| format!("there is no body for {}", face.name))?;
    match f.params == face.params && f.result == face.result && f.public {
        true => Ok(f),
        false => Err(format!("line {}: {} does not have the type in its interface", f.line, f.name)),
    }
}

fn private(items: &[Item], known: &[&[Item]]) -> Res<String> {
    let mut seen: HashMap<&str, String> = HashMap::new();
    let mut out = String::new();
    let sets = known.iter().copied().map(|k| (k, true)).chain([(items, false)]);
    for (set, old) in sets {
        for item in set {
            match item {
                Item::Spec(d) => {
                    let text = spec_fn(d)?;
                    match seen.get(d.name.as_str()) {
                        Some(first) if *first != text => {
                            return no(d.line, &format!("a second meaning for {}", d.name));
                        }
                        Some(_) => {}
                        None => {
                            if !old {
                                out += &text;
                            }
                            seen.insert(&d.name, text);
                        }
                    }
                }
                Item::Import(line, ..) => return no(*line, "an import"),
                _ => {}
            }
        }
    }
    Ok(out)
}

pub fn leaf(face: &[Item], items: &[Item], known: &[Item]) -> Res<String> {
    let f = declared(face)?;
    checked(f)?;
    let body = implementation(f, items)?.body.clone();
    let whole = FnDef { body, ..f.clone() };
    Ok(private(items, &[known, face])? + &function(items, &whole, &unfolds(&[known, face, items]), true)?)
}

#[derive(Clone, Debug)]
pub(crate) struct CallSite {
    pub(crate) callee: String,
    pub(crate) k: usize,
    pub(crate) n: usize,
    pub(crate) slices: Vec<(usize, usize)>,
    pub(crate) unique: Option<(usize, usize)>,
    pub(crate) drops: String,
}

#[derive(Clone, Debug)]
pub(crate) enum Event {
    Assert,
    Call,
    Return,
    Branch(String),
    Join,
    Other,
}

thread_local! {
    static SITES: std::cell::RefCell<Vec<CallSite>> = const { std::cell::RefCell::new(vec![]) };
    static EVENTS: std::cell::RefCell<Vec<Event>> = const { std::cell::RefCell::new(vec![]) };
}

fn event(e: Event) {
    EVENTS.with(|n| n.borrow_mut().push(e));
}

pub(crate) fn take_events() -> Vec<Event> {
    EVENTS.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

pub(crate) fn take_sites() -> Vec<CallSite> {
    SITES.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

struct Site {
    callee: String,
    writes: String,
    call: String,
    unique: Option<(usize, usize)>,
    pick: Option<(usize, usize)>,
    z: String,
    map: String,
    slices: Vec<(usize, usize)>,
    numbers: Vec<(usize, usize)>,
    drops: String,
}

struct Outer<'a> {
    lower: Lower<'a>,
    imports: Vec<(&'a FnDef, Signature)>,
    sites: Vec<Site>,
    exit: String,
}

fn loop_returns(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::While(_, _, _, b) => calls(b) && b.iter().any(may_return) || loop_returns(b),
        StmtKind::If(_, a, b) => loop_returns(a) || loop_returns(b),
        _ => false,
    })
}

impl Outer<'_> {
    fn invoke(&mut self, e: &Expr, args: &[Expr], to: usize) -> Res<String> {
        let ExprKind::Call(called, _) = &e.kind else { return no(e.line, "this call") };
        let Some(k) = self.imports.iter().position(|(f, _)| f.name == *called) else {
            return no(e.line, &format!("a call to {called}"));
        };
        let (import, theirs) = (self.imports[k].0, &self.imports[k].1);
        let many = self.imports.len() > 1;
        if many && theirs.next > 7 {
            return no(e.line, "a library function with more than 7 argument registers");
        }
        let mut site = Site {
            callee: format!("pel_{}_spec", import.name),
            writes: format!("pel_{}_writes", import.name),
            call: String::new(),
            unique: None,
            pick: many.then_some((k, self.lower.result)),
            z: String::new(),
            map: "(\\j. 0)".into(),
            slices: vec![],
            numbers: vec![],
            drops: String::new(),
        };
        let (mut values, mut bounds, mut before) = (vec![], vec![], vec![]);
        let free = self.lower.next;
        if args.len() != import.params.len() {
            return no(e.line, "this call");
        }
        for ((x, ty), arg) in import.params.iter().zip(args) {
            match &theirs.before[x] {
                Place::Slice(j, _) | Place::Unique(j, _) => {
                    let from = slice(arg, &self.lower.scope)?.slot;
                    if matches!(theirs.before[x], Place::Unique(..)) {
                        site.unique = Some((*j, from));
                        let mut inner = format!("(UPDATE (\\y. Dead) {j} Unique)");
                        for n in &theirs.shared {
                            site.drops += &format!("apply owned_drop \"{inner}\" \"{n}\"; ");
                            inner = format!("(UPDATE {inner} {n} Shared)");
                        }
                    }
                    site.slices.push((*j, from));
                    site.map = format!("(UPDATE (UPDATE {} {j} {from}) {} {})", site.map, j + 1, from + 1);
                    values.push(format!("(l {from}) (a {from})"));
                }
                Place::Param(j) => {
                    let text = number(arg, &self.lower.scope)?;
                    let reg = text.strip_prefix("(Var ").and_then(|t| t.strip_suffix(')'));
                    let from = match reg.and_then(|t| t.parse::<usize>().ok()) {
                        Some(from) => from,
                        None => {
                            let tmp = self.lower.fresh(arg.line)?;
                            before.push(format!("(Assign {tmp} {text})"));
                            tmp
                        }
                    };
                    if let Type::Name(t, _) = ty {
                        if let Some(bound) = limit(t).filter(|b| *b != "WORD") {
                            bounds.push(format!("s {from} < {bound} /\\ "));
                        }
                    }
                    site.numbers.push((*j, from));
                    site.map = format!("(UPDATE {} {j} {from})", site.map);
                    values.push(format!("(s {from})"));
                }
                _ => return no(e.line, "this call"),
            }
        }
        if let Some((uj, u)) = site.unique {
            if site.slices.iter().any(|(j, from)| *j != uj && *from == u) {
                return Err(format!("line {}: the same slice is passed as both & and &mut", e.line));
            }
        }
        if many {
            let sel = self.lower.result;
            site.map = format!("(UPDATE {} 7 {sel})", site.map);
            bounds.insert(0, format!("s {sel} = {k} /\\ "));
        }
        let then = match site.unique {
            Some((_, from)) => format!("(\\v w. Q v (UPDATE a {from} w))"),
            None => "(\\v. Q v a)".to_string(),
        };
        site.call = format!("pel_{}_call {} {then}", import.name, values.join(" "));
        site.z = format!("{}{}", bounds.concat(), site.call);
        let mut text = format!("(Invoke (\\s l a Q. {}) {} {to})", site.z, site.map);
        for code in before.iter().rev() {
            text = format!("(Then (Run {code})\n  {text})");
        }
        self.lower.next = free;
        if many {
            text = format!("(Then (Run (Assign {} (Lit {k})))\n  {text})", self.lower.result);
        }
        event(Event::Call);
        SITES.with(|n| {
            n.borrow_mut().push(CallSite {
                callee: import.name.clone(),
                k,
                n: self.imports.len(),
                slices: site.slices.clone(),
                unique: site.unique,
                drops: site.drops.clone(),
            })
        });
        crate::lower::note('c', e.line);
        self.sites.push(site);
        Ok(text)
    }

    fn block(&mut self, body: &[Stmt], known: &[String]) -> Res<String> {
        let Some((first, rest)) = body.split_first() else { return Ok("(Run Skip)".into()) };
        match &first.kind {
            StmtKind::Assert(e) => {
                let fact = crate::lower::assertion(e, &self.lower.scope)?;
                event(Event::Assert);
                crate::lower::note('a', first.line);
                let rest = self.block(rest, known)?;
                return Ok(format!("(Then (Run {fact})\n  {rest})"));
            }
            StmtKind::Let(_, x, _, e) => {
                if let ExprKind::Call(name, args) = &e.kind {
                    let Some(callee) = self.imports.iter().find(|(f, _)| f.name == *name).map(|p| p.0) else {
                        return no(e.line, &format!("a call to {name}"));
                    };
                    if self.lower.scope.contains_key(x) {
                        return no(first.line, "a name that is already in use");
                    }
                    if let [Stmt { kind: StmtKind::Return(Expr { kind: ExprKind::Var(y), .. }), .. }] = rest {
                        if x == y {
                            let to = self.lower.result;
                            let call = self.invoke(e, args, to)?;
                            event(Event::Return);
                            return Ok(match self.lower.done {
                                Some(done) => format!("(Then {call}\n  (Run (Assign {done} (Lit 1))))"),
                                None => call,
                            });
                        }
                    }
                    let to = self.lower.fresh(first.line)?;
                    crate::lower::named(to, x);
                    let call = self.invoke(e, args, to)?;
                    let place = if kind(callee)? == "bool" { Place::Truth(to) } else { Place::Local(to) };
                    self.lower.scope.insert(x.clone(), place);
                    return Ok(format!("(Then {call}\n  {})", self.block(rest, known)?));
                }
            }
            StmtKind::Assign(x, e) if matches!(e.kind, ExprKind::Call(..)) => {
                let ExprKind::Call(name, args) = &e.kind else { return no(e.line, "this call") };
                let Some(callee) = self.imports.iter().find(|(f, _)| f.name == *name).map(|p| p.0) else {
                    return no(e.line, &format!("a call to {name}"));
                };
                let Some(Place::Local(to)) = self.lower.scope.get(x).cloned() else {
                    return no(first.line, "a call result stored in something that is not a local number");
                };
                if kind(callee)? == "bool" {
                    return no(first.line, "a bool call result stored in a number");
                }
                let call = self.invoke(e, args, to)?;
                return Ok(format!("(Then {call}\n  {})", self.block(rest, known)?));
            }
            StmtKind::If(c, yes, other) if must_return(yes) => {
                let cond = test(c, &self.lower.scope)?;
                let mut more = known.to_vec();
                if other.is_empty() && fixed(c, &self.lower.scope) {
                    more.push(format!("~{}", spec(c, &self.lower.scope, false)?));
                }
                let old = self.lower.scope.clone();
                event(Event::Branch(spec(c, &self.lower.scope, false)?));
                let left = self.block(yes, known)?;
                event(Event::Join);
                self.lower.scope = old;
                let tail: Vec<Stmt> = other.iter().chain(rest).cloned().collect();
                return Ok(format!("(Choose {cond}\n  {left}\n  {})", self.block(&tail, &more)?));
            }
            StmtKind::Return(_) => {
                event(Event::Return);
                return Ok(format!("(Run {})", self.lower.stmt(first, known, &[])?));
            }
            StmtKind::While(c, invariants, measure, body) if calls(body) => {
                if body.iter().any(crate::lower::may_break) {
                    return no(first.line, "a break inside a loop that makes calls");
                }
                let returns = self.lower.done.filter(|_| body.iter().any(may_return));
                let mut cond = test(c, &self.lower.scope)?;
                let mut facts = self.lower.frame.clone();
                facts.extend(known.iter().cloned());
                let mut own: Vec<String> = self.lower.done.iter().map(|d| format!("s {d} = 0")).collect();
                for e in invariants {
                    own.push(spec(e, &self.lower.scope, false)?);
                }
                let own = crate::lower::join(&own, "/\\", "T");
                facts.push(match returns {
                    Some(done) => format!("({own} \\/ s {done} = 1 /\\ {})", self.exit),
                    None => own.clone(),
                });
                let mut measure = spec(measure, &self.lower.scope, true)?;
                let mut whole = vec![own.clone()];
                whole.extend(known.iter().cloned());
                crate::lower::note('l', first.line);
                crate::lower::record_loop(crate::lower::join(&whole, "/\\", "T"), measure.clone(), returns.map(|d| (d, self.lower.result)));
                if let Some(done) = returns {
                    cond = format!("(And (Equal (Var {done}) (Lit 0)) {cond})");
                    measure = format!("(if s {done} = 1 then 0 else {measure} + 1)");
                }
                let old = self.lower.scope.clone();
                let inner = self.block(body, known)?;
                self.lower.scope = old;
                let looped = format!(
                    "(Loop {cond}\n  (\\s l a. {})\n  (\\s l a. {measure})\n  {inner})",
                    facts.join(" /\\\n    ")
                );
                let tail = self.block(rest, known)?;
                return Ok(match returns {
                    Some(done) => format!("(Then {looped}\n  (Choose (Equal (Var {done}) (Lit 0)) {tail} (Run Skip)))"),
                    None => format!("(Then {looped}\n  {tail})"),
                });
            }
            _ => {}
        }
        if may_return(first) {
            return no(first.line, "a return here in a function that makes calls");
        }
        event(Event::Other);
        let head = self.lower.stmt(first, known, rest)?;
        let tail = self.block(rest, known)?;
        Ok(match head.is_empty() {
            true => tail,
            false => format!("(Then (Run {head})\n  {tail})"),
        })
    }
}

fn calls(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Let(_, _, _, e) => matches!(e.kind, ExprKind::Call(..)),
        StmtKind::If(_, a, b) => calls(a) || calls(b),
        StmtKind::While(_, _, _, b) => calls(b),
        _ => false,
    })
}

pub fn caller(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> Res<String> {
    let f = declared(face)?;
    let mut imports = vec![];
    for t in theirs.iter().filter(|t| t.iter().any(|i| matches!(i, Item::Fn(_)))) {
        let import = declared(t)?;
        if imports.iter().any(|(i, _): &(&FnDef, Signature)| i.name == import.name) {
            return no(import.line, "the same library function twice");
        }
        imports.push((import, checked(import)?));
    }
    if imports.is_empty() {
        return Err("a caller needs at least one library interface".into());
    }
    let g = checked(f)?;
    let body = implementation(f, items)?.body.clone().unwrap_or_default();
    let name = format!("pel_{}", f.name);
    let specs: Vec<String> = imports.iter().map(|(i, _)| format!("pel_{}_spec", i.name)).collect();
    let other = specs.iter().rev().skip(1).fold(specs[specs.len() - 1].clone(), |rest, z| format!("(pick {z} {rest})"));
    let writes: Vec<String> = imports.iter().map(|(i, _)| format!("pel_{}_writes", i.name)).collect();
    let other_m = writes.iter().rev().skip(1).fold(writes[writes.len() - 1].clone(), |rest, z| format!("(pickm {z} {rest})"));
    fn none(list: &[String]) -> String {
        match list {
            [one] => format!("apply {}_reads_only", one.trim_end_matches("_writes")),
            [one, rest @ ..] => format!(
                "apply pickm_none {{ apply {}_reads_only }} {{ intro1; {} }}",
                one.trim_end_matches("_writes"),
                none(rest)
            ),
            [] => String::new(),
        }
    }
    let nothing = none(&writes);
    let writer = imports.iter().any(|(_, t)| !t.unique.is_empty());
    let library: String = imports
        .iter()
        .map(|(i, _)| format!("pel_{0}_call_def, pel_{0}_requires_def, pel_{0}_ensures_def, ", i.name))
        .collect();
    let mut known: Vec<&[Item]> = vec![face];
    known.extend(theirs.iter().map(|t| t.as_slice()));
    let reg = g.next;
    let lower = Lower {
        items: &[],
        depth: 0,
        scope: g.inside.clone(),
        next: reg,
        result: reg,
        done: None,
        truth: kind(f)? == "bool",
        frame: g.frame.clone(),
        post: String::new(),
        quick: String::new(),
        peak: 0,
        stops: vec![],
        nest: 0,
    };
    let exit = match mutable(f, &g) {
        Some((n, _)) => post(f, &format!("{} (a {n})", g.args.join(" ")), &format!("(s {reg})"))?,
        None => post(f, &g.args.join(" "), &format!("(s {reg})"))?,
    };
    let mut outer = Outer { lower, imports, sites: vec![], exit };
    outer.lower.fresh(f.line)?;
    if loop_returns(&body) {
        outer.lower.done = Some(outer.lower.fresh(f.line)?);
    }
    let mut code = outer.block(&body, &[])?;
    if let Some(done) = outer.lower.done {
        code = format!("(Then (Run (Assign {done} (Lit 0)))\n  {code})");
    }
    let leaves: Vec<bool> = code.match_indices('(').filter_map(|(i, _)| {
        let head = &code[i + 1..];
        if head.starts_with("Invoke ") { Some(true) } else { head.starts_with("Run ").then_some(false) }
    }).collect();
    let (used, sites) = (outer.lower.peak.max(outer.lower.next), outer.sites);
    let (args, list) = (g.args.join(" "), &g.list);
    let slices: Vec<String> = g.shared.iter().chain(&g.unique).map(|n| format!("x = {n}")).collect();
    let perms = perms_of(&g);
    let gp = match mutable(f, &g) {
        Some((n, _)) => format!("(!v (d:num -> num -> num). {} ==> Q v d)", post(f, &format!("{args} (d {n})"), "v")?),
        None => format!("(!v d. {} ==> Q v d)", post(f, &args, "v")?),
    };
    let scalars: Vec<String> = g
        .numbers
        .iter()
        .copied()
        .chain(reg..used)
        .map(|n| format!("scalar {name}_slices {n}"))
        .collect();
    let mut out = private(items, &known)?;
    let mut add = |text: String| {
        out += &text;
        out += "\n\n";
    };
    add(format!("define {name}_prog{list} =\n  {code};"));
    let head = format!(
        "!{args} (Q:num -> (num -> num -> num) -> bool) s l a.\n  {name}_requires {args} /\\ {} /\\ {} /\\\n  ",
        g.facts.join(" /\\ "),
        g.start.join(" /\\ ")
    );
    let tail = format!("wpp ({name}_prog {args}) (\\s l d. Q (s {reg}) d) s l a");
    let search = format!(
        "paths [{name}_prog_def, contract_def, contract2_def, cond_twice, below_def, {library}{name}_requires_def, {name}_ensures_def, \
         {}UPDATE_def, WORD_def, cond_bool]",
        clear(&[known.as_slice(), &[items]].concat())
    );
    match mutable(f, &g) {
        Some((n, _)) => {
            let old = format!("(!v w. {} ==> Q v (UPDATE a {n} w))", post(f, &format!("{args} w"), "v")?);
            add(format!(
                "theorem {name}_good0: {head}{old} ==>\n  {tail}\nproof\n  intro\n  have gp \"{old}\" {{ assumption }}\n  \
                 have gp2 \"!v. {} ==> (Q:num -> (num -> num -> num) -> bool) v a\"\n    \
                 {{ intro1; intro\n      \
                 have e \"UPDATE (a:num -> num -> num) {n} (a {n}) = a\" {{ apply update_self }}\n      \
                 have t \"(Q:num -> (num -> num -> num) -> bool) v (UPDATE a {n} (a {n}))\" {{ apply gp; assumption }}\n      \
                 unfold_at t [e]; assumption }}\n  {search}\nqed",
                post(f, &format!("{args} (a {n})"), "v")?
            ));
            add(format!(
                "theorem {name}_good: {head}{gp} ==>\n  {tail}\nproof\n  intro\n  have gp \"{gp}\" {{ assumption }}\n  \
                 apply {name}_good0 >> {{ assumption | {{ intro; \
                 have e \"UPDATE (a:num -> num -> num) {n} w {n} = w\" {{ simp [UPDATE_def] }}; \
                 apply gp; rewrite [e]; assumption }} }}\nqed"
            ));
        }
        None => add(format!("theorem {name}_good: {head}{gp} ==>\n  {tail}\nproof\n  {search}\nqed")),
    }
    add(format!("define {name}_perms = {perms};"));
    add(format!("define {name}_slices x = ({});", slices.join(" \\/ ")));
    add(format!(
        "evaluate {name}_code {name}_compiled = pfunc ({name}_prog {args}) {reg}\n  \
         [pfunc_def, {name}_prog_def, call_code_def, save_regs_def, arg_regs_def, back_regs_def, \
         frame_regs_def, UPDATE_def, back_diff, WORD_def];"
    ));
    add(format!(
        "compute {name}_machine = assemble {name}_code [{name}_code_def, split_word_def];"
    ));
    add(format!("evaluate {name}_size {name}_sized = size {name}_code [{name}_code_def];"));
    add(format!(
        "theorem {name}_bytes: blen {name}_machine = {name}_size\n\
         proof simp [{name}_machine_def, {name}_size_def] qed"
    ));
    let decode = crate::lower::DECODE;
    add(format!(
        "theorem {name}_installed: !mem p.\n  aligned p /\\ loaded {name}_machine mem p ==> \
         installed {name}_code (fetch mem) p\nproof\n  unfold [{name}_machine_def, {name}_code_def]\n  \
         repeat {{\n    {decode}\n  }}\n  \
         intro; apply load_nil >> assumption\nqed"
    ));
    add(format!(
        "theorem {name}_scalars: {}\nproof auto [scalar_def, {name}_slices_def] qed",
        scalars.join(" /\\ ")
    ));
    add(format!(
        "theorem {name}_layout: layout {name}_slices\nproof auto [layout_def, {name}_slices_def] qed"
    ));
    add(format!(
        "theorem {name}_live: !x. {name}_slices x ==> ~({perms} x = Dead)\n\
         proof\n  intro1; intro1; unfold_at h1 [{name}_slices_def]\n  \
         {}rewrite [h1] >> simp [UPDATE_def]\nqed",
        if slices.len() > 1 { "cases h1 >> " } else { "" }
    ));
    add(format!(
        "theorem {name}_fits: !{args}. pfits ({name}_prog {args}) {name}_slices\n\
         proof auto [{name}_prog_def, scalar_def, {name}_slices_def, UPDATE_def] qed"
    ));
    add(format!(
        "theorem {name}_checked: !{args}. pcheck ({name}_prog {args}) {perms}\n\
         proof simp [{name}_prog_def, readable_def, UPDATE_def] qed"
    ));
    for (i, site) in sites.iter().enumerate() {
        add(call_lemma(&format!("{name}_site{i}"), &name, &other, &other_m, &writes, writer, &nothing, &perms, site));
    }
    let mut site = 0..;
    let tries: String = leaves
        .iter()
        .map(|call| match call.then(|| site.next()).flatten() {
            Some(i) => format!(
                "\n  {{ intro; apply {name}_site{i} \"U\" \"V\" \"r\" \"s\" \"l\" \"a\" \"b\" >> assumption }}\n  \
                 {{ intro; apply {name}_site{i}_own \"r\" \"s\" \"l\" \"a\" \"b\" \"g\" \"q\" \"Q\" >> assumption }}"
            ),
            None => "\n  { taut }".to_string(),
        })
        .collect();
    add(format!(
        "theorem {name}_linked: !{args}. linked ({name}_prog {args}) {other_m} {other} {name}_slices {perms}\n\
         proof\n  intro; unfold [{name}_prog_def, linked_def]\n  conjs{tries}\nqed"
    ));
    let o = opening(f, &g)?;
    let weak = match mutable(f, &g) {
        Some((n, _)) => format!(
            "intro1; intro1; intro1; unfold [after_def]; intro1; intro1\n      \
             note pv post \"d {n}\" \"v\"\n      \
             have all \"!h1. (!i. i < r {m} ==> h1 (r {n} + i) = d {n} i) ==> (Q:num -> (num -> num) -> bool) v h1\" {{ apply pv; assumption }}\n      \
             apply all; intro\n      \
             apply matches_one \"{perms}\" \"{n}\" \"{m}\" \"r\" \"d\" \"h1\" {{ simp }} {{ simp [UPDATE_def] }} {{ assumption }} {{ assumption }}",
            m = n + 1
        ),
        None => format!(
            "intro1; intro1; intro1; unfold [after_def]; intro1; intro1\n      {}",
            weaken(f, &g, &o.actual, "v", "d", false)?
        ),
    };
    add(format!(
        "theorem {name}_contract: !f q n. (!p. tame (f p)) /\\ installed {name}_code f q /\\\n  \
         q + {name}_size < WORD /\\ meets f (q + {name}_size) n {other_m} {other} ==>\n  \
         meets f q (n + 96) {name}_writes {name}_spec\nproof\n  intro; unfold [{name}_writes_def]\n  \
         apply func_meets \"f\" \"q\" \"n\" \"n + 96\" \"{name}_code\" \"{perms}\" \"{name}_slices\" \"{reg}\" \
         \"{other_m}\" \"{name}_spec\" \"{other}\"\n  \
         {{ simp }}\n  {{ assumption }}\n  {{ apply {name}_layout }}\n  {{ simp [{name}_scalars] }}\n  \
         {{ apply {name}_live }}\n  {{ assumption }}\n  {{ rewrite [{name}_sized]; assumption }}\n  \
         {{ rewrite [{name}_sized]; assumption }}\n  {{\n{}    \
         exists \"({name}_prog {})\" \"{}\"\n    conjs\n    \
         {{ apply {name}_compiled }}\n    {{ apply {name}_checked }}\n    {{ apply {name}_fits }}\n    \
         {{ apply {name}_linked }}\n    \
         {{ apply {name}_good >> assumption | simp [lens_def, UPDATE_def] | {{ {weak} }} }}\n    {{ {} }} }}\nqed",
        o.script, o.actual, o.contents, o.views
    ));
    Ok(out)
}

fn chain(writes: &[String], i: usize) -> String {
    match &writes[i..] {
        [one] => one.clone(),
        _ => format!("(pickm {} {})", writes[i], chain(writes, i + 1)),
    }
}

fn picked(writes: &[String], k: usize, start: &str, agree: &str) -> String {
    let w = &writes[k];
    let mut out = format!("have p0 \"{} {start} q\" {{ assumption }}\n    ", chain(writes, 0));
    let mut cur = start.to_string();
    for i in 0..k {
        let c = k - 1 - i;
        let proof = if i == 0 { format!("have t \"{start} 7 = {k}\" {{ assumption }}; simp [t]") } else { "simp [update_at]".to_string() };
        out += &format!(
            "have k{i} \"{cur} 7 = {c} + 1\" {{ {proof} }}\n    \
             have p{} \"{} (UPDATE {cur} 7 {c}) q\" {{ apply pickm_skip \"{}\" \"{}\" \"{cur}\" \"q\" \"{c}\" >> assumption }}\n    ",
            i + 1,
            chain(writes, i + 1),
            writes[i],
            chain(writes, i + 1)
        );
        cur = format!("(UPDATE {cur} 7 {c})");
    }
    if k + 1 < writes.len() {
        let proof = if k == 0 { format!("assumption") } else { "simp [update_at]".to_string() };
        out += &format!(
            "have z \"{cur} 7 = 0\" {{ {proof} }}\n    \
             have pw \"{w} {cur} q\" {{ apply pickm_stop \"{w}\" \"{}\" \"{cur}\" \"q\" >> assumption }}\n    ",
            chain(writes, k + 1)
        );
    }
    if agree == "none" {
        return out + &format!("note n {}_reads_only \"{cur}\" \"q\"; absurd", w.trim_end_matches("_writes"));
    }
    let extra = if agree.is_empty() { "" } else { ", e" };
    out += &format!(
        "have wg \"{w} g q\" {{ apply {w}_low \"{cur}\" \"g\" \"q\" {{ intro; have ne \"~(7 = j)\" {{ arith }}; {agree}simp [UPDATE_def, ne{}] }} {{ assumption }} }}\n    ",
        extra
    );
    out
}

fn call_lemma(label: &str, name: &str, other: &str, other_m: &str, all_writes: &[String], writer: bool, nothing: &str, perms: &str, site: &Site) -> String {
    let callee = &site.callee;
    let call_def = callee.trim_end_matches("_spec").to_string() + "_call_def";
    let post = format!(
        "(\\v h1. (!q. U q /\\ ~{other_m} g0 q ==> h1 q = h q) ==> ?a1. Q v a1 /\\ matches {perms} l a1 b h1)"
    );
    let (bound, at, goal) = match site.pick {
        Some(_) => ("7", format!("{label}_at"), callee.clone()),
        None => ("8", label.to_string(), other.to_string()),
    };
    let mut pre = String::new();
    let mut rules = vec![];
    let mut move_fact = |out: &mut String, j: usize, from: usize, value: String| {
        *out += &format!(
            "  have m{j} \"g {j} = {value}\"\n    {{ have t \"g {j} = (r:num -> num) ({} {j})\" {{ apply map; simp }}\n      \
             have e \"{} {j} = {from}\" {{ simp [UPDATE_def] }}\n      \
             have v \"r {from} = {value}\" {{ assumption }}\n      rewrite [t, e, v] }}\n",
            site.map, site.map
        );
        rules.push(format!("m{j}"));
    };
    let mut witnesses = vec![];
    for (j, from) in &site.slices {
        pre += &format!(
            "  have \"{name}_slices {from}\" {{ simp [{name}_slices_def] }}\n  \
             have \"readable {perms} {from}\" {{ simp [readable_def, UPDATE_def] }}\n  \
             note c{j} agree_slice \"{name}_slices\" \"r\" \"s\" \"l\" \"b\" \"{from}\"\n  \
             have n{j} \"{from} + 1 = {}\" {{ simp }}\n  unfold_at c{j} [n{j}]\n",
            from + 1
        );
        move_fact(&mut pre, *j, *from, format!("b {from}"));
        move_fact(&mut pre, j + 1, from + 1, format!("l {from}"));
        witnesses.push(format!("\"(a:num -> num -> num) {from}\""));
    }
    for (j, from) in &site.numbers {
        pre += &format!(
            "  have \"scalar {name}_slices {from}\" {{ simp [{name}_scalars] }}\n  \
             note c{j} agree_var \"{name}_slices\" \"r\" \"s\" \"l\" \"b\" \"{from}\"\n"
        );
        move_fact(&mut pre, *j, *from, format!("s {from}"));
    }
    let mut reads = String::new();
    for (_, from) in &site.slices {
        reads += &format!(
            "  have \"reads U h (b {from}) (l {from}) (a {from})\" {{ apply views_reads \"U\" \"V\" \"b\" \"l\" \"h\" \"{perms}\" \"a\" \"{from}\" >> assumption }}\n"
        );
    }
    if let Some((uj, u)) = site.unique {
        for (j, from) in &site.slices {
            if *j != uj {
                reads += &format!(
                    "  have \"!i j. i < l {u} ==> j < l {from} ==> ~(b {u} + i = b {from} + j)\" {{ apply views_apart \"U\" \"V\" \"b\" \"l\" \"h\" \"{perms}\" \"a\" \"{u}\" \"{from}\" >> {{ assumption | simp [readable_def, UPDATE_def] }} }}\n"
                );
            }
        }
    }
    let range = |n: usize, from: usize, lead: String| {
        format!(
            "{lead}have o \"owned (UPDATE (\\y. Dead) {n} Unique) (lens g) g q\" {{ have t \"{w} g q\" {{ assumption }}; unfold_at t [{w}_def]; {}assumption }}\n    \
             note t owned_one \"{n}\" \"g\" \"q\"\n    \
             have u \"g {n} <= q /\\ q < g {n} + g ({n} + 1)\" {{ apply t; assumption }}\n    \
             have e \"{n} + 1 = {}\" {{ simp }}\n    \
             have rg \"b {from} <= q /\\ q < b {from} + l {from}\" {{ simp_at u [e, {}]; split >> arith }}\n    ",
            site.drops,
            n + 1,
            rules.join(", "),
            w = site.writes
        )
    };
    let (writes, finish) = match site.unique {
        Some((n, from)) => (
            format!(
                "  have \"!i. i < l {from} ==> V (b {from} + i)\" {{ apply views_writes \"U\" \"V\" \"b\" \"l\" \"h\" \"{perms}\" \"a\" \"{from}\" >> assumption | simp [UPDATE_def] }}\n"
            ),
            format!(
                "{{ apply site_call_unique \"a\" \"V\" {{ assumption }} {{ assumption }} {{ simp [UPDATE_def] }}\n      \
                 {{ intro1; intro1\n    {}assumption }} }}",
                range(n, from, match site.pick {
                    Some((k, _)) => picked(all_writes, k, "g0", "have e \"(g0:num -> num) j = g j\" { apply ag0; arith }; "),
                    None => String::new(),
                })
            ),
        ),
        None => (String::new(), format!("{{ apply site_call_shared \"a\" \"V\" {{ assumption }} {{ assumption }} {{ {} }} }}", match (site.pick, writer) {
            (Some((k, _)), true) => format!("intro1; intro\n    {}", picked(all_writes, k, "g0", "none")),
            _ => nothing.to_string(),
        })),
    };
    let (more, ag0) = match (site.pick, site.unique) {
        (Some((k, _)), None) if writer => (format!(" /\\ g0 7 = {k}"), ""),
        (Some((k, _)), Some(_)) => (
            format!(" /\\ g0 7 = {k} /\\ (!j. j < 7 ==> g0 j = g j)"),
            "  have ag0 \"!j. j < 7 ==> (g0:num -> num) j = g j\" { assumption }\n",
        ),
        _ => (String::new(), ""),
    };
    let mut out = format!(
        "theorem {at}: !U V r s l a b h Q g g0. agree {name}_slices r s l b /\\ views U V b l h {perms} a /\\\n  \
         ({}){more} /\\ (!j. j < {bound} ==> g j = r ({} j)) ==>\n  {goal} U V g h {post}\nproof\n  intro\n  \
         have map \"!j. j < {bound} ==> g j = (r:num -> num) ({} j)\" {{ assumption }}\n{ag0}{pre}{reads}{writes}  \
         have zc \"{}\" {{ assumption }}\n  unfold_at zc [{call_def}]\n  \
         unfold [{callee}_def, {call_def}]; rewrite [{}]\n  exists {}\n  conjs >> assumption | {finish}\nqed",
        site.z,
        site.map,
        site.map,
        site.call,
        rules.join(", "),
        witnesses.join(" ")
    );
    let g7 = |k: usize, to: usize| {
        format!(
            "have \"scalar {name}_slices {to}\" {{ simp [{name}_scalars] }}\n    \
             note c7 agree_var \"{name}_slices\" \"r\" \"s\" \"l\" \"b\" \"{to}\"\n    \
             have g7 \"g 7 = {k}\"\n    {{ have t \"g 7 = (r:num -> num) ({m} 7)\" {{ apply map; simp }}\n      \
             have e \"{m} 7 = {to}\" {{ simp [UPDATE_def] }}\n      \
             have v \"r {to} = s {to}\" {{ assumption }}\n      have w7 \"s {to} = {k}\" {{ meson }}\n      \
             rewrite [t, e, v, w7] }}\n    ",
            m = site.map
        )
    };
    let own_body = match site.unique {
        Some((n, from)) => format!(
            "  intro\n  have map \"!j. j < 8 ==> g j = (r:num -> num) ({} j)\" {{ assumption }}\n{pre}  \
             have w \"{} g q\" {{ assumption }}\n    {}\
             apply owned_take \"{perms}\" \"l\" \"b\" \"{from}\" \"q\" {{ simp [UPDATE_def] }} {{ arith }} {{ arith }}\n",
            site.map,
            other_m,
            range(n, from, match site.pick {
                Some((k, to)) => g7(k, to) + &picked(all_writes, k, "g", ""),
                None => String::new(),
            })
        ),
        None if writer && site.pick.is_some() => {
            let (k, to) = site.pick.unwrap_or_default();
            format!(
                "  intro\n  have map \"!j. j < 8 ==> g j = (r:num -> num) ({} j)\" {{ assumption }}\n    {}{}\n",
                site.map,
                g7(k, to),
                picked(all_writes, k, "g", "none")
            )
        }
        None => format!(
            "  intro\n  have no \"!q. ~{other_m} g q\" {{ {nothing} }}\n  note n no \"q\"; absurd\n"
        ),
    };
    let own = format!(
        "\n\ntheorem {label}_own: !r s l a b g q Q. agree {name}_slices r s l b /\\ ({}) /\\ (!j. j < 8 ==> g j = r ({} j)) /\\ {other_m} g q ==>\n  \
         owned {perms} l b q\nproof\n{own_body}qed",
        site.z,
        site.map
    );
    if let Some((k, to)) = site.pick {
        out += &format!(
            "\n\ntheorem {label}: !U V r s l a b h Q g. agree {name}_slices r s l b /\\ views U V b l h {perms} a /\\\n  \
             ({}) /\\ (!j. j < 8 ==> g j = r ({} j)) ==>\n  {other} U V g h {}\nproof\n  intro\n  \
             have map \"!j. j < 8 ==> g j = (r:num -> num) ({} j)\" {{ assumption }}\n  \
             have \"scalar {name}_slices {to}\" {{ simp [{name}_scalars] }}\n  \
             note c7 agree_var \"{name}_slices\" \"r\" \"s\" \"l\" \"b\" \"{to}\"\n  \
             have g7 \"g 7 = {k}\"\n    {{ have t \"g 7 = (r:num -> num) ({} 7)\" {{ apply map; simp }}\n      \
             have e \"{} 7 = {to}\" {{ simp [UPDATE_def] }}\n      \
             have v \"r {to} = s {to}\" {{ assumption }}\n      have w \"s {to} = {k}\" {{ assumption }}\n      \
             rewrite [t, e, v, w] }}\n  \
             unfold [pick_def]; rewrite [g7]; simp [update_at]\n  \
             apply {label}_at \"U\" \"V\" \"r\" \"s\" \"l\" \"a\" \"b\" >> assumption | \
             {{ intro; have ne \"~(j = 7)\" {{ arith }}; \
             have e \"g j = (r:num -> num) ({} j)\" {{ apply map; arith }}; simp [UPDATE_def, ne, e] }}\nqed",
            site.z, site.map, post.replace("g0", "g"), site.map, site.map, site.map, site.map
        );
    } else {
        out = out.replace(&format!("theorem {at}: !U V r s l a b h Q g g0."), &format!("theorem {at}: !U V r s l a b h Q g."))
            .replace(" g0 q ==>", " g q ==>");
    }
    out + &own
}

struct Node {
    module: String,
    spec: String,
    kids: Vec<Node>,
}

fn tree_parse(text: &str) -> Res<(Node, &str)> {
    let end = text.find(['(', ',', ')']).unwrap_or(text.len());
    let (head, mut rest) = text.split_at(end);
    let (module, spec) = head.trim().split_once(':').ok_or_else(|| format!("{head} should look like module:interface"))?;
    let mut node = Node { module: module.into(), spec: spec.into(), kids: vec![] };
    if let Some(inner) = rest.strip_prefix('(') {
        rest = inner;
        loop {
            let (kid, after) = tree_parse(rest)?;
            node.kids.push(kid);
            if let Some(next) = after.strip_prefix(',') {
                rest = next;
            } else if let Some(next) = after.strip_prefix(')') {
                rest = next;
                break;
            } else {
                return Err("a ( in the link tree is not closed".into());
            }
        }
    }
    Ok((node, rest))
}

fn tree(parts: &[&str]) -> Res<Node> {
    if let [one] = parts {
        if one.contains('(') {
            let (node, rest) = tree_parse(one)?;
            return match rest.is_empty() {
                true => Ok(node),
                false => Err(format!("unexpected text {rest} in the link tree")),
            };
        }
    }
    let mut nodes: Vec<Node> = vec![];
    for p in parts.iter().rev() {
        let (module, spec) = p.split_once(':').ok_or_else(|| format!("{p} should look like module:interface"))?;
        let kids = nodes.drain(..).collect();
        nodes.push(Node { module: module.into(), spec: spec.into(), kids });
    }
    nodes.pop().ok_or_else(|| "there is nothing to link".into())
}

struct Layout {
    label: String,
    code: String,
    items: Vec<(String, String)>,
    pos: String,
    defs: String,
    proof: String,
    modules: Vec<String>,
    sels: usize,
}

impl Layout {
    fn size(node: &Node) -> String {
        let mut parts = vec![format!("{}_size", node.module)];
        match node.kids.len() {
            0 => {}
            1 => parts.extend(["4".to_string(), Layout::size(&node.kids[0])]),
            n => {
                for (i, k) in node.kids.iter().enumerate() {
                    if i + 1 < n {
                        parts.push("12".into());
                    }
                    parts.push(Layout::size(k));
                }
            }
        }
        parts.join(" + ")
    }

    fn put(&mut self, bytes: String, len: &str) -> String {
        let at = self.pos.clone();
        self.items.push((bytes, at.clone()));
        self.pos = format!("{at} + {len}");
        at
    }

    fn lay(&mut self, node: &Node) -> Res<(String, usize)> {
        let m = node.module.clone();
        if !self.modules.contains(&m) {
            self.modules.push(m.clone());
        }
        let code = self.code.clone();
        let at = self.put(format!("{m}_machine"), &format!("{m}_size"));
        self.proof += &format!(
            "  have \"installed {m}_code {code} ({at})\"\n    \
             {{ apply installed_within {{ apply {m}_installed >> assumption }} {{ arith }} {{ rewrite [{m}_sized]; arith }} }}\n  \
             have \"aligned ({at} + {m}_size)\" {{ note t aligned_size \"{m}_code\" \"{at}\"; unfold_at t [{m}_sized]; assumption }}\n"
        );
        let spec = format!("pel_{}_writes pel_{}_spec", node.spec, node.spec);
        if node.kids.is_empty() {
            self.proof += &format!(
                "  have \"meets {code} ({at}) 0 {spec}\" {{ apply {m}_contract {{ assumption }} {{ arith }} }}\n"
            );
            return Ok(("0".into(), 0));
        }
        let entry = self.pos.clone();
        let mut depth = None;
        let mut chain = vec![];
        if node.kids.len() == 1 {
            let stub = self.put("stub".into(), "4");
            self.proof += &format!(
                "  have \"installed (Cons (Branch 4) Nil) {code} ({stub})\"\n    \
                 {{ apply installed_within {{ apply stub_installed >> assumption }} {{ arith }} {{ rewrite [four]; arith }} }}\n  \
                 have \"aligned ({stub} + 4)\" {{ apply aligned_next; assumption }}\n"
            );
            let kid_at = self.pos.clone();
            let (d, n) = self.lay(&node.kids[0])?;
            let kspec = format!("pel_{0}_writes pel_{0}_spec", node.kids[0].spec);
            self.proof += &format!(
                "  have \"meets {code} ({stub}) ({d}) {kspec}\" {{ apply stub_next {{ assumption }} {{ arith }} {{ assumption }} }}\n"
            );
            let _ = kid_at;
            depth = Some((d, n));
            chain.push(kspec);
        } else {
            let count = node.kids.len();
            let mut sels = vec![];
            let mut depths: Vec<(String, usize)> = vec![];
            for (i, kid) in node.kids.iter().enumerate() {
                let sel = if i + 1 < count {
                    let k = self.sels;
                    self.sels += 1;
                    let label = self.label.clone();
                    let sz = Layout::size(kid);
                    self.defs += &format!(
                        "define {label}_c{k} = Cons (Cbz 7 12) (Cons (Subi 7 7 1) (Cons (Branch (4 + ({sz}))) Nil));\n\n\
                         compute {label}_s{k} = assemble {label}_c{k} [{label}_c{k}_def, {}split_word_def];\n\n\
                         theorem {label}_s{k}_bytes: blen {label}_s{k} = 12\nproof simp [{label}_s{k}_def] qed\n\n\
                         theorem {label}_s{k}_installed: !mem p. aligned p /\\ loaded {label}_s{k} mem p ==> \
                         installed {label}_c{k} (fetch mem) p\nproof\n  unfold [{label}_s{k}_def, {label}_c{k}_def, {}]\n  \
                         repeat {{\n    {}\n  }}\n  intro; apply load_nil >> assumption\nqed\n\n",
                        size_defs(kid),
                        size_defs(kid).trim_end_matches(", "),
                        crate::lower::DECODE
                    );
                    let at = self.put(format!("{label}_s{k}"), "12");
                    self.proof += &format!(
                        "  have \"installed {label}_c{k} {code} ({at})\"\n    \
                         {{ apply installed_within {{ apply {label}_s{k}_installed >> assumption }} {{ arith }} {{ simp [{label}_c{k}_def]; arith }} }}\n  \
                         have \"installed (Cons (Cbz 7 12) (Cons (Subi 7 7 1) (Cons (Branch (4 + ({sz}))) Nil))) {code} ({at})\"\n    \
                         {{ have t \"installed {label}_c{k} {code} ({at})\" {{ assumption }}; unfold_at t [{label}_c{k}_def]; assumption }}\n  \
                         have \"aligned ({at} + 4)\" {{ apply aligned_next; assumption }}\n  \
                         have \"aligned ({at} + 4 + 4)\" {{ apply aligned_next; assumption }}\n  \
                         have \"aligned ({at} + 12)\" {{ have e \"{at} + 12 = {at} + 4 + 4 + 4\" {{ arith }}; rewrite [e]; apply aligned_next; assumption }}\n"
                    );
                    Some((at, sz))
                } else {
                    None
                };
                let kid_at = self.pos.clone();
                let got = self.lay(kid)?;
                if depth.as_ref().map_or(true, |d: &(String, usize)| got.1 > d.1) {
                    depth = Some(got.clone());
                }
                depths.push(got);
                sels.push((sel, kid_at, (format!("pel_{}_writes", kid.spec), format!("pel_{}_spec", kid.spec))));
            }
            let (d, deepest) = depth.clone().ok_or("no libraries")?;
            for ((dk, nk), (_, kid_at, (kw, kspec))) in depths.iter().zip(&sels) {
                if *nk < deepest {
                    self.proof += &format!(
                        "  have \"meets {code} ({kid_at}) ({d}) {kw} {kspec}\"\n    \
                         {{ apply meets_deeper \"{code}\" \"{kid_at}\" \"{dk}\" >> {{ assumption | arith | apply {kspec}_grows }} }}\n"
                    );
                }
            }
            let (mut ym, mut y) = sels.last().map(|s| s.2.clone()).ok_or("no libraries")?;
            let mut y_at = sels.last().map(|s| s.1.clone()).ok_or("no libraries")?;
            for (sel, kid_at, (kw, kspec)) in sels.iter().rev().skip(1) {
                let (at, sz) = sel.clone().ok_or("a selector is missing")?;
                self.proof += &format!(
                    "  have \"meets {code} ({at} + 12 + ({sz})) ({d}) {ym} {y}\"\n    \
                     {{ assumption | {{ have e \"{at} + 12 + ({sz}) = {y_at}\" {{ arith }}; rewrite [e]; assumption }} }}\n  \
                     have \"meets {code} ({at} + 12) ({d}) {kw} {kspec}\" {{ assumption | {{ have e \"{at} + 12 = {kid_at}\" {{ arith }}; rewrite [e]; assumption }} }}\n  \
                     have \"meets {code} ({at}) ({d}) (pickm {kw} {ym}) (pick {kspec} {y})\"\n    \
                     {{ have t \"selector ({sz}) {code} ({at})\" {{ unfold [selector_def]; assumption }}\n      \
                     apply pick_meets \"{code}\" \"{at}\" \"{sz}\" >> assumption | arith }}\n"
                );
                y = format!("(pick {kspec} {y})");
                ym = format!("(pickm {kw} {ym})");
                y_at = at;
            }
            let _ = entry;
            chain.push(format!("{ym} {y}"));
        }
        let (d, n) = depth.ok_or("no libraries")?;
        let y = chain.pop().ok_or("no libraries")?;
        self.proof += &format!(
            "  have \"meets {code} ({at} + {m}_size) ({d}) {y}\" {{ assumption }}\n  \
             have \"meets {code} ({at}) ({d} + 96) {spec}\"\n    \
             {{ apply {m}_contract {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} }}\n"
        );
        Ok((format!("{d} + 96"), n + 96))
    }
}

fn size_defs(node: &Node) -> String {
    let mut out = format!("{}_size_def, ", node.module);
    for k in &node.kids {
        out += &size_defs(k);
    }
    out
}

pub fn link(face: &[Item], label: &str, parts: &[&str]) -> Res<String> {
    let f = declared(face)?;
    let g = checked(f)?;
    let root = tree(parts)?;
    if root.spec != f.name {
        return Err(format!("the first module does not implement {}", f.name));
    }
    let code = format!("(within p (p + {label}_size) (fetch h))");
    let mut lay = Layout {
        label: label.into(),
        code: code.clone(),
        items: vec![],
        pos: "p".into(),
        defs: String::new(),
        proof: String::new(),
        modules: vec![],
        sels: 0,
    };
    let (depth, need) = lay.lay(&root)?;
    let image = lay.items.iter().rev().skip(1).fold(lay.items[lay.items.len() - 1].0.clone(), |rest, (b, _)| {
        format!("(join {b} {rest})")
    });
    let machine_defs: String = lay.modules.iter().map(|m| format!("{m}_machine_def, ")).collect();
    let size_list: String = lay.modules.iter().map(|m| format!("{m}_size_def, ")).collect();
    let sel_defs: String = (0..lay.sels).map(|k| format!("{label}_s{k}_def, ")).collect();
    let bytes: String = lay.modules.iter().map(|m| format!("{m}_bytes, ")).chain((0..lay.sels).map(|k| format!("{label}_s{k}_bytes, "))).collect();
    let total: Vec<String> = lay
        .items
        .iter()
        .map(|(b, _)| match b.as_str() {
            "stub" => "4".to_string(),
            b if b.ends_with("_machine") => format!("{}_size", b.trim_end_matches("_machine")),
            _ => "12".to_string(),
        })
        .collect();
    let mut out = lay.defs.clone();
    let wr = format!("pel_{}_writes", f.name);
    out += &format!(
        "define {label}_image = {image};\n\n\
         evaluate {label}_machine {label}_made = {label}_image [{label}_image_def, {machine_defs}{sel_defs}stub_def, split_word_def];\n\n\
         evaluate {label}_size {label}_sized = blen {label}_machine [{label}_machine_def];\n\n\
         theorem {label}_contract: !h p. aligned p /\\ loaded {label}_machine h p /\\ p + {label}_size < WORD ==>\n  \
         meets {code} p {need} {wr} pel_{}_spec\nproof\n  intro\n  \
         have total \"{label}_size = {}\" {{ simp [{label}_size_def, {size_list}] }}\n  \
         have tame \"!x. tame ({code} x)\" {{ apply tame_within; intro; apply tame_fetch }}\n  \
         have four \"size (Cons (Branch 4) Nil) = 4\" {{ simp }}\n  \
         have all \"loaded {label}_image h p\" {{ rewrite [{label}_made]; assumption }}\n  \
         unfold_at all [{label}_image_def, loaded_join, {bytes}stub_size]\n{}",
        f.name,
        total.join(" + "),
        lay.proof,
    );
    let mut pre = vec![];
    let (mut views, mut reads) = (vec![], String::new());
    let unique = mutable(f, &g);
    for (x, ty) in &f.params {
        match (&g.before[x], ty) {
            (Place::Slice(n, _) | Place::Unique(n, _), _) => {
                let m = n + 1;
                let mine = matches!(g.before[x], Place::Unique(..));
                let w = if mine { format!(" /\\ W (r {n} + i)") } else { String::new() };
                pre.push(format!("r {n} + r {m} < WORD"));
                pre.push(format!(
                    "(!i. i < r {m} ==> R (r {n} + i){w} /\\ ~(r 31 <= r {n} + i + {need} /\\ r {n} + i < r 31))"
                ));
                views.push(format!("\"view r h {n}\""));
                reads += &format!(
                    "  have each{n} \"!i. i < r {m} ==> R (r {n} + i){w} /\\ ~(r 31 <= r {n} + i + {need} /\\ r {n} + i < r 31)\" {{ assumption }}\n  \
                     have \"reads (safe R r {need}) h (r {n}) (r {m}) (view r h {n})\"\n    \
                     {{ unfold [reads_def, safe_def, view_def]; split {{ assumption }}\n      \
                     {{ intro1; intro1; use each{n} \"i\"; split {{ split >> assumption }} {{ simp }} }} }}\n"
                );
                if mine {
                    reads += &format!(
                        "  have \"!i. i < r {m} ==> safe W r {need} (r {n} + i)\"\n    \
                         {{ unfold [safe_def]; intro1; intro1; use each{n} \"i\"; split >> assumption }}\n"
                    );
                }
            }
            (Place::Param(n), Type::Name(t, _)) => {
                if let Some(bound) = limit(t).filter(|b| *b != "WORD") {
                    pre.push(format!("r {n} < {bound}"));
                }
            }
            _ => {}
        }
    }
    if let Some(u) = g.unique.first() {
        for n in &g.shared {
            pre.push(format!("(!i j. i < r {} ==> j < r {} ==> ~(r {u} + i = r {n} + j))", u + 1, n + 1));
        }
    }
    let mut drops = String::new();
    if let Some(u) = g.unique.first() {
        let mut inner = format!("(UPDATE (\\y. Dead) {u} Unique)");
        for n in &g.shared {
            drops += &format!("apply owned_drop \"{inner}\" \"{n}\"; ");
            inner = format!("(UPDATE {inner} {n} Shared)");
        }
    }
    let actual = g.actual.join(" ");
    pre.push(format!("pel_{}_requires {actual}", f.name));
    let name = format!("pel_{}", f.name);
    let head = format!(
        "  have depth \"{depth} = {need}\" {{ simp }}\n  \
         have last \"meets {code} p ({depth}) {wr} pel_{}_spec\" {{ assumption }}\n  \
         unfold_at last [depth]; assumption\nqed\n\n\
         theorem {label}_machine_code: !R W h p r z w.\n  \
         loaded {label}_machine h p /\\ aligned p /\\ p + {label}_size < WORD /\\ untouched W p (p + {label}_size) /\\\n  \
         fine r h /\\ stack R W r {need} /\\\n  {} ==>\n  \
         ?k z1 w1 h1. runs R W (Mach r z w p h) (Mach k z1 w1 (r 30) h1) /\\\n    ",
        f.name,
        pre.join(" /\\\n  ")
    );
    out += &head;
    match unique {
        None => {
            let goal = post(f, &actual, "(k 0)")?;
            out += &format!(
                "({goal}) /\\\n    \
                 abi k r /\\ (!x. ~(r 31 <= x + {need} /\\ x < r 31) ==> h1 x = h x)\nproof\n  intro\n{reads}  \
                 have \"meets {code} p {need} {wr} {name}_spec\" {{ apply {label}_contract >> assumption }}\n  \
                 have \"{name}_spec (safe R r {need}) (safe W r {need}) r h (\\v h1. {})\"\n    \
                 {{ unfold [{name}_spec_def, {name}_call_def, contract_def]; exists {}\n      \
                 conjs >> assumption | intro >> conjs >> assumption }}\n  \
                 note run meets_runs_ro \"R\" \"W\" \"h\" \"p\" \"p + {label}_size\" \"{need}\" \"{wr}\" \"{name}_spec\" \"r\" \"z\" \"w\" \"\\v h1. {}\"\n  \
                 apply run >> assumption | apply {name}_reads_only\nqed\n",
                post(f, &actual, "v")?,
                views.join(" "),
                post(f, &actual, "v")?,
            );
        }
        Some((n, _)) => {
            let m = n + 1;
            let goal = |v: &str| -> Res<String> {
                Ok(format!(
                    "(?u. (!i. i < r {m} ==> h1 (r {n} + i) = u i) /\\ {})",
                    post(f, &format!("{actual} u"), v)?
                ))
            };
            out += &format!(
                "{} /\\\n    \
                 abi k r /\\ (!x. ~(r 31 <= x + {need} /\\ x < r 31) /\\ ~(r {n} <= x /\\ x < r {n} + r {m}) ==> h1 x = h x)\nproof\n  intro\n{reads}  \
                 have \"meets {code} p {need} {wr} {name}_spec\" {{ apply {label}_contract >> assumption }}\n  \
                 have \"{name}_spec (safe R r {need}) (safe W r {need}) r h (\\v h1. {})\"\n    \
                 {{ unfold [{name}_spec_def, {name}_call_def, contract2_def]; exists {}\n      \
                 conjs >> assumption | {{ intro1; intro1; intro1; intro1; intro1; exists \"w\"; split >> assumption }} }}\n  \
                 have rg \"!x. {wr} r x ==> r {n} <= x /\\ x < r {n} + r {m}\"\n    \
                 {{ intro1; intro1; have o \"{wr} r x\" {{ assumption }}; unfold_at o [{wr}_def]\n      \
                 have o2 \"owned (UPDATE (\\y. Dead) {n} Unique) (lens r) r x\" {{ {drops}assumption }}\n      \
                 note t owned_one \"{n}\" \"r\" \"x\"\n      \
                 have u \"r {n} <= x /\\ x < r {n} + r ({n} + 1)\" {{ apply t; assumption }}\n      \
                 have e \"{n} + 1 = {m}\" {{ simp }}\n      simp_at u [e]; split >> arith }}\n  \
                 note run meets_runs_in \"R\" \"W\" \"h\" \"p\" \"p + {label}_size\" \"{need}\" \"{wr}\" \"{name}_spec\" \"r\" \"z\" \"w\" \"\\v h1. {}\" \"r {n}\" \"r {n} + r {m}\"\n  \
                 apply run >> assumption\nqed\n",
                goal("(k 0)")?,
                goal("v")?,
                views.join(" "),
                goal("v")?,
            );
        }
    }
    Ok(out)
}
