use crate::lower::{
    fixed, function, join, limit, may_return, must_return, no, number, signature, slice, spec,
    spec_fn, test, Lower, Place, Signature,
};
use crate::syntax::{Expr, ExprKind, FnDef, Item, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;

pub(crate) mod buffer;
mod draft;
mod flat;
mod outputs;
mod share;
mod spill;
pub(crate) use spill::spill_values;
pub(crate) use draft::draft;
pub(crate) use flat::{measure, Batches};

fn kind(f: &FnDef) -> Res<&str> {
    match &f.result {
        Some((_, Type::Name(t, None))) if t == "bool" || limit(t).is_some() => Ok(t),
        _ => no(f.line, "the result type"),
    }
}

pub(crate) fn post(f: &FnDef, args: &str, value: &str) -> Res<String> {
    post_read(f, args, value, "")
}

pub(crate) fn post_read(f: &FnDef, args: &str, value: &str, read: &str) -> Res<String> {
    let name = format!("pel_{}_ensures {args}", f.name);
    Ok(match kind(f)? {
        "bool" => format!("{name} ({value} = 1){read} /\\ ({value} = 0 \\/ {value} = 1)"),
        "usize" => format!("{name} {value}{read}"),
        t => format!("{name} {value}{read} /\\ {value} < {}", limit(t).unwrap_or("0")),
    })
}

pub(crate) fn declared(items: &[Item]) -> Res<&FnDef> {
    let mut found = items.iter().filter_map(|i| match i {
        Item::Fn(f) if !f.ghost => Some(f),
        _ => None,
    });
    match (found.next(), found.next()) {
        (Some(f), None) if f.body.is_none() && f.measure.is_none() => Ok(f),
        _ => Err("an interface needs exactly one trust fn, without a body".into()),
    }
}

thread_local! {
    static OPENED: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

pub(crate) fn set_opened(names: Option<Vec<String>>) {
    OPENED.with(|o| *o.borrow_mut() = names);
}

pub fn step_openings(text: &str) -> Res<Vec<String>> {
    Ok(crate::syntax::steps(text)?.into_iter().flat_map(|line| line.steps).filter_map(|step| match step {
        crate::syntax::Step::Open(name, ..) => Some(name),
        _ => None,
    }).collect())
}

pub fn with_openings<T>(names: Option<Vec<String>>, emit: impl FnOnce() -> Res<T>) -> Res<T> {
    OPENED.with(|state| {
        let previous = state.replace(names);
        let result = emit();
        let _ = state.replace(previous);
        result
    })
}

fn folded(name: &str) -> bool {
    OPENED.with(|o| o.borrow().as_ref().is_some_and(|names| !names.iter().any(|n| n == name)))
}

fn spec_names(items: &[Item]) -> Vec<&str> {
    items
        .iter()
        .filter_map(|i| if let Item::Spec(d) = i { (d.measure.is_none() && !(d.opaque && folded(&d.name))).then_some(d.name.as_str()) } else { None })
        .collect()
}

pub(crate) fn proof_scope<'a>(sets: &[&'a [Item]]) -> Option<&'a [String]> {
    sets.iter().flat_map(|s| s.iter()).find_map(|item| match item {
        Item::Fn(f) if !f.ghost && f.body.is_some() => f.proof_scope.as_deref(),
        _ => None,
    })
}

pub(crate) fn unfolds(sets: &[&[Item]]) -> String {
    let scope = proof_scope(sets);
    let mut names: Vec<&str> = vec![];
    for name in sets.iter().flat_map(|s| spec_names(s)) {
        if !names.contains(&name) && scope.is_none_or(|names| names.iter().any(|n| n == name)) {
            names.push(name);
        }
    }
    names.iter().map(|n| format!("spec_{n}_def, ")).collect()
}

pub(crate) fn clear(sets: &[&[Item]]) -> String {
    let scope = proof_scope(sets);
    let mut names: Vec<&str> = vec![];
    for item in sets.iter().flat_map(|s| s.iter()) {
        if let Item::Spec(d) = item {
            if d.measure.is_none() && !d.opaque && scope.is_none_or(|names| names.contains(&d.name)) && !names.contains(&d.name.as_str()) {
                names.push(&d.name);
            }
        }
    }
    names.iter().map(|n| format!("spec_{n}_def, ")).collect()
}

fn checked(f: &FnDef) -> Res<Signature> {
    let g = signature(f)?;
    for name in &f.nonnull {
        if f.reads.is_none() || kind(f)? != "usize" || f.name == "main" {
            return no(f.line, "nonnull outside a function with events and a usize result");
        }
        if !matches!(g.before.get(name), Some(Place::Slice(n, _) | Place::Unique(n, _)) if g.wide.contains(n)) {
            return no(f.line, &format!("nonnull on `{name}`, which must be a word slice parameter"));
        }
    }
    Ok(g)
}

fn narrow(f: &FnDef) -> Res<Signature> {
    let g = signature(f)?;
    crate::lower::set_wide(&g.wide);
    Ok(g)
}

pub(crate) const MANY: usize = 2;

pub(crate) fn mutable(f: &FnDef, g: &Signature) -> Option<(usize, String)> {
    f.params.iter().find_map(|(x, _)| match &g.before[x] {
        Place::Unique(n, _) => Some((*n, x.clone())),
        _ => None,
    })
}

pub(crate) fn mutables(f: &FnDef, g: &Signature) -> Vec<(usize, String)> {
    f.params
        .iter()
        .filter_map(|(x, _)| match &g.before[x] {
            Place::Unique(n, _) => Some((*n, x.clone())),
            _ => None,
        })
        .collect()
}

pub(crate) fn perms_of(g: &Signature) -> String {
    let unique = g.unique.iter().fold("(\\y. Dead)".to_string(), |p, n| format!("(UPDATE {p} {n} Unique)"));
    g.shared.iter().fold(unique, |p, n| format!("(UPDATE {p} {n} Shared)"))
}

fn no_unique(g: &Signature) -> String {
    g.shared.iter().fold("intro1; simp".to_string(), |p, _| format!("apply no_unique_add; {p}"))
}

pub(crate) fn extent(g: &Signature, n: usize) -> String {
    match g.wide.contains(&n) {
        true => format!("8 * r {}", n + 1),
        false => format!("r {}", n + 1),
    }
}

pub(crate) fn given(f: &FnDef, g: &Signature) -> (Vec<String>, Vec<String>, Vec<String>) {
    let (mut names, mut facts, mut actual) = (vec![], vec![], vec![]);
    for (x, ty) in &f.params {
        match (&g.before[x], ty) {
            (Place::Slice(n, _) | Place::Unique(n, _), _) => {
                names.push(format!("s_{x}"));
                if f.nonnull.contains(x) {
                    facts.push(format!("0 < r {n}"));
                }
                let reads = if g.wide.contains(n) { "readq" } else { "reads" };
                facts.push(format!("sq_len s_{x} = r {}", n + 1));
                facts.push(format!("{reads} U h (r {n}) (r {}) (sq_at s_{x})", n + 1));
                facts.push(format!("r {} < {}", n + 1, crate::lower::fits(g.wide.contains(n))));
                if matches!(g.before[x], Place::Unique(..)) {
                    match g.wide.contains(n) {
                        true => facts.push(format!("(!p. r {n} <= p /\\ p < r {n} + 8 * r {} ==> V p)", n + 1)),
                        false => facts.push(format!("(!i. i < r {} ==> V (r {n} + i))", n + 1)),
                    }
                }
                actual.push(format!("s_{x}"));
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
    for (k, u) in g.unique.iter().enumerate() {
        for n in g.shared.iter().chain(&g.unique[k + 1..]) {
            facts.push(format!("(!i j. i < {} ==> j < {} ==> ~(r {u} + i = r {n} + j))", extent(g, *u), extent(g, *n)));
        }
    }
    (names, facts, actual)
}

pub fn interface(items: &[Item], known: &[Item]) -> Res<String> {
    interface_as(items, known, false)
}

pub fn interface_compiled(items: &[Item], known: &[Item]) -> Res<String> {
    interface_as(items, known, true)
}

fn interface_as(items: &[Item], known: &[Item], compiled: bool) -> Res<String> {
    if !items.iter().any(|i| matches!(i, Item::Fn(f) if !f.ghost)) {
        return private(items, &[known]);
    }
    let f = declared(items)?;
    let g = checked(f)?;
    let name = format!("pel_{}", f.name);
    for watch in &f.throughout {
        let valid = items.iter().chain(known.iter()).any(|item| match item {
            Item::Spec(d) => d.name == watch.predicate && d.result == "bool" && d.tparams.is_empty()
                && d.params.len() == 2 && d.params.iter().all(|(_, t)| matches!(t, Type::Slice(false, b, _) if b == "u8")),
            _ => false,
        });
        if !valid {
            return no(f.line, &format!("throughout requires a spec fn {} taking two byte slices and returning bool", watch.predicate));
        }
    }
    let mut out = private(items, &[known])?;
    let reads = match &f.reads {
        Some((times, bytes)) if !compiled && (g.wide.is_empty() || kind(f)? != "usize") => {
            return evented(f, &g, out, times, bytes);
        }
        Some((times, bytes)) => Some((spec(times, &g.before, false)?, spec(bytes, &g.before, false)?)),
        None => None,
    };
    let watch: String = f.throughout.iter().map(|m| format!(" /\\ {}", m.allowed())).collect();
    let bound = if f.sys { "sys_any" } else if f.unbounded { "io_any" } else if f.writes { "io_ok" } else { "rd_ok" };
    let limits = |k: &str, b: &str| if f.unbounded { String::new() } else { format!("({k}) ({b})") };
    let mut after = g.after.clone();
    let result = f.result.as_ref().map(|(x, _)| x.clone()).unwrap_or_default();
    if after.insert(result.clone(), Place::Logic).is_some() {
        return no(f.line, "the result name");
    }
    if reads.is_some() {
        kind(f)?;
        if mutables(f, &g).is_empty() && !f.writes {
            return no(f.line, "a compiled function with events that writes nothing");
        }
        if after.insert("read".to_string(), Place::Slice(1000, "(sq_at s_read)".to_string())).is_some() {
            return no(f.line, "a parameter named read");
        }
        if f.writes {
            if after.insert("write".to_string(), Place::Slice(1001, "(sq_at s_write)".to_string())).is_some() {
                return no(f.line, "a parameter named write");
            }
            after.insert(crate::observation::WCOUNT.into(), Place::Value("n_write".into()));
        }
        if f.sys {
            for x in crate::observation::ghosts(f) {
                after.insert(format!("#ghost:{x}"), Place::Logic);
                after.insert(x, Place::Logic);
            }
            crate::lower::views(&g.before, &mut after)?;
        }
    }
    let observation = crate::observation::Observation::of(f);
    let (one, many) = (observation.contract(false), observation.contract(true));
    let more = if kind(f)? == "usize" { String::new() } else { (1..observation.binders().matches('(').count()).map(|i| format!(" g{i}")).collect() };
    let gread = if reads.is_some() {
        after.insert(crate::observation::COUNT.into(), Place::Value("n_read".into()));
        observation.binders()
    } else {
        ""
    };
    let clauses = |list: &[Expr], scope| -> Res<String> {
        let parts: Res<Vec<_>> = list.iter().map(|e| spec(e, scope, false)).collect();
        Ok(join(&parts?, "/\\", "T"))
    };
    let (requires, ensures) = (clauses(&f.requires, &g.before)?, clauses(&f.ensures, &after)?);
    let ensures = crate::observation::framed(f, ensures);
    let (args, list) = (g.args.join(" "), &g.list);
    let ty = if kind(f)? == "bool" { "bool" } else { "num" };
    let (names, facts, actual) = given(f, &g);
    let two = mutables(f, &g);
    let binder: String = two.iter().map(|(_, x)| format!(" (t_{x}:seq)")).collect();
    let perms = perms_of(&g);
    out += &format!("define {name}_requires{list} =\n  {requires};\n\n");
    out += &format!("define {name}_ensures{list}{binder} (v_{result}:{ty}){gread} =\n  {ensures};\n\n");
    let wide_out = mutable(f, &g).filter(|(n, _)| g.wide.contains(n)).map(|(n, _)| n);
    let held = crate::owner::owners(&g);
    let mixed = held.len() >= MANY && crate::owner::mixed(&held);
    match wide_out {
        _ if mixed => out += &format!("define {name}_writes = \\(r:num -> num) p. {};\n\n", crate::owner::ranges(&held, "r", "p")),
        Some(n) => out += &format!("define {name}_writes = \\(r:num -> num) p. r {n} <= p /\\ p < r {n} + 8 * r {};\n\n", n + 1),
        None => out += &format!("define {name}_writes = \\r p. owned {perms} (lens r) r p;\n\n"),
    }
    let (qpost, then) = match mutable(f, &g) {
        Some(_) if two.len() >= crate::modular::MANY => {
            if mixed && two.iter().all(|(n, _)| n + 1 < 7) {
                let eqs: String = held
                    .iter()
                    .flat_map(|o| [o.n, o.n + 1])
                    .map(|j| format!("have e{j} \"(r1:num -> num) {j} = r2 {j}\" {{ apply ag; simp }}\n  "))
                    .collect();
                out += &format!(
                    "theorem {name}_writes_low: !r1 r2 q. (!j. j < 7 ==> r1 j = r2 j) /\\ {name}_writes r1 q ==> {name}_writes r2 q\n\
                     proof\n  intro1; intro1; intro1; intro\n  \
                     have ag \"!j. j < 7 ==> (r1:num -> num) j = r2 j\" {{ assumption }}\n  \
                     have w \"{name}_writes r1 q\" {{ assumption }}\n  \
                     {eqs}simp_hyp w [{name}_writes_def, {}]\n  \
                     unfold [{name}_writes_def]; assumption\nqed\n\n",
                    held.iter().flat_map(|o| [o.n, o.n + 1]).map(|j| format!("e{j}")).collect::<Vec<_>>().join(", ")
                );
            } else if two.iter().all(|(n, _)| n + 1 < 7) {
                let only = g.shared.iter().fold(
                    two.iter().skip(1).fold("apply only_one".to_string(), |p, _| format!("apply only_more; {p}")),
                    |p, _| format!("apply only_keep; {p}"),
                );
                let side = |u: usize| {
                    format!(
                        "{{ have xu \"x = {u}\" {{ assumption }}\n    \
                         have e0 \"(r1:num -> num) {u} = r2 {u}\" {{ apply ag; simp }}\n    \
                         have e1 \"(r1:num -> num) {l} = r2 {l}\" {{ apply ag; simp }}\n    \
                         have il \"i < (r2:num -> num) {l}\" {{ have t \"i < lens r1 x\" {{ assumption }}; simp_at t [lens_def, xu]; assumption }}\n    \
                         have qe \"q = (r1:num -> num) x + i\" {{ assumption }}\n    \
                         unfold [{name}_writes_def, owned_def]; exists \"x\" \"i\"; conjs\n    \
                         {{ assumption }}\n    {{ unfold [lens_def]; rewrite [xu]; simp; assumption }}\n    \
                         {{ rewrite [qe, xu, e0] }} }}\n",
                        l = u + 1
                    )
                };
                let back: Vec<usize> = two.iter().rev().map(|(n, _)| *n).collect();
                let alts = back.iter().map(|u| format!("x = {u}")).collect::<Vec<_>>().join(" \\/ ");
                let split = format!("cases xc\n  {}", back.iter().map(|u| side(*u)).collect::<Vec<_>>().join("  "));
                out += &format!(
                    "theorem {name}_writes_low: !r1 r2 q. (!j. j < 7 ==> r1 j = r2 j) /\\ {name}_writes r1 q ==> {name}_writes r2 q\n\
                     proof\n  intro1; intro1; intro1; intro\n  \
                     have ag \"!j. j < 7 ==> (r1:num -> num) j = r2 j\" {{ assumption }}\n  \
                     have w \"{name}_writes r1 q\" {{ assumption }}\n  \
                     unfold_at w [{name}_writes_def, owned_def]\n  \
                     have only \"!y. {perms} y = Unique ==> {}\" {{ {only} }}\n  \
                     have xc \"{alts}\" {{ apply only; assumption }}\n  \
                     {split}qed\n\n",
                    back.iter().map(|u| format!("y = {u}")).collect::<Vec<_>>().join(" \\/ ")
                );
            }
            if mixed {
                out += &format!(
                    "theorem {name}_writes_in: !r q. {name}_writes r q ==> {}\n\
                     proof\n  intro1; intro1; intro\n  \
                     have w \"{name}_writes r q\" {{ assumption }}\n  \
                     unfold_at w [{name}_writes_def]; assumption\nqed\n\n",
                    crate::owner::ranges(&held, "r", "q")
                );
            } else {
                let only = g.shared.iter().fold(
                    two.iter().skip(1).fold("apply only_one".to_string(), |p, _| format!("apply only_more; {p}")),
                    |p, _| format!("apply only_keep; {p}"),
                );
                let back: Vec<usize> = two.iter().rev().map(|(n, _)| *n).collect();
                let range = |u: usize| format!("(r {u} <= q /\\ q < r {u} + r {})", u + 1);
                let goal = two.iter().map(|(n, _)| range(*n)).collect::<Vec<_>>().join(" \\/ ");
                let sides: String = back
                    .iter()
                    .map(|u| {
                        let at = two.iter().position(|(n, _)| n == u).unwrap_or(0);
                        let walk = "right; ".repeat(at) + if at + 1 < two.len() { "left; " } else { "" };
                        format!(
                            "{{ have xu \"x = {u}\" {{ assumption }}\n    \
                             have il \"i < (r:num -> num) {l}\" {{ have t \"i < lens r x\" {{ assumption }}; simp_at t [lens_def, xu]; assumption }}\n    \
                             have qe \"q = (r:num -> num) x + i\" {{ assumption }}\n    \
                             {walk}rewrite [qe, xu]; split >> arith }}\n  ",
                            l = u + 1
                        )
                    })
                    .collect();
                out += &format!(
                    "theorem {name}_writes_in: !r q. {name}_writes r q ==> {goal}\n\
                     proof\n  intro1; intro1; intro\n  \
                     have w \"{name}_writes r q\" {{ assumption }}\n  \
                     unfold_at w [{name}_writes_def, owned_def]\n  \
                     have only \"!y. {perms} y = Unique ==> {}\" {{ {only} }}\n  \
                     have xc \"{}\" {{ apply only; assumption }}\n  \
                     cases xc\n  {sides}\nqed\n\n",
                    back.iter().map(|u| format!("y = {u}")).collect::<Vec<_>>().join(" \\/ "),
                    back.iter().map(|u| format!("x = {u}")).collect::<Vec<_>>().join(" \\/ ")
                );
            }
            let ws: String = (0..two.len()).map(|i| format!(" (w {i})")).collect();
            match &reads {
                None => out += &format!(
                    "define {name}_call{list} (Q:num -> (num -> seq) -> bool) =\n  \
                     contract_sqn ({name}_requires {args}) (\\w v. {}) Q;\n\n",
                    post(f, &format!("{args}{ws}"), "v")?
                ),
                Some((k, b)) => out += &format!(
                    "define {name}_may{list} (t:elog) (t1:elog) =\n  {bound} {lim} t t1{watch};\n\n\
                     define {name}_call{list} (t:elog) (Q:num -> (num -> seq) -> elog -> bool) =\n  \
                     {many} ({name}_requires {args}) {lim} (\\w v g{more}. {}) t Q;\n\n",
                    post_read(f, &format!("{args}{ws}"), "v", &format!(" g{more}"))?,
                    lim = limits(k, b)
                ),
            }
            let outs: Vec<String> =
                held.iter().enumerate().map(|(i, o)| format!("sq_len (w {i}) = r {m} /\\ (!i. i < r {m} ==> {} = sq_at (w {i}) i)", o.at("r", "h1", "i"), m = o.n + 1)).collect();
            match reads {
                None => (format!("(\\v w. !h1. {} ==> Q v h1)", outs.join(" /\\ ")), String::new()),
                Some(_) => (format!("(\\v w t1. !h1. {} ==> Q v h1 t1)", outs.join(" /\\ ")), String::new()),
            }
        }
        Some((n, _)) => {
            if let Some(n) = wide_out.filter(|n| n + 1 < 7) {
                out += &format!(
                    "theorem {name}_writes_low: !r1 r2 q. (!j. j < 7 ==> r1 j = r2 j) /\\ {name}_writes r1 q ==> {name}_writes r2 q\n\
                     proof\n  intro1; intro1; intro1; intro\n  \
                     have ag \"!j. j < 7 ==> (r1:num -> num) j = r2 j\" {{ assumption }}\n  \
                     have w \"{name}_writes r1 q\" {{ assumption }}\n  \
                     unfold_at w [{name}_writes_def]\n  \
                     have e0 \"(r1:num -> num) {n} = r2 {n}\" {{ apply ag; simp }}\n  \
                     have e1 \"(r1:num -> num) {m} = r2 {m}\" {{ apply ag; simp }}\n  \
                     unfold [{name}_writes_def]; arith\nqed\n\n",
                    m = n + 1
                );
            } else if n + 1 < 7 {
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
            if let Some((k, b)) = &reads {
                out += &format!(
                    "define {name}_may{list} (t:elog) (t1:elog) =\n  {bound} {lim} t t1{watch};\n\n\
                     define {name}_call{list} (t:elog) (Q:num -> seq -> elog -> bool) =\n  \
                     {one} ({name}_requires {args}) {lim} (\\w v g{more}. {}) t Q;\n\n",
                    post_read(f, &format!("{args} w"), "v", &format!(" g{more}"))?,
                    lim = limits(k, b)
                );
                let cell = if wide_out.is_some() { format!("load 8 h1 (r {n} + 8 * i)") } else { format!("h1 (r {n} + i)") };
                return Ok(spec_ev(f, out, &name, &names_of(f, &g), format!("(\\v w t1. !h1. sq_len w = r {m} /\\ (!i. i < r {m} ==> {cell} = sq_at w i) ==> Q v h1 t1)", m = n + 1), &seen_of(f, &g), &format!("{one}_more")));
            }
            out += &format!(
                "define {name}_call{list} (Q:num -> seq -> bool) =\n  \
                 contract_sq ({name}_requires {args}) (\\w v. {}) Q;\n\n",
                post(f, &format!("{args} w"), "v")?
            );
            (
                match wide_out {
                    Some(_) => format!("(\\v w. !h1. sq_len w = r {m} /\\ (!i. i < r {m} ==> load 8 h1 (r {n} + 8 * i) = sq_at w i) ==> Q v h1)", m = n + 1),
                    None => format!("(\\v w. !h1. sq_len w = r {m} /\\ (!i. i < r {m} ==> h1 (r {n} + i) = sq_at w i) ==> Q v h1)", m = n + 1),
                },
                String::new(),
            )
        }
        None if reads.is_some() => {
            let (k, b) = reads.as_ref().unwrap();
            out += &format!(
                "define {name}_may{list} (t:elog) (t1:elog) =\n  {bound} {lim} t t1{watch};\n\n\
                 define {name}_call{list} (t:elog) (Q:num -> num -> elog -> bool) =\n  \
                 {one} ({name}_requires {args}) {lim} (\\(w:num) v g{more}. {}) t Q;\n\n",
                post_read(f, &args, "v", &format!(" g{more}"))?,
                lim = limits(k, b)
            );
            out += &format!(
                "theorem {name}_reads_only: !r q. ~{name}_writes r q\nproof\n  \
                 intro1; intro1; unfold [{name}_writes_def]; apply owned_none; {}\nqed\n\n",
                no_unique(&g)
            );
            ("(\\v (w:num) t1. !h1. Q v h1 t1)".to_string(), String::new())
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
    if reads.is_some() {
        return Ok(spec_ev(f, out, &name, &names_of(f, &g), qpost, &seen_of(f, &g), &format!("{many}_more")));
    }
    out += &format!(
        "define {name}_spec (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (Q:num -> (num -> num) -> bool) =\n  \
         ?{}. {} /\\\n    {name}_call {} {qpost};\n\n",
        names.join(" "),
        if facts.is_empty() { "T".to_string() } else { facts.join(" /\\ ") },
        actual.join(" ")
    );
    let witnesses: Vec<String> = names.iter().map(|n| format!("\"{n}\"")).collect();
    out += &format!(
        "theorem {name}_spec_grows: grows {name}_spec\nproof\n  unfold [grows_def]; intro\n  \
         have t \"{name}_spec U V r h Q\" {{ assumption }}; unfold_at t [{name}_spec_def]\n  \
         unfold [{name}_spec_def]\n  exists {}\n  \
         conjs >> {{ assumption | {{ apply reads_grow \"U\" >> assumption }} | {{ apply readq_grow \"U\" >> assumption }} | {{ intro1; intro; auto }} }}\nqed\n\n",
        witnesses.join(" ")
    );
    out += &then;
    Ok(out)
}

fn names_of(f: &FnDef, g: &Signature) -> (Vec<String>, Vec<String>, Vec<String>) {
    given(f, g)
}

fn seen_of(f: &FnDef, g: &Signature) -> String {
    let mut seen = vec![];
    for (p, ty) in &f.params {
        match (&g.before[p], ty) {
            (Place::Slice(s, _) | Place::Unique(s, _), _) if g.wide.contains(s) => {
                seen.push(format!("(sq_of (a {}) (\\i. load 8 h (a {s} + 8 * i)))", s + 1));
            }
            (Place::Slice(s, _) | Place::Unique(s, _), _) => seen.push(format!("(sq_of (a {}) (view a h {s}))", s + 1)),
            (Place::Param(s), Type::Name(..)) => seen.push(format!("(a {s})")),
            _ => {}
        }
    }
    seen.join(" ")
}

fn guarded(f: &FnDef, name: &str, names: &[String], call: &str, lemma: &str) -> String {
    let witnesses: Vec<String> = names.iter().map(|n| format!("\"{n}\"")).collect();
    let back = if lemma.starts_with("contract_sys") { "sys_any" } else if lemma.starts_with("contract_any") { "io_any" } else if lemma.starts_with("contract_io") { "io_ok" } else { "rd_ok" };
    let fore = if call.ends_with("(\\v (w:num) t1. !h1. Q v h1 t1)") { "all_and" } else { "fore_and" };
    let (backward, lemma, observe, advance) = if f.throughout.is_empty() {
        (
            format!("apply {back}_back_any; exists \"k\" \"m\" \"c\"; assumption"),
            lemma,
            "intro1".to_string(),
            format!("unfold [{name}_allowed_def, {name}_may_def, {back}_def]; exists \"e\"; simp []; conjs >> {{ assumption | arith }}"),
        )
    } else {
        (
            format!("conjs >> {{ {{ apply sys_back \"t\" \"e\" \"k\" \"m\" \"c\"; assumption }}{} }}",
                f.throughout.iter().map(|m| format!(" | {{ apply watch_back \"{}\" \"{}\" \"spec_{}\" \"t\" \"e\" \"k\" \"m\" \"c\"; assumption }}", m.first, m.second, m.predicate)).collect::<String>()),
            "contract_sys_observed",
            format!("unfold [{name}_ensures_def]; take obs; cases obs"),
            format!("unfold [{name}_allowed_def, {name}_may_def]; conjs >> {{ {{ unfold [sys_any_def]; exists \"e\"; simp []; assumption }} | {{ apply watch_ok; assumption }} }}"),
        )
    };
    format!(
        "theorem {name}_allowed_back: !a h t e k m c. {name}_allowed a h t (Ev k m c (eapp e t)) ==> {name}_allowed a h t (eapp e t)\n\
         proof intro; unfold_at h1 [{name}_allowed_def, {name}_may_def]; unfold [{name}_allowed_def, {name}_may_def]; {backward} qed\n\n\
         theorem {name}_spec_more: !U V r h t Q. {name}_spec U V r h t Q ==> {name}_spec U V r h t (\\v h1 x. Q v h1 x /\\ {name}_allowed r h t x)\n\
         proof\n  intro; have a \"{name}_spec U V r h t Q\" {{ assumption }}; unfold_at a [{name}_spec_def]\n  \
         have c \"{call}\" {{ assumption }}\n  unfold [{name}_spec_def]\n  split {{ assumption | {{ exists \"t0\"; assumption }} }}\n  {}\n  \
         conjs >> {{ assumption | {{ revert c; unfold [{name}_call_def]; apply {lemma}; intro1; intro1; intro1; {observe}; apply {fore} >> {{ assumption | {{ {advance} }} }} }} | {{ simp [] }} }}\nqed\n\n",
        if witnesses.is_empty() { String::new() } else { format!("exists {}", witnesses.join(" ")) }
    )
}

fn spec_ev(f: &FnDef, mut out: String, name: &str, ga: &(Vec<String>, Vec<String>, Vec<String>), qpost: String, seen: &str, lemma: &str) -> String {
    let (names, facts, actual) = ga;
    out += &format!("define {name}_allowed (a:num -> num) (h:num -> num) (t:elog) (t1:elog) =\n  {name}_may {seen} t t1;\n\n");
    out += &format!(
        "define {name}_spec (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (t:elog) (Q:num -> (num -> num) -> elog -> bool) =\n  \
         evlog t /\\ {}{} /\\\n    {name}_call {} t {qpost};\n\n",
        if names.is_empty() { String::new() } else { format!("?{}. ", names.join(" ")) },
        if facts.is_empty() { "T".to_string() } else { facts.join(" /\\ ") },
        actual.join(" ")
    );
    out += &format!(
        "theorem {name}_spec_log: !U V r h t Q. {name}_spec U V r h t Q ==> ?t0. t = elog_of t0\n\
         proof intro; have a \"{name}_spec U V r h t Q\" {{ assumption }}; unfold_at a [{name}_spec_def, evlog_def]; exists \"t0\"; assumption qed\n\n"
    );
    let witnesses: Vec<String> = names.iter().map(|n| format!("\"{n}\"")).collect();
    out += &format!(
        "theorem {name}_spec_grows3: grows3 {name}_spec\nproof\n  unfold [grows3_def]; intro\n  \
         have t \"{name}_spec U V r h t Q\" {{ assumption }}; unfold_at t [{name}_spec_def]\n  \
         unfold [{name}_spec_def]\n  split {{ assumption }}\n  exists {}\n  \
         conjs >> {{ assumption | {{ apply reads_grow \"U\" >> assumption }} | {{ apply readq_grow \"U\" >> assumption }} | {{ intro1; intro; auto }} }}\nqed\n\n",
        witnesses.join(" ")
    );
    out += &guarded(f, name, names, &format!("{name}_call {} t {qpost}", actual.join(" ")), lemma);
    out
}

fn evented(f: &FnDef, g: &Signature, mut out: String, times: &Expr, bytes: &Expr) -> Res<String> {
    let name = format!("pel_{}", f.name);
    let two = mutables(f, g);
    let one_out = match two.as_slice() {
        [(n, x)] if !g.wide.contains(n) && kind(f)? == "usize" => Some((*n, x.clone())),
        [] if f.writes && kind(f)? == "usize" => None,
        _ => return no(f.line, "a function that reads input with other than one &mut [u8] and a usize result"),
    };
    let result = f.result.as_ref().map(|(r, _)| r.clone()).unwrap_or_default();
    let mut after = g.after.clone();
    if after.insert(result.clone(), Place::Logic).is_some() || after.insert("read".to_string(), Place::Slice(1000, "(sq_at s_read)".to_string())).is_some() {
        return no(f.line, "the result name or a parameter named read");
    }
    after.insert(crate::observation::COUNT.into(), Place::Value("n_read".into()));
    if f.writes {
        if after.insert("write".to_string(), Place::Slice(1001, "(sq_at s_write)".to_string())).is_some() {
            return no(f.line, "a parameter named write");
        }
        after.insert(crate::observation::WCOUNT.into(), Place::Value("n_write".into()));
    }
    if f.sys {
        for x in crate::observation::ghosts(f) {
            after.insert(format!("#ghost:{x}"), Place::Logic);
            after.insert(x, Place::Logic);
        }
        crate::lower::views(&g.before, &mut after)?;
    }
    let clauses = |list: &[Expr], scope| -> Res<String> {
        let parts: Res<Vec<_>> = list.iter().map(|e| spec(e, scope, false)).collect();
        Ok(join(&parts?, "/\\", "T"))
    };
    let (requires, ensures) = (clauses(&f.requires, &g.before)?, clauses(&f.ensures, &after)?);
    let ensures = crate::observation::framed(f, ensures);
    let (k, b) = (spec(times, &g.before, false)?, spec(bytes, &g.before, false)?);
    let watch: String = f.throughout.iter().map(|m| format!(" /\\ {}", m.allowed())).collect();
    let bound = if f.sys { "sys_any" } else if f.unbounded { "io_any" } else if f.writes { "io_ok" } else { "rd_ok" };
    let lim = if f.unbounded { String::new() } else { format!("({k}) ({b})") };
    let observation = crate::observation::Observation::of(f);
    let one = observation.contract(false);
    let gread = observation.binders();
    let (args, list) = (g.args.join(" "), &g.list);
    let (names, facts, actual) = given(f, g);
    let perms = perms_of(g);
    let seen = seen_of(f, g);
    out += &format!("define {name}_requires{list} =\n  {requires};\n\n");
    let outs = one_out.as_ref().map(|(_, x)| format!(" (t_{x}:seq)")).unwrap_or_default();
    out += &format!("define {name}_ensures{list}{outs} (v_{result}:num){gread} =\n  {ensures};\n\n");
    out += &format!("define {name}_writes = \\r p. owned {perms} (lens r) r p;\n\n");
    if one_out.is_none() {
        out += &format!(
            "theorem {name}_reads_only: !r q. ~{name}_writes r q\nproof\n  \
             intro1; intro1; unfold [{name}_writes_def]; apply owned_none; {}\nqed\n\n",
            no_unique(g)
        );
    }
    out += &format!("define {name}_may{list} (t:elog) (t1:elog) =\n  {bound} {lim} t t1{watch};\n\n");
    out += &format!("define {name}_allowed (a:num -> num) (h:num -> num) (t:elog) (t1:elog) =\n  {name}_may {seen} t t1;\n\n");
    let (kept, post, wide) = match &one_out {
        Some((n, _)) => (
            format!("(\\w v g. {name}_ensures {args} w v g)"),
            format!("(\\v w t1. !h1. sq_len w = r {m} /\\ (!i. i < r {m} ==> h1 (r {n} + i) = sq_at w i) ==> Q v h1 t1)", m = n + 1),
            "seq",
        ),
        None => (format!("(\\(w:num) v g. {name}_ensures {args} v g)"), "(\\v (w:num) t1. !h1. Q v h1 t1)".to_string(), "num"),
    };
    out += &format!("define {name}_call{list} (t:elog) (Q:num -> {wide} -> elog -> bool) =\n  {one} ({name}_requires {args}) {lim} {kept} t Q;\n\n");
    out += &format!(
        "define {name}_spec (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (t:elog) (Q:num -> (num -> num) -> elog -> bool) =\n  \
         (?t0. t = elog_of t0) /\\ {}\n    {name}_call {} t {post};\n\n",
        if names.is_empty() { String::new() } else { format!("?{}. {} /\\", names.join(" "), facts.join(" /\\ ")) },
        actual.join(" ")
    );
    out += &format!(
        "theorem {name}_spec_log: !U V r h t Q. {name}_spec U V r h t Q ==> ?t0. t = elog_of t0\n\
         proof intro; have a \"{name}_spec U V r h t Q\" {{ assumption }}; unfold_at a [{name}_spec_def]; exists \"t0\"; assumption qed\n\n"
    );
    let call = format!("{name}_call {} t {post}", actual.join(" "));
    out += &guarded(f, &name, &names, &call, &format!("{one}_more"));
    Ok(out)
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
    let mut seen = HashMap::new();
    let mut out = String::new();
    let sets = known.iter().copied().map(|k| (k, true)).chain([(items, false)]);
    for (set, old) in sets {
        for item in set {
            let (name, line, text) = match item {
                Item::Spec(d) => (&d.name, d.line, spec_fn(d)?),
                Item::Type(d) => (&d.name, d.line, crate::spectype::theory(d).into()),
                Item::Import(line, ..) => return no(*line, "an import"),
                Item::Fn(f) if f.ghost && !old => {
                    let n = set.iter().take_while(|i| !matches!(i, Item::Fn(g) if g.name == f.name)).count();
                    let mut sets = known.to_vec();
                    sets.push(&set[..n]);
                    out += &crate::lower::lemma(f, &clear(&sets), &sets)?;
                    continue;
                }
                _ => continue,
            };
            match seen.get(name.as_str()) {
                Some(first) if *first != text => return no(line, &format!("a second meaning for {name}")),
                Some(_) => {}
                None => {
                    if !old {
                        out += &text;
                    }
                    seen.insert(name.as_str(), text);
                }
            }
        }
    }
    Ok(out)
}

pub fn leaf(face: &[Item], items: &[Item], known: &[Item]) -> Res<String> {
    lowered_leaf(face, items, known).map(|(text, _)| text)
}

pub(crate) fn lowered_leaf(face: &[Item], items: &[Item], known: &[Item]) -> Res<(String, Option<usize>)> {
    let f = declared(face)?;
    checked(f)?;
    let body = implementation(f, items)?.body.clone();
    let whole = FnDef { body, ..f.clone() };
    let definitions = private(items, &[known, face])?;
    let (text, exit) = function(items, &whole, true)?;
    Ok((definitions + &text, exit))
}

#[derive(Clone, Debug)]
pub(crate) struct CallSite {
    pub(crate) extended: bool,
    pub(crate) callee: String,
    pub(crate) k: usize,
    pub(crate) n: usize,
    pub(crate) slices: Vec<(usize, usize)>,
    pub(crate) unique: Option<(usize, usize)>,
    pub(crate) owns: Vec<(usize, usize)>,
    pub(crate) drops: String,
    pub(crate) parts: Vec<Option<(String, String)>>,
    pub(crate) used: Vec<usize>,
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
    call: String,
    unique: Option<(usize, usize)>,
    owns: Vec<((usize, usize), (String, String))>,
    z: String,
    map: String,
    slices: Vec<(usize, usize)>,
    numbers: Vec<(usize, usize)>,
    drops: String,
}

struct Outer<'a> {
    lower: Lower<'a>,
    splits: usize,
    imports: Vec<(&'a FnDef, Signature)>,
    sites: Vec<Site>,
    exit: String,
    fb: Option<usize>,
    descending: bool,
}

fn check_staged(assignments: &[String], line: u32) -> Res<()> {
    let mut ceiling = 16;
    for assignment in assignments {
        let Some((dst, expr)) = assignment.strip_prefix("(Assign ").and_then(|s| s.strip_suffix(')')).and_then(|s| s.split_once(' ')) else {
            return Err(format!("line {line}: unexpected call setup"));
        };
        let dst = dst.parse::<usize>().map_err(|_| format!("line {line}: invalid argument register"))?;
        if dst >= 10 {
            if dst >= ceiling {
                return Err(format!("line {line}: overlapping argument registers"));
            }
            ceiling = dst;
        }
        if ceiling < 10 + crate::lower::height(expr).max(2) {
            return Err(format!("line {line}: there are not enough registers for the arguments"));
        }
    }
    Ok(())
}

fn loop_returns(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::While(_, _, _, b) => b.iter().any(may_return) || loop_returns(b),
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
        let whole: Vec<Expr> = import
            .params
            .iter()
            .zip(args)
            .map(|((x, _), arg)| match (&theirs.before[x], &arg.kind) {
                (Place::Unique(j, _), ExprKind::Var(v)) if theirs.unique.len() >= 2 && !theirs.wide.contains(j) => Expr {
                    line: arg.line,
                    kind: ExprKind::Part(
                        v.clone(),
                        Box::new(Expr { line: arg.line, kind: ExprKind::Num(0) }),
                        Box::new(Expr {
                            line: arg.line,
                            kind: match slice(arg, &self.lower.scope)
                                .ok()
                                .and_then(|s| crate::lower::peek_array().iter().find(|a| a.0 == s.slot).map(|a| a.1))
                            {
                                Some(n) => ExprKind::Num(n as i128),
                                None => ExprKind::Len(Box::new(arg.clone())),
                            },
                        }),
                        true,
                    ),
                },
                _ => arg.clone(),
            })
            .collect();
        let args = match args.len() == import.params.len() {
            true => &whole[..],
            false => args,
        };
        let many = self.imports.len() > 1;
        let extended = many && self.imports.iter().any(|(_, g)| g.next == 8);
        if theirs.next > 8 {
            return no(e.line, "a library function with more than 8 argument registers");
        }
        let mut site = Site {
            call: String::new(),
            unique: None,
            owns: vec![],
            z: String::new(),
            map: "(\\j. 0)".into(),
            slices: vec![],
            numbers: vec![],
            drops: String::new(),
        };
        let (mut values, mut bounds, mut before) = (vec![], vec![], vec![]);
        let mut parts: Vec<Option<(String, String)>> = vec![];
        let mut upart: Option<(String, String)> = None;
        let mut next = 16usize;
        let mut temp = |lower: &mut Lower<'_>, line: u32| {
            if self.descending && next > 12 {
                next -= 1;
                Ok(next)
            } else {
                lower.arg_temp(line)
            }
        };
        let duo = theirs.unique.len() >= 2;
        let free = self.lower.next;
        if args.len() != import.params.len() {
            return no(e.line, "this call");
        }
        if self.lower.deep && !self.descending {
            let mut h = 2;
            for arg in args {
                h = h.max(match &arg.kind {
                    ExprKind::Part(_, lo, hi, _) => {
                        let (lo, hi) = (number(lo, &self.lower.scope)?, number(hi, &self.lower.scope)?);
                        (2 + crate::lower::height(&lo)).max(crate::lower::height(&hi))
                    }
                    _ => number(arg, &self.lower.scope).map(|t| crate::lower::height(&t)).unwrap_or(1),
                });
            }
            self.lower.wide = Some(10 + h);
        }
        let mut spare = ((!many || extended) && duo && theirs.wide.iter().any(|j| theirs.unique.contains(j))).then_some(self.lower.result);
        for ((x, ty), arg) in import.params.iter().zip(args) {
            let x0 = x;
            match &theirs.before[x] {
                Place::Slice(j, _) | Place::Unique(j, _) if matches!(arg.kind, ExprKind::Part(..)) => {
                    let ExprKind::Part(x, lo, hi, write) = &arg.kind else { return no(arg.line, "this slice") };
                    if !write && matches!(theirs.before[x0], Place::Unique(..)) {
                        return Err(format!("line {}: {called} needs a writable slice for {x0}, but the part of {x} is read-only", arg.line));
                    }
                    let whole = Expr { line: arg.line, kind: ExprKind::Var(x.clone()) };
                    let from = slice(&whole, &self.lower.scope)?.slot;
                    let wide = theirs.wide.contains(j) || crate::lower::is_wide(from);
                    if wide && theirs.wide.contains(j) != crate::lower::is_wide(from) {
                        return no(arg.line, "a part of this slice as an argument");
                    }
                    let mut base = format!("(Var {from})");
                    if let (Some(fb), true) = (self.fb, from >= 40) {
                        let mut off = 0;
                        for (b, n, _, w) in &crate::lower::peek_array() {
                            if *b == from {
                                break;
                            }
                            off += crate::lower::bytes(*n, *w);
                        }
                        base = match off {
                            0 => format!("(Var {fb})"),
                            _ => format!("(Plus (Var {fb}) (Lit {off}))"),
                        };
                    }
                    let (lo_c, hi_c) = (number(lo, &self.lower.scope)?, number(hi, &self.lower.scope)?);
                    let lo_s = crate::lower::spec(lo, &self.lower.scope, false)?;
                    let hi_s = crate::lower::spec(hi, &self.lower.scope, false)?;
                    if matches!(theirs.before[x0], Place::Unique(..)) {
                        if !matches!(self.lower.scope.get(x), Some(Place::Unique(..))) {
                            return no(arg.line, "a part of a slice that may not be written, passed as &mut");
                        }
                        site.owns.push(((*j, from), (lo_s.clone(), hi_s.clone())));
                        if site.unique.is_none() {
                            site.unique = Some((*j, from));
                            upart = Some((lo_s.clone(), hi_s.clone()));
                        }
                        let mut inner = format!("(UPDATE (\\y. Dead) {j} Unique)");
                        for n in &theirs.shared {
                            site.drops += &format!("apply owned_drop \"{inner}\" \"{n}\"; ");
                            inner = format!("(UPDATE {inner} {n} Shared)");
                        }
                    }
                    let zero = matches!(lo.kind, ExprKind::Num(0)) && base == format!("(Var {from})");
                    let full = zero && matches!(&hi.kind, ExprKind::Len(v) if matches!(&v.kind, ExprKind::Var(y) if y == x));
                    let low = matches!(lo.kind, ExprKind::Num(0));
                    let pr = match (zero, self.fb.filter(|fb| low && base == format!("(Var {fb})"))) {
                        (true, _) => from,
                        (false, Some(fb)) if wide => fb,
                        _ => {
                            let pr = temp(&mut self.lower, arg.line)?;
                            match wide {
                                true => before.push(format!("(Assign {pr} (Plus {base} (Times (Lit 8) {lo_c})))")),
                                false => before.push(format!("(Assign {pr} (Plus {base} {lo_c}))")),
                            }
                            pr
                        }
                    };
                    let same = before.iter().find_map(|b: &String| {
                        let (reg, value) = b.strip_prefix("(Assign ")?.strip_suffix(')')?.split_once(' ')?;
                        (wide && low && value == hi_c && hi_c.starts_with("(Lit ")).then(|| reg.parse::<usize>().ok())?
                    });
                    let ready = match (zero, &hi.kind) {
                        (true, ExprKind::Len(v)) => slice(v, &self.lower.scope).ok().map(|s| s.slot + 1).filter(|r| *r < 40),
                        (true, ExprKind::Var(_)) => {
                            hi_c.strip_prefix("(Var ").and_then(|t| t.strip_suffix(')')).and_then(|t| t.parse::<usize>().ok())
                        }
                        _ => None,
                    };
                    let lr = match (full, ready) {
                        (true, _) => from + 1,
                        (_, Some(reg)) => reg,
                        _ if same.is_some() => same.unwrap_or_default(),
                        _ if wide && low && hi_c.starts_with("(Lit ") => {
                            let lr = temp(&mut self.lower, arg.line)?;
                            before.push(format!("(Assign {lr} {hi_c})"));
                            lr
                        }
                        _ => {
                            let lr = temp(&mut self.lower, arg.line)?;
                            before.push(format!("(Assign {lr} (Minus {hi_c} {lo_c}))"));
                            lr
                        }
                    };
                    site.slices.push((*j, from));
                    site.map = format!("(UPDATE (UPDATE {} {j} {pr}) {} {lr})", site.map, j + 1);
                    values.push(format!("(sq_of (s {lr}) (\\i. a {from} ({lo_s} + i)))"));
                    parts.push(Some((lo_s, hi_s)));
                }
                Place::Slice(j, _) | Place::Unique(j, _) => {
                    parts.push(None);
                    let from = slice(arg, &self.lower.scope)?.slot;
                    if theirs.wide.contains(j) != crate::lower::is_wide(from) {
                        return no(arg.line, "a slice whose elements are a different size");
                    }
                    if duo && matches!(theirs.before[x], Place::Unique(..)) && !theirs.wide.contains(j) {
                        return Err(format!(
                            "line {}: {called} writes two slices, so each one must be given as a part\n  hint: write &mut {x}[a..b]",
                            arg.line
                        ));
                    }
                    if matches!(theirs.before[x], Place::Unique(..)) {
                        if duo {
                            let hi = match crate::lower::peek_array().iter().find(|a| a.0 == from) {
                                Some(a) => a.1.to_string(),
                                None => crate::lower::spec(&Expr { line: arg.line, kind: ExprKind::Len(Box::new(arg.clone())) }, &self.lower.scope, false)?,
                            };
                            site.owns.push(((*j, from), ("0".to_string(), hi)));
                        }
                        site.unique = site.unique.or(Some((*j, from)));
                        let mut inner = format!("(UPDATE (\\y. Dead) {j} Unique)");
                        for n in &theirs.shared {
                            site.drops += &format!("apply owned_drop \"{inner}\" \"{n}\"; ");
                            inner = format!("(UPDATE {inner} {n} Shared)");
                        }
                    }
                    site.slices.push((*j, from));
                    let (mut pr, mut lr) = (from, from + 1);
                    if let (Some(fb), true) = (self.fb, from >= 40) {
                        let arrays = crate::lower::peek_array();
                        let mut off = 0;
                        let mut len = 0;
                        for (b, n, _, w) in &arrays {
                            if *b == from {
                                len = *n;
                                break;
                            }
                            off += crate::lower::bytes(*n, *w);
                        }
                        pr = match (off, spare.take()) {
                            (0, _) => fb,
                            (_, Some(reg)) => reg,
                            _ => temp(&mut self.lower, arg.line)?,
                        };
                        if off > 0 {
                            before.push(format!("(Assign {pr} (Plus (Var {fb}) (Lit {off})))"));
                        }
                        let text = format!("(Lit {len})");
                        lr = match before.iter().find_map(|b: &String| {
                            let (reg, value) = b.strip_prefix("(Assign ")?.strip_suffix(')')?.split_once(' ')?;
                            (value == text).then(|| reg.parse::<usize>().ok())?
                        }) {
                            Some(tmp) => tmp,
                            None => {
                                let tmp = temp(&mut self.lower, arg.line)?;
                                before.push(format!("(Assign {tmp} {text})"));
                                tmp
                            }
                        };
                    }
                    site.map = format!("(UPDATE (UPDATE {} {j} {pr}) {} {lr})", site.map, j + 1);
                    values.push(format!("(sq_of (l {from}) (a {from}))"));
                }
                Place::Param(j) => {
                    let text = number(arg, &self.lower.scope)?;
                    let reg = text.strip_prefix("(Var ").and_then(|t| t.strip_suffix(')'));
                    let from = match reg.and_then(|t| t.parse::<usize>().ok()) {
                        Some(from) => from,
                        None => match before.iter().find_map(|b: &String| {
                            let (reg, value) = b.strip_prefix("(Assign ")?.strip_suffix(')')?.split_once(' ')?;
                            (value == text && text.starts_with("(Lit ")).then(|| reg.parse::<usize>().ok())?
                        }) {
                            Some(tmp) => tmp,
                            None => {
                                let tmp = temp(&mut self.lower, arg.line)?;
                                before.push(format!("(Assign {tmp} {text})"));
                                tmp
                            }
                        },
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
        for (uj, u) in site.unique.iter().chain(site.owns.iter().map(|o| &o.0)) {
            if site.slices.iter().zip(&parts).any(|((j, from), p)| j != uj && from == u && (p.is_none() || upart.is_none())) {
                return Err(format!("line {}: the same slice is passed as both & and &mut", e.line));
            }
        }
        if many && !extended {
            let sel = self.lower.result;
            site.map = format!("(UPDATE {} 7 {sel})", site.map);
            bounds.insert(0, format!("s {sel} = {k} /\\ "));
        }
        let then = match site.unique {
            Some(_) if site.owns.len() >= crate::modular::MANY => {
                let mut froms: Vec<usize> = vec![];
                for ((_, from), _) in &site.owns {
                    if !froms.contains(from) {
                        froms.push(*from);
                    }
                }
                let mut map = "a".to_string();
                for from in froms {
                    let mut inner = format!("(a {from} i)");
                    for (k, ((_, f2), (lo, hi))) in site.owns.iter().enumerate().rev() {
                        if *f2 == from {
                            inner = format!("(COND ({lo} <= i /\\ i < {hi}) (sq_at (w {k}) (DIFF i {lo})) {inner})");
                        }
                    }
                    map = format!("(UPDATE {map} {from} (\\i. {inner}))");
                }
                format!("(\\v w. Q v {map})")
            }
            Some((_, from)) if upart.is_some() => {
                let (lo, hi) = upart.clone().unwrap_or_default();
                format!("(\\v w. Q v (UPDATE a {from} (\\i. COND ({lo} <= i /\\ i < {hi}) (sq_at w (DIFF i {lo})) (a {from} i))))")
            }
            Some((_, from)) => format!("(\\v w. Q v (UPDATE a {from} (sq_at w)))"),
            None => "(\\v. Q v a)".to_string(),
        };
        if self.descending {
            check_staged(&before, e.line)?;
        }
        site.call = format!("pel_{}_call {} {then}", import.name, values.join(" "));
        site.z = format!("{}{}", bounds.concat(), site.call);
        let mut text = format!("(Invoke (\\s l a Q. {}) {} {to})", site.z, site.map);
        for code in before.iter().rev() {
            text = format!("(Then (Run {code})\n  {text})");
        }
        self.lower.next = free;
        self.lower.wide = None;
        if many && !extended {
            text = format!("(Then (Run (Assign {} (Lit {k})))\n  {text})", self.lower.result);
        }
        event(Event::Call);
        SITES.with(|n| {
            n.borrow_mut().push(CallSite {
                extended,
                callee: import.name.clone(),
                k,
                n: self.imports.len(),
                slices: site.slices.clone(),
                unique: site.unique,
                owns: site.owns.iter().map(|o| o.0).collect(),
                drops: site.drops.clone(),
                parts: parts.clone(),
                used: site
                    .slices
                    .iter()
                    .flat_map(|(j, _)| [*j, j + 1])
                    .chain(site.numbers.iter().map(|(j, _)| *j))
                    .chain((many && !extended).then_some(7))
                    .collect(),
            })
        });
        crate::lower::note('c', e.line);
        self.sites.push(site);
        Ok(text)
    }

    fn temp(&mut self, line: u32) -> Res<usize> {
        if self.fb.is_none() {
            return self.lower.fresh(line);
        }
        let free = self.lower.next;
        let to = match self.lower.fresh(line) {
            Err(_) if self.lower.deep => self.lower.result,
            other => other?,
        };
        self.lower.next = free;
        Ok(to)
    }

    fn block(&mut self, body: &[Stmt], known: &[String]) -> Res<String> {
        let Some((first, rest)) = body.split_first() else { return Ok("(Run Skip)".into()) };
        match &first.kind {
            StmtKind::Assert(e) => {
                let fact = crate::lower::assertion(e, &self.lower.scope)?;
                event(Event::Assert);
                crate::lower::note('a', first.line);
                crate::lower::point(first.line, &self.lower.scope);
                let rest = self.block(rest, known)?;
                return Ok(format!("(Then (Run {fact})\n  {rest})"));
            }
            StmtKind::Let(_, x, _, e) => {
                if let ExprKind::Call(name, args) = &e.kind {
                    let Some(callee) = self.imports.iter().find(|(f, _)| f.name == *name).map(|p| p.0) else {
                        return no(e.line, &format!("a call to {name}"));
                    };
                    if self.lower.scope.contains_key(x) {
                        return no(first.line, &format!("the name {x}, which is already in use here,"));
                    }
                    if let [Stmt { kind: StmtKind::Return(Expr { kind: ExprKind::Var(y), .. }), .. }] = rest {
                        if x == y {
                            let to = self.lower.result;
                            let call = self.invoke(e, args, to)?;
                            event(Event::Return);
                            crate::lower::note('r', rest[0].line);
                            return Ok(match self.lower.done {
                                Some(done) => format!("(Then {call}\n  (Run (Assign {done} (Lit 1))))"),
                                None => call,
                            });
                        }
                    }
                    let truth = kind(callee)? == "bool";
                    if !truth || self.lower.deep {
                        if let Some((b, k)) = self.lower.cell() {
                            let free = self.lower.next;
                            let to = self.temp(first.line)?;
                            let call = self.invoke(e, args, to)?;
                            self.lower.next = free;
                            self.lower.scope.insert(x.clone(), if truth { Place::TruthCell(b, k) } else { Place::Cell(b, k) });
                            return Ok(format!("(Then {call}\n  (Then (Run (Writeq {b} (Lit {k}) (Var {to})))\n  {}))", self.block(rest, known)?));
                        }
                    }
                    let to = self.lower.fresh(first.line)?;
                    crate::lower::named(to, x);
                    let call = self.invoke(e, args, to)?;
                    let place = if truth { Place::Truth(to) } else { Place::Local(to) };
                    self.lower.scope.insert(x.clone(), place);
                    return Ok(format!("(Then {call}\n  {})", self.block(rest, known)?));
                }
            }
            StmtKind::Array(x, n, wide) => {
                if self.lower.scope.contains_key(x) {
                    return no(first.line, &format!("the name {x}, which is already in use here,"));
                }
                if self.fb.is_some() {
                    let vid = 40 + 2 * crate::lower::peek_array().len();
                    if !crate::lower::array(vid, *n, x, *wide) {
                        return no(first.line, "more than 3072 bytes of stack arrays");
                    }
                    self.lower.scope.insert(x.clone(), Place::Unique(vid, format!("(a {vid})")));
                    return self.block(rest, known);
                }
                self.lower.next = self.lower.next.max(self.lower.peak);
                let base = self.lower.fresh(first.line)?;
                let len = self.lower.fresh(first.line)?;
                if !crate::lower::array(base, *n, x, *wide) {
                    return no(first.line, "more than 3072 bytes of stack arrays");
                }
                self.lower.scope.insert(x.clone(), Place::Unique(base, format!("(a {base})")));
                let rest = self.block(rest, known)?;
                return Ok(format!("(Then (Run (Assign {len} (Lit {n})))\n  {rest})"));
            }
            StmtKind::Call(name, args) if self.imports.iter().any(|(f, _)| f.name == *name) => {
                let e = Expr { line: first.line, kind: ExprKind::Call(name.clone(), args.clone()) };
                let free = self.lower.next;
                let to = self.temp(first.line)?;
                let call = self.invoke(&e, args, to)?;
                self.lower.next = free;
                return Ok(format!("(Then {call}\n  {})", self.block(rest, known)?));
            }
            StmtKind::Assign(x, e) if matches!(e.kind, ExprKind::Call(..)) => {
                let ExprKind::Call(name, args) = &e.kind else { return no(e.line, "this call") };
                let Some(callee) = self.imports.iter().find(|(f, _)| f.name == *name).map(|p| p.0) else {
                    return no(e.line, &format!("a call to {name}"));
                };
                if kind(callee)? == "bool" {
                    return no(first.line, "a bool call result stored in a number");
                }
                if let Some(Place::Cell(b, k)) = self.lower.scope.get(x).cloned() {
                    let free = self.lower.next;
                    let to = self.temp(first.line)?;
                    let call = self.invoke(e, args, to)?;
                    self.lower.next = free;
                    return Ok(format!("(Then {call}\n  (Then (Run (Writeq {b} (Lit {k}) (Var {to})))\n  {}))", self.block(rest, known)?));
                }
                let Some(Place::Local(to)) = self.lower.scope.get(x).cloned() else {
                    return no(first.line, "a call result stored in something that is not a local number");
                };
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
            StmtKind::If(c, yes, other) if needs_block(yes) || needs_block(other) || (may_return(first) && (self.splits > 0 || must_return(other))) => {
                let cond = test(c, &self.lower.scope)?;
                if must_return(other) && !yes.iter().any(may_return) {
                    let fact = spec(c, &self.lower.scope, false)?;
                    let (old, free) = (self.lower.scope.clone(), self.lower.next);
                    event(Event::Branch(fact.clone()));
                    let left = self.block(yes, known)?;
                    self.lower.scope = old.clone();
                    let tail = self.block(rest, known)?;
                    event(Event::Join);
                    (self.lower.scope, self.lower.next) = (old.clone(), free);
                    event(Event::Branch(format!("~({fact})")));
                    let right = self.block(other, known)?;
                    event(Event::Join);
                    (self.lower.scope, self.lower.next) = (old, free);
                    return Ok(format!("(Choose {cond}\n  (Then {left}\n  {tail})\n  {right})"));
                }
                if may_return(first) {
                    if !must_return(other) {
                        self.splits = self.splits.saturating_sub(1);
                    }
                    let mut left: Vec<Stmt> = yes.clone();
                    let mut right: Vec<Stmt> = other.clone();
                    if !must_return(yes) {
                        left.extend(rest.iter().cloned());
                    }
                    if !must_return(other) {
                        right.extend(rest.iter().cloned());
                    }
                    let fact = spec(c, &self.lower.scope, false)?;
                    let (old, free) = (self.lower.scope.clone(), self.lower.next);
                    event(Event::Branch(fact.clone()));
                    let left = self.block(&left, known)?;
                    event(Event::Join);
                    (self.lower.scope, self.lower.next) = (old.clone(), free);
                    event(Event::Branch(format!("~({fact})")));
                    let right = self.block(&right, known)?;
                    event(Event::Join);
                    (self.lower.scope, self.lower.next) = (old, free);
                    return Ok(format!("(Choose {cond}\n  {left}\n  {right})"));
                }
                let fact = spec(c, &self.lower.scope, false)?;
                let (old, free) = (self.lower.scope.clone(), self.lower.next);
                event(Event::Branch(fact.clone()));
                let left = self.block(yes, known)?;
                event(Event::Join);
                (self.lower.scope, self.lower.next) = (old.clone(), free);
                event(Event::Branch(format!("~({fact})")));
                let right = self.block(other, known)?;
                event(Event::Join);
                (self.lower.scope, self.lower.next) = (old, free);
                let tail = self.block(rest, known)?;
                return Ok(format!("(Then (Choose {cond}\n  {left}\n  {right})\n  {tail})"));
            }
            StmtKind::Return(_) => {
                event(Event::Return);
                return Ok(format!("(Run {})", self.lower.stmt(first, known, &[])?));
            }
            StmtKind::While(c, invariants, measure, body) if needs_block(body) || body.iter().any(may_return) => {
                if body.iter().any(crate::lower::may_break) {
                    return no(first.line, "a break inside a loop that makes calls");
                }
                let returns = self.lower.done.filter(|_| body.iter().any(may_return));
                let mut cond = test(c, &self.lower.scope)?;
                let mut facts = self.lower.frame.clone();
                facts.extend(known.iter().cloned());
                let mut own: Vec<String> = self.lower.done.iter().map(|d| format!("s {d} = 0")).collect();
                let (kept, ghost) = crate::lower::ghost_split(invariants, &self.lower.scope)?;
                own.extend(kept);
                let own = crate::lower::join(&own, "/\\", "T");
                facts.push(match returns {
                    Some(done) => format!("({own} \\/ s {done} = 1 /\\ {})", self.exit),
                    None => own.clone(),
                });
                let mut measure = spec(measure, &self.lower.scope, true)?;
                let mut whole = vec![own.clone()];
                whole.extend(known.iter().cloned());
                crate::lower::note('l', first.line);
                crate::lower::head(first.line, &self.lower.scope);
                crate::lower::record_loop(crate::lower::join(&whole, "/\\", "T"), measure.clone(), returns.map(|d| (d, self.lower.result)), ghost);
                if let Some(done) = returns {
                    cond = format!("(And (Equal (Var {done}) (Lit 0)) {cond})");
                    measure = format!("(if s {done} = 1 then 0 else {measure} + 1)");
                }
                let old = self.lower.scope.clone();
                let inner = self.block(body, known)?;
                crate::lower::point(first.line, &self.lower.scope);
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

fn needs_block(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) => matches!(e.kind, ExprKind::Call(..)),
        StmtKind::Call(..) | StmtKind::Array(..) => true,
        StmtKind::If(_, a, b) => needs_block(a) || needs_block(b),
        StmtKind::While(_, _, _, b) => needs_block(b),
        _ => false,
    })
}

pub fn caller(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> Res<String> {
    let reset = || {
        let _ = (take_events(), take_sites(), crate::lower::take_loops(), crate::lower::take_lines(), crate::lower::take_names(), crate::lower::take_stops());
    };
    let short = |e: &String| e.contains("not enough registers");
    match lowered(face, theirs, items, 0, 0) {
        Err(e) if short(&e) => {
            reset();
            if crate::sepgen::chosen() && (crate::opt::wide_homes() || std::env::var("PEL_HIGH_REGS").as_deref() == Ok("1")) {
                crate::lower::set_high(true);
                let wide = lowered(face, theirs, items, 0, 0);
                let used = crate::lower::high_used();
                crate::lower::set_high(false);
                match wide {
                    Ok(text) if !(used && text.contains("(Invoke ")) => return Ok(text),
                    _ => reset(),
                }
            }
            match lowered(face, theirs, items, 1, 0) {
                Err(e) if short(&e) => {
                    let mut temps = 0;
                    loop {
                        reset();
                        match lowered(face, theirs, items, 2, temps) {
                            Err(e) if e.starts_with("pel: temps ") => match e[11..].parse::<usize>() {
                                Ok(n) if n > temps => temps = n,
                                _ => return Err(e),
                            },
                            Err(e) if short(&e) => break,
                            other => return other,
                        }
                    }
                    let mut temps = 0;
                    let mut mode = 3;
                    loop {
                        reset();
                        match lowered(face, theirs, items, mode, temps) {
                            Err(e) if e.starts_with("pel: temps ") => match e[11..].parse::<usize>() {
                                Ok(n) if n > temps => temps = n,
                                _ => return Err(e),
                            },
                            Err(e) if short(&e) && (mode == 3 || mode == 4 && crate::sepgen::chosen()) => {
                                mode += 1;
                                temps = 0;
                            }
                            other => return other,
                        }
                    }
                }
                other => other,
            }
        }
        other => other,
    }
}

struct Sx {
    a: usize,
    b: usize,
    kids: Vec<Sx>,
}

fn sx(t: &str, i: &mut usize) -> Res<Sx> {
    let bytes = t.as_bytes();
    while *i < bytes.len() && bytes[*i].is_ascii_whitespace() {
        *i += 1;
    }
    let a = *i;
    if *i >= bytes.len() {
        return Err("pel: the code text ends early".into());
    }
    if bytes[*i] != b'(' {
        while *i < bytes.len() && !bytes[*i].is_ascii_whitespace() && bytes[*i] != b'(' && bytes[*i] != b')' {
            *i += 1;
        }
        return Ok(Sx { a, b: *i, kids: vec![] });
    }
    *i += 1;
    let mut kids = vec![];
    loop {
        while *i < bytes.len() && bytes[*i].is_ascii_whitespace() {
            *i += 1;
        }
        if *i >= bytes.len() {
            return Err("pel: the code text ends early".into());
        }
        if bytes[*i] == b')' {
            *i += 1;
            return Ok(Sx { a, b: *i, kids });
        }
        kids.push(sx(t, i)?);
    }
}

struct Loosen<'a> {
    t: &'a str,
    fb: usize,
    spare: &'a [usize],
    arrays: Vec<(usize, usize, String, bool)>,
    stores: Vec<usize>,
    need: usize,
    relative: bool,
}

impl Loosen<'_> {
    fn raw(&self, n: &Sx) -> &str {
        &self.t[n.a..n.b]
    }

    fn head(&self, n: &Sx) -> &str {
        match n.kids.first() {
            Some(k) if k.kids.is_empty() => self.raw(k),
            _ => "",
        }
    }

    fn slot(&self, n: &Sx) -> Option<usize> {
        self.raw(n).parse::<usize>().ok().filter(|v| *v >= 40)
    }

    fn vids(&self, n: &Sx, out: &mut Vec<usize>) {
        if ["Read", "Readq", "Write", "Writeq"].contains(&self.head(n)) {
            if let Some(v) = n.kids.get(1).and_then(|k| self.slot(k)).filter(|v| *v > 40) {
                if !self.relative && !out.contains(&v) {
                    out.push(v);
                }
            }
        }
        if self.head(n).starts_with('\\') {
            return;
        }
        n.kids.iter().for_each(|k| self.vids(k, out));
    }

    fn offset(&self, v: usize) -> usize {
        let mut off = 0;
        for (b, n, _, w) in &self.arrays {
            if *b == v {
                break;
            }
            off += crate::lower::bytes(*n, *w);
        }
        off
    }

    fn place(&self, v: usize) -> String {
        let off = self.offset(v);
        match off {
            0 => format!("(Var {})", self.fb),
            _ => format!("(Plus (Var {}) (Lit {off}))", self.fb),
        }
    }

    fn pick(&mut self, nodes: &[&Sx]) -> Vec<(usize, usize)> {
        let mut found = vec![];
        nodes.iter().for_each(|n| self.vids(n, &mut found));
        self.need = self.need.max(found.len());
        found.iter().enumerate().map(|(i, v)| (*v, self.spare.get(i).copied().unwrap_or(0))).collect()
    }

    fn held(&mut self, n: &Sx) -> Vec<(usize, usize)> {
        let mut found = vec![];
        self.vids(n, &mut found);
        let base = self.need;
        self.need += found.len();
        found.iter().enumerate().map(|(i, v)| (*v, self.spare.get(base + i).copied().unwrap_or(0))).collect()
    }

    fn reg(&self, n: &Sx, map: &[(usize, usize)]) -> String {
        match self.slot(n) {
            Some(40) => self.fb.to_string(),
            Some(v) => map.iter().find(|m| m.0 == v).map(|m| m.1).unwrap_or(0).to_string(),
            None => self.raw(n).to_string(),
        }
    }

    fn exp(&self, n: &Sx, map: &[(usize, usize)]) -> String {
        if n.kids.is_empty() || self.head(n).starts_with('\\') {
            return self.raw(n).to_string();
        }
        let head = self.head(n);
        if head == "Len" {
            if let Some(v) = self.slot(&n.kids[1]) {
                let len = self.arrays.iter().find(|a| a.0 == v).map(|a| a.1).unwrap_or(0);
                return format!("(Lit {len})");
            }
        }
        let slotted = ["Read", "Readq", "Write", "Writeq"].contains(&head);
        if slotted && self.relative {
            if let Some(v) = self.slot(&n.kids[1]).filter(|v| *v > 40) {
                let stride = if head.ends_with('q') { 8 } else { 1 };
                let delta = self.offset(v) / stride;
                let subscript = &n.kids[2];
                let index = match self.head(subscript) {
                    "Lit" => self.raw(&subscript.kids[1]).parse::<usize>().ok().and_then(|i| i.checked_add(delta)),
                    _ => None,
                };
                let offset = match index {
                    Some(i) => format!("(Lit {i})"),
                    None => format!("(Plus (Lit {delta}) {})", self.exp(subscript, map)),
                };
                let value = n.kids.get(3).map(|x| format!(" {}", self.exp(x, map))).unwrap_or_default();
                return format!("({head} {} {offset}{value})", self.fb);
            }
        }
        let parts: Vec<String> = n
            .kids
            .iter()
            .enumerate()
            .map(|(i, k)| if slotted && i == 1 { self.reg(k, map) } else { self.exp(k, map) })
            .collect();
        format!("({})", parts.join(" "))
    }

    fn com(&mut self, n: &Sx) -> Res<String> {
        let head = self.head(n).to_string();
        let k = &n.kids;
        match head.as_str() {
            "Assign" | "Write" | "Writeq" => {
                let map = self.pick(&[n]);
                if head != "Assign" {
                    self.stores.push(self.raw(&k[1]).parse::<usize>().map_err(|_| "pel: a store without a slot")?);
                }
                let mut text = self.exp(n, &map);
                for (v, t) in map.iter().rev() {
                    text = format!("(Seq (Assign {t} {}) {text})", self.place(*v));
                }
                Ok(text)
            }
            "Seq" => Ok(format!("(Seq {} {})", self.com(&k[1])?, self.com(&k[2])?)),
            "If" => {
                let map = self.pick(&[&k[1]]);
                let mut text = format!("(If {} {} {})", self.exp(&k[1], &map), self.com(&k[2])?, self.com(&k[3])?);
                for (v, t) in map.iter().rev() {
                    text = format!("(Seq (Assign {t} {}) {text})", self.place(*v));
                }
                Ok(text)
            }
            "While" => {
                let inner = self.com(&k[4])?;
                let map = self.held(&k[1]);
                let mut text = format!("(While {} {} {} {inner})", self.exp(&k[1], &map), self.raw(&k[2]), self.raw(&k[3]));
                for (v, t) in map.iter().rev() {
                    text = format!("(Seq (Assign {t} {}) {text})", self.place(*v));
                }
                Ok(text)
            }
            _ => {
                let mut found = vec![];
                self.vids(n, &mut found);
                match found.is_empty() {
                    true => Ok(self.exp(n, &[])),
                    false => Err("there are not enough registers (a local array is used in a way that needs one)".into()),
                }
            }
        }
    }

    fn prog(&mut self, n: &Sx) -> Res<String> {
        let head = self.head(n).to_string();
        let k = &n.kids;
        match head.as_str() {
            "Run" => Ok(format!("(Run {})", self.com(&k[1])?)),
            "Then" => Ok(format!("(Then {}\n  {})", self.prog(&k[1])?, self.prog(&k[2])?)),
            "Choose" => {
                let map = self.pick(&[&k[1]]);
                let mut text = format!("(Choose {}\n  {}\n  {})", self.exp(&k[1], &map), self.prog(&k[2])?, self.prog(&k[3])?);
                for (v, t) in map.iter().rev() {
                    text = format!("(Then (Run (Assign {t} {}))\n  {text})", self.place(*v));
                }
                Ok(text)
            }
            "Loop" => {
                let inner = self.prog(&k[4])?;
                let map = self.held(&k[1]);
                let mut text = format!("(Loop {}\n  {}\n  {}\n  {inner})", self.exp(&k[1], &map), self.raw(&k[2]), self.raw(&k[3]));
                for (v, t) in map.iter().rev() {
                    text = format!("(Then (Run (Assign {t} {}))\n  {text})", self.place(*v));
                }
                Ok(text)
            }
            _ => Ok(self.raw(n).to_string()),
        }
    }
}

fn loosen(code: &str, fb: usize, spare: &[usize], relative: bool) -> Res<String> {
    let mut at = 0;
    let tree = sx(code, &mut at)?;
    let mut l = Loosen { t: code, fb, spare, arrays: crate::lower::peek_array(), stores: vec![], need: 0, relative };
    let text = l.prog(&tree)?;
    if l.need > spare.len() {
        return Err(format!("pel: temps {}", l.need));
    }
    crate::lower::set_loose(Some((fb, l.stores)));
    Ok(text)
}

fn lets(body: &[Stmt]) -> usize {
    body.iter()
        .map(|s| match &s.kind {
            StmtKind::Let(..) => 1,
            StmtKind::If(_, a, b) => lets(a) + lets(b),
            StmtKind::While(_, _, _, b) => lets(b),
            _ => 0,
        })
        .sum()
}

fn lowered(face: &[Item], theirs: &[Vec<Item>], items: &[Item], mode: u8, temps: usize) -> Res<String> {
    let (spill, loose, deep) = (mode >= 1, mode >= 2, mode >= 3);
    crate::lower::set_loose(None);
    let _ = (crate::lower::take_heads(), crate::lower::take_points());
    let _ = crate::lower::take_array();
    let f = declared(face)?;
    let mut imports = vec![];
    for t in theirs.iter().filter(|t| t.iter().any(|i| matches!(i, Item::Fn(f) if !f.ghost))) {
        let import = declared(t)?;
        if imports.iter().any(|(i, _): &(&FnDef, Signature)| i.name == import.name) {
            return no(import.line, "the same library function twice");
        }
        imports.push((import, signature(import)?));
    }
    let g = narrow(f)?;
    let impl_fn = implementation(f, items)?;
    let splits = if impl_fn.checks.is_empty() { 0 } else { 8 };
    let body = impl_fn.body.clone().unwrap_or_default();
    let name = format!("pel_{}", f.name);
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
        cells: None,
        pool: None,
        wide: None,
        deep,
    };
    let outs: String = mutables(f, &g).iter().map(|(n, x)| format!(" (sq_of {} (a {n}))", crate::lower::sq_len(x))).collect();
    let exit = match f.reads.is_some() || f.writes {
        true => "T".to_string(),
        false => post(f, &format!("{}{outs}", g.args.join(" ")), &format!("(s {reg})"))?,
    };
    let mut outer = Outer { lower, splits, imports, sites: vec![], exit, fb: None, descending: mode >= 4 };
    outer.lower.fresh(f.line)?;
    if loop_returns(&body) && !deep {
        outer.lower.done = Some(outer.lower.fresh(f.line)?);
    }
    let mut room = None;
    let mut spare = vec![];
    let mut entry: Vec<String> = vec![];
    let mut donated = 0;
    if loose {
        outer.fb = Some(outer.lower.fresh(f.line)?);
        crate::lower::set_loose(Some((outer.fb.unwrap_or(0), vec![])));
        spare = (0..temps.min(9 - reg - 1)).map(|i| 9 - i).collect();
        let held: Vec<(String, usize)> = match deep {
            true => f.params.iter().filter_map(|(x, _)| match g.inside.get(x) {
                Some(Place::Param(n)) => Some((x.clone(), *n)),
                _ => None,
            }).collect(),
            false => vec![],
        };
        if temps > spare.len() + held.len() {
            return Err(format!("line {}: there are not enough registers for {temps} temporaries", f.line));
        }
        let cap = (lets(&body) + held.len()).clamp(1, 380);
        if !crate::lower::array(40, cap, "pel__cells", true) {
            return no(f.line, "more than 3072 bytes of stack arrays");
        }
        outer.lower.cells = Some((40, held.len(), cap));
        for (k, (x, n)) in held.iter().enumerate() {
            outer.lower.scope.insert(x.clone(), Place::Cell(40, k));
            let old = format!("s {n} = v_{x}");
            for fact in outer.lower.frame.iter_mut() {
                if *fact == old {
                    *fact = format!("((a 40) {k}) = v_{x}");
                }
            }
            entry.push(format!("(Writeq 40 (Lit {k}) (Var {n}))"));
        }
        if deep {
            let mut names: Vec<_> = held.iter().map(|h| h.1).collect();
            donated = (temps - spare.len()).min(names.len());
            spare.extend(names.drain(names.len() - donated..));
            outer.lower.pool = Some((outer.lower.next, names));
            if loop_returns(&body) {
                outer.lower.done = Some(outer.lower.fresh(f.line)?);
            }
        }
    } else if spill {
        let base = outer.lower.fresh(f.line)?;
        let len = outer.lower.fresh(f.line)?;
        let cap = lets(&body).clamp(1, 380);
        if !crate::lower::array(base, cap, "pel__cells", true) {
            return no(f.line, "more than 3072 bytes of stack arrays");
        }
        outer.lower.cells = Some((base, 0, cap));
        room = Some((len, cap));
    }
    let mut code = outer.block(&body, &[])?;
    if let Some((len, cap)) = room {
        code = format!("(Then (Run (Assign {len} (Lit {cap})))\n  {code})");
    }
    if let Some(done) = outer.lower.done {
        code = format!("(Then (Run (Assign {done} (Lit 0)))\n  {code})");
    }
    for w in entry.iter().rev() {
        code = format!("(Then (Run {w})\n  {code})");
    }
    if let Some(fb) = outer.fb {
        code = loosen(&code, fb, &spare, mode == 5)?;
        let top = crate::lower::top_name().unwrap_or(fb).max(fb);
        if top + temps - donated >= 10 {
            return Err(format!("line {}: there are not enough registers", f.line));
        }
    }
    let (args, list) = (g.args.join(" "), &g.list);
    let slices: Vec<String> = g.shared.iter().chain(&g.unique).map(|n| format!("x = {n}")).collect();
    let perms = perms_of(&g);
    let mut out = private(items, &known)?;
    let mut add = |text: String| {
        out += &text;
        out += "\n\n";
    };
    let mut code = code;
    for (_, n, x, _) in crate::lower::peek_array() {
        code = code.replace(&crate::lower::sq_len(&x), &n.to_string());
    }
    add(format!("define {name}_prog{list} =\n  {code};"));
    add(format!("define {name}_perms = {perms};"));
    add(format!("define {name}_slices x = ({});", if slices.is_empty() { "F".to_string() } else { slices.join(" \\/ ") }));
    let arrays = crate::lower::peek_array();
    let whole = match arrays.is_empty() {
        false => {
            let mut body = format!("(pcomp ({name}_prog {args}))");
            let mut at = crate::lower::area(&arrays);
            if let Some(fb) = outer.fb {
                body = format!("(Cons (Spadd {fb} 96) {body})");
            } else {
                for (base, n, _, wide) in arrays.iter().rev() {
                    at -= crate::lower::bytes(*n, *wide);
                    body = format!("(Cons (Spadd {base} {}) {body})", 96 + at);
                }
            }
            format!("afunc {body} {reg} {}", crate::lower::area(&arrays))
        }
        true => format!("pfunc ({name}_prog {args}) {reg}"),
    };
    add(format!(
        "evaluate {name}_code {name}_compiled = {whole}\n  \
         [pfunc_def, afunc_def, {name}_prog_def, call_code_def, save_regs_def, arg_regs_def, asrc_def, back_regs_def, \
         frame_regs_def, UPDATE_def, back_diff, WORD_def];"
    ));
    add(format!(
        "compute {name}_machine = assemble {name}_code [{name}_code_def, Low_def, Lsri_def, Lsli_def, Addw_def, Fmd_def, Fmx_def, Fad_def, Fml_def, split_word_def];"
    ));
    add(format!("evaluate {name}_size {name}_sized = size {name}_code [size_block, {name}_code_def];"));
    let decode = crate::lower::DECODE;
    add(format!(
        "theorem {name}_installed: !mem p.\n  aligned p /\\ loaded {name}_machine mem p ==> \
         installed {name}_code (fetch mem) p\nproof\n  unfold [{name}_machine_def, {name}_code_def]\n  \
         repeat {{\n    {decode}\n  }}\n  \
         intro; apply load_nil >> assumption\nqed"
    ));
    Ok(out)
}

#[derive(Clone)]
struct Node {
    eight_args: bool,
    module: String,
    spec: String,
    area: usize,
    deep: usize,
    cyc: bool,
    ev: bool,
    conv: Option<String>,
    kids: Vec<Node>,
    framed: bool,
}

impl Node {
    fn extended_selector(&self) -> bool {
        self.kids.len() > 1 && self.kids.iter().any(|kid| kid.eight_args)
    }
}

fn conv_of(spec: &str) -> (&str, Option<String>) {
    match spec.split_once('#') {
        Some((s, c)) => (s, Some(format!("({})", c.replace('{', "(").replace('}', ")").replace(';', ",")))),
        None => (spec, None),
    }
}

fn area_of(spec: &str) -> (String, usize, usize, bool, bool) {
    let (spec, ev) = match spec.strip_suffix('!') {
        Some(s) => (s, true),
        None => (spec, false),
    };
    let (spec, cyc) = match spec.strip_suffix('@') {
        Some(s) => (s, true),
        None => (spec, false),
    };
    let (spec, deep) = match spec.split_once('*') {
        Some((s, d)) => (s, d.parse().unwrap_or(0)),
        None => (spec, 0),
    };
    match spec.split_once('+') {
        Some((s, a)) => (s.to_string(), a.parse().unwrap_or(0), deep, cyc, ev),
        None => (spec.to_string(), 0, deep, cyc, ev),
    }
}

fn tree_parse(text: &str) -> Res<(Node, &str)> {
    let end = text.find(['(', ',', ')']).unwrap_or(text.len());
    let (head, mut rest) = text.split_at(end);
    let (module, spec) = head.trim().split_once(':').ok_or_else(|| format!("{head} should look like module:interface"))?;
    let (spec, conv) = conv_of(spec);
    let framed = spec.contains('+');
    let (spec, area, deep, cyc, ev) = area_of(spec);
    let mut node = Node { eight_args: false, module: module.into(), spec, area, deep, cyc, ev, conv, kids: vec![], framed };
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
        let (spec, conv) = conv_of(spec);
        let framed = spec.contains('+');
        let (spec, area, deep, cyc, ev) = area_of(spec);
        nodes.push(Node { eight_args: false, module: module.into(), spec, area, deep, cyc, ev, conv, kids, framed });
    }
    nodes.pop().ok_or_else(|| "there is nothing to link".into())
}

static OPENS: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

pub(crate) fn set_open(names: Vec<String>) {
    if let Ok(mut o) = OPENS.lock() {
        *o = names;
    }
}

fn open_node(n: &Node) -> bool {
    n.ev && OPENS.lock().map(|o| o.iter().any(|x| *x == n.spec)).unwrap_or(false)
}

fn xnode(n: &Node) -> bool {
    open_node(n) && n.kids.iter().any(open_node)
}

#[derive(Clone)]
struct Layout {
    label: String,
    code: String,
    items: Vec<(String, String)>,
    pos: String,
    defs: String,
    proof: String,
    modules: Vec<String>,
    sels: usize,
    backs: Vec<String>,
    depth: usize,
}

impl Layout {
    fn size(node: &Node) -> String {
        if share::is(node) {
            return "pel_far".into();
        }
        let mut parts = vec![format!("{}_size", node.module)];
        if node.deep > 0 || node.cyc {
            for k in &node.kids {
                parts.extend(["12".to_string(), Layout::size(k)]);
            }
            parts.push("4".into());
            return parts.join(" + ");
        }
        match node.kids.len() {
            0 => {}
            1 if node.ev => parts.push(Layout::size(&node.kids[0])),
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

    fn selector(&mut self, kid: &Node, extended: bool) -> (String, String) {
        let slot = if extended { 8 } else { 7 };
        let code = self.code.clone();
        let k = self.sels;
        self.sels += 1;
        let label = self.label.clone();
        let sz = Layout::size(kid);
        self.defs += &format!(
            "define {label}_c{k} = Cons (Cbz {slot} 12) (Cons (Subi {slot} {slot} 1) (Cons (Branch (4 + ({sz}))) Nil));\n\n\
             compute {label}_s{k} = assemble {label}_c{k} [{label}_c{k}_def, Low_def, Lsri_def, Lsli_def, Addw_def, Fmd_def, Fmx_def, Fad_def, Fml_def, {}split_word_def];\n\n\
             theorem {label}_s{k}_bytes: blen {label}_s{k} = 12\nproof simp [{label}_s{k}_def] qed\n\n\
             theorem {label}_s{k}_installed: !mem p. aligned p /\\ loaded {label}_s{k} mem p ==> \
             installed {label}_c{k} (fetch mem) p\nproof\n  unfold [{label}_s{k}_def, {label}_c{k}_def{}]\n  \
             repeat {{\n    {}\n  }}\n  intro; apply load_nil >> assumption\nqed\n\n",
            size_defs(kid),
            match size_defs(kid).trim_end_matches(", ") {
                "" => String::new(),
                d => format!(", {d}"),
            },
            crate::lower::DECODE
        );
        let at = self.put(format!("{label}_s{k}"), "12");
        self.proof += &format!(
            "  have \"installed {label}_c{k} {code} ({at})\"\n    \
             {{ apply installed_within {{ apply {label}_s{k}_installed >> assumption }} {{ arith }} {{ simp [{label}_c{k}_def]; arith }} }}\n  \
             have \"installed (Cons (Cbz {slot} 12) (Cons (Subi {slot} {slot} 1) (Cons (Branch (4 + ({sz}))) Nil))) {code} ({at})\"\n    \
             {{ have t \"installed {label}_c{k} {code} ({at})\" {{ assumption }}; unfold_at t [{label}_c{k}_def]; assumption }}\n  \
             have \"aligned ({at} + 4)\" {{ apply aligned_next; assumption }}\n  \
             have \"aligned ({at} + 4 + 4)\" {{ apply aligned_next; assumption }}\n  \
             have \"aligned ({at} + 12)\" {{ have e \"{at} + 12 = {at} + 4 + 4 + 4\" {{ arith }}; rewrite [e]; apply aligned_next; assumption }}\n"
        );
        (at, sz)
    }

    fn lay_cyc(&mut self, node: &Node, root_at: &str, root: &Node, var: &str, level: usize) -> Res<(String, usize, String, (String, usize))> {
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
        let (me, top) = (format!("pel_{}", node.spec), format!("pel_{}", root.spec));
        let v = format!("e{level}");
        let mut sels = vec![];
        let mut low: (String, usize) = ("0".into(), 0);
        let mut extra = 0;
        let mut snippets: Vec<Option<(String, String)>> = vec![];
        for kid in &node.kids {
            let (sel_at, sz) = self.selector(kid, false);
            let kid_at = self.pos.clone();
            if kid.cyc {
                let (snippet, frame, fr, floor) = self.lay_cyc(kid, root_at, root, &v, level + 1)?;
                if floor.1 > low.1 {
                    low = floor;
                }
                extra = extra.max(frame);
                snippets.push(Some((snippet, fr)));
                sels.push((sel_at, sz, kid_at, format!("pel_{}_writes", kid.spec), format!("(pel_{}_specd {v})", kid.spec), String::new()));
                continue;
            }
            let got = self.lay_low(kid)?;
            if got.1 > low.1 {
                low = got.clone();
            }
            snippets.push(None);
            sels.push((sel_at, sz, kid_at, format!("pel_{}_writes", kid.spec), format!("pel_{}_spec", kid.spec), got.0));
        }
        let np = match extra {
            0 => "n".to_string(),
            e => format!("(n + {e})"),
        };
        let span = self.pos.strip_prefix(&format!("{root_at} + ")).ok_or("link: a position that does not follow its caller")?.to_string();
        let n = self.backs.len();
        let back = format!("{}_b{n}", self.label);
        self.backs.push(back.clone());
        self.defs += &format!(
            "evaluate {back}_code {back}_made = Cons (Branch (BACK ({span}))) Nil [{}back_diff, WORD_def];\n\n\
             compute {back} = assemble {back}_code [{back}_code_def, split_word_def];\n\n\
             theorem {back}_len: blen {back} = 4\nproof simp [{back}_def] qed\n\n\
             theorem {back}_installed: !mem p. aligned p /\\ loaded {back} mem p ==> \
             installed (Cons (Branch (BACK ({span}))) Nil) (fetch mem) p\nproof\n  rewrite [{back}_made]\n  \
             unfold [{back}_def, {back}_code_def]\n  repeat {{\n    {}\n  }}\n  intro; apply load_nil >> assumption\nqed\n\n",
            size_defs(root),
            crate::lower::DECODE
        );
        let stub = self.put(back.clone(), "4");
        self.proof += &format!(
            "  have \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({stub})\"\n    \
             {{ apply installed_within {{ apply {back}_installed >> assumption }} {{ arith }} {{ simp; arith }} }}\n  \
             have \"aligned ({stub} + 4)\" {{ apply aligned_next; assumption }}\n  \
             have bk{n} \"{stub} = {root_at} + ({span})\" {{ arith }}\n  \
             have \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({root_at} + ({span}))\"\n    \
             {{ assumption | {{ have t \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({stub})\" {{ assumption }}; unfold_at t [bk{n}]; assumption }} }}\n"
        );
        let own = match node.area {
            0 => "96".to_string(),
            a => format!("96 + {a}"),
        };
        let fr = match extra {
            0 => own.clone(),
            e => format!("{e} + {own}"),
        };
        let frame = extra + 96 + node.area;
        let mut step = String::new();
        for ((_, _, kid_at, kw, kspec, dk), snippet) in sels.iter().zip(&snippets) {
            if let Some((text, kfr)) = snippet {
                let grows = kspec.trim_start_matches('(').trim_end_matches(&format!(" {v})"));
                step += text;
                step += &format!(
                    "          have \"meets {code} ({kid_at}) {np} {kw} {kspec}\"\n            \
                     {{ assumption | {{ apply meets_deeper \"{code}\" \"{kid_at}\" \"n + {kfr}\" >> {{ assumption | arith | apply {grows}_grows }} }} }}\n"
                );
                continue;
            }
            step += &format!(
                "          have \"meets {code} ({kid_at}) {np} {kw} {kspec}\"\n            \
                 {{ apply meets_deeper \"{code}\" \"{kid_at}\" \"{dk}\" >> {{ assumption | arith | apply {kspec}_grows }} }}\n"
            );
        }
        step += &format!(
            "          have \"meets {code} ({stub}) n {top}_writes ({top}_specd {v})\"\n            \
             {{ {{ rewrite [bk{n}]; apply stub_back >> {{ assumption | arith }} }} | {{ apply stub_back >> {{ assumption | arith }} }} }}\n"
        );
        if extra > 0 {
            step += &format!(
                "          have \"meets {code} ({stub}) {np} {top}_writes ({top}_specd {v})\"\n            \
                 {{ apply meets_deeper \"{code}\" \"{stub}\" \"n\" >> {{ assumption | arith | apply {top}_specd_grows }} }}\n"
            );
        }
        let (mut ym, mut y, mut y_at) = (format!("{top}_writes"), format!("({top}_specd {v})"), stub.clone());
        for (sel_at, sz, kid_at, kw, kspec, _) in sels.iter().rev() {
            step += &format!(
                "          have \"meets {code} ({sel_at} + 12 + ({sz})) {np} {ym} {y}\"\n            \
                 {{ assumption | {{ have e0 \"{sel_at} + 12 + ({sz}) = {y_at}\" {{ arith }}; rewrite [e0]; assumption }} }}\n          \
                 have \"meets {code} ({sel_at} + 12) {np} {kw} {kspec}\" {{ assumption | {{ have e0 \"{sel_at} + 12 = {kid_at}\" {{ arith }}; rewrite [e0]; assumption }} }}\n          \
                 have \"meets {code} ({sel_at}) {np} (pickm {kw} {ym}) (pick {kspec} {y})\"\n            \
                 {{ have t \"selector ({sz}) {code} ({sel_at})\" {{ unfold [selector_def]; assumption }}\n              \
                 apply pick_meets \"{code}\" \"{sel_at}\" \"{sz}\" >> assumption | arith }}\n"
            );
            y = format!("(pick {kspec} {y})");
            ym = format!("(pickm {kw} {ym})");
            y_at = sel_at.clone();
        }
        let _ = (&ym, &y, &y_at);
        let snippet = format!(
            "    have \"meets {code} ({at}) (n + {fr}) {me}_writes ({me}_specd {var})\"\n      \
             {{ apply meets_kid \"{code}\" \"{root_at}\" \"{at}\" \"n\" \"n + {fr}\" \"{top}_writes\" \"{top}_specd\" \"{me}_writes\" \"{me}_specd\"\n        \
             {{ apply {me}_never }}\n        \
             {{ apply {top}_shrinks }}\n        \
             {{ intro_as \"{v}\"; intro\n{step}          \
             rewrite [arith_suc_add]; apply {me}_contract >> {{ assumption | arith }} }}\n        \
             {{ assumption }} }}\n"
        );
        Ok((snippet, frame, fr, low))
    }

    fn lay(&mut self, node: &Node) -> Res<(String, usize)> {
        if share::is(node) {
            return share::lay(self, node);
        }
        let at = self.pos.clone();
        let got = self.lay_meets(node)?;
        share::laid(node, &at, &got);
        if node.deep > 0 {
            self.proof += &format!(
                "  have \"meets2 (arm {c}) arm_std ({d}) pel_{s}_writes quiet (lift_z pel_{s}_spec) ({at})\" {{ apply lift2; assumption }}\n",
                c = self.code,
                d = got.0,
                s = node.spec
            );
        }
        Ok(got)
    }

    fn need(&self, node: &Node) -> Res<usize> {
        if !node.ev {
            return Ok(self.clone().lay(node)?.1);
        }
        let mut d = 0;
        for k in &node.kids {
            d = d.max(self.need(k)?);
        }
        Ok(if node.kids.is_empty() && !node.framed { 0 } else { d + 96 + node.area })
    }

    fn lay_evx(&mut self, node: &Node, want: usize, x: bool) -> Res<(String, String, String)> {
        let nox = crate::sepgen::sepev::nox();
        let code = self.code.clone();
        let cv = "tlog (sys_conv lo hi m0)";
        let w = format!("pel_{}_writes", node.spec);
        let s = format!("pel_{}_spec", node.spec);
        let at = self.pos.clone();
        if !node.ev {
            let (d, n) = self.lay(node)?;
            if n < want {
                self.proof += &format!("  have \"meets2 (arm {code}) arm_std {want} {w} quiet (lift_z {s}) ({at})\" {{ apply deeper2 \"{code}\" \"{at}\" \"{d}\" >> {{ assumption | arith | apply {s}_grows }} }}\n");
            } else if d != want.to_string() {
                self.proof += &format!("  have \"meets2 (arm {code}) arm_std {want} {w} quiet (lift_z {s}) ({at})\" {{ have k \"meets2 (arm {code}) arm_std ({d}) {w} quiet (lift_z {s}) ({at})\" {{ assumption }}; have e \"{d} = {want}\" {{ arith }}; unfold_at k [e]; assumption }}\n");
            }
            let z = format!("(liftq {s})");
            self.proof += &format!("  have \"meets2 {cv} {want} {w} anyl {z} ({at})\" {{ apply tlog_lift; apply low2; assumption }}\n");
            if x {
                self.proof += &format!("  have \"meets2x {cv} {want} {w} anyl {z} {nox} ({at})\" {{ apply meets2_x; assumption }}\n");
            }
            return Ok((w, z, nox));
        }
        if open_node(node) && !x && self.depth > 0 {
            return Err(format!("{} may not return but its caller must return", node.spec));
        }
        self.depth += 1;
        let m = node.module.clone();
        if !self.modules.contains(&m) {
            self.modules.push(m.clone());
        }
        let at = self.put(format!("{m}_machine"), &format!("{m}_size"));
        self.proof += &format!("  have \"aligned ({at} + {m}_size)\" {{ note t aligned_size \"{m}_code\" \"{at}\"; unfold_at t [{m}_sized]; assumption }}\n");
        let d = match node.kids.is_empty() && !node.framed {
            true => want.to_string(),
            false => {
                let below = want.checked_sub(96 + node.area).ok_or("the depth of a call is too small")?;
                if !node.kids.is_empty() {
                    self.block_evx(&node.kids, below, xnode(node), node.extended_selector())?;
                }
                match node.area {
                    0 => format!("{below} + 96"),
                    a => format!("{below} + 96 + {a}"),
                }
            }
        };
        let al = format!("pel_{}_allowed", node.spec);
        let same = match d == want.to_string() {
            true => String::new(),
            false => format!("have e \"{d} = {want}\" {{ arith }}; unfold_at k [e]; "),
        };
        self.depth -= 1;
        if open_node(node) {
            let ex = crate::sepgen::sepev::exit_of(&node.spec);
            self.proof += &format!(
                "  have \"meets2x {cv} {want} {w} {al} {s} {ex} ({at})\" {{ have k \"meets2x {cv} ({d}) {w} {al} {s} {ex} ({at})\" {{ apply {m}_accepted >> {{ assumption | arith }} }}; {same}assumption }}\n  \
                 have \"meets2x {cv} {want} {w} anyl {s} {ex} ({at})\" {{ apply meets2x_anyl \"tlog\" \"sys_conv lo hi m0\" \"{want}\" \"{w}\" \"{al}\"; assumption }}\n"
            );
            return Ok((w, s, ex));
        }
        self.proof += &format!(
            "  have \"meets2 {cv} {want} {w} {al} {s} ({at})\" {{ have k \"meets2 {cv} ({d}) {w} {al} {s} ({at})\" {{ apply {m}_accepted >> {{ assumption | arith }} }}; {same}assumption }}\n  \
             have \"meets2 {cv} {want} {w} anyl {s} ({at})\" {{ apply meets2_anyl \"tlog\" \"sys_conv lo hi m0\" \"{want}\" \"{w}\" \"{al}\"; assumption }}\n"
        );
        if x {
            self.proof += &format!("  have \"meets2x {cv} {want} {w} anyl {s} {nox} ({at})\" {{ apply meets2_x; assumption }}\n");
        }
        Ok((w, s, nox))
    }

    fn log(z: &str) -> String {
        if let Some((op, rest)) = ["pick2", "pick2_8"].iter().find_map(|op| z.strip_prefix(&format!("({op} ")).map(|rest| (op, rest))) {
            let inner = &rest[..rest.len() - 1];
            let mut depth = 0;
            let cut = inner
                .char_indices()
                .find(|(_, c)| {
                    match c {
                        '(' => depth += 1,
                        ')' => depth -= 1,
                        _ => {}
                    }
                    *c == ' ' && depth == 0
                })
                .map_or(inner.len(), |(i, _)| i);
            return format!("{{ apply {op}_log {} {} }}", Layout::log(&inner[..cut]), Layout::log(inner[cut..].trim()));
        }
        if z.starts_with("(liftq ") {
            return "{ apply liftq_log }".into();
        }
        format!("{{ apply {z}_log }}")
    }

    fn block_evx(&mut self, kids: &[Node], want: usize, x: bool, extended: bool) -> Res<(String, String, String)> {
        let cv = "tlog (sys_conv lo hi m0)";
        match kids {
            [] => Err("no callee".into()),
            [k] => self.lay_evx(k, want, x),
            [k, rest @ ..] => {
                let (mask, pick, exit, selector, link) = if extended {
                    ("pickm8", "pick2_8", "pickA8", "selector8", "tlog_pick8")
                } else {
                    ("pickm", "pick2", "pickA", "selector", "tlog_pick")
                };
                let (at, sz) = self.selector(k, extended);
                let code = self.code.clone();
                let (m1, z1, x1) = self.lay_evx(k, want, x)?;
                let next = self.pos.clone();
                let (m2, z2, x2) = self.block_evx(rest, want, x, extended)?;
                let (m, z) = (format!("({mask} {m1} {m2})"), format!("({pick} {z1} {z2})"));
                let xs = format!("({exit} {x1} {x2})");
                if x {
                    self.proof += &format!(
                        "  have \"{selector} ({sz}) {code} ({at})\" {{ unfold [{selector}_def]; assumption }}\n  \
                         have \"meets2x {cv} {want} {m2} anyl {z2} {x2} ({at} + 12 + ({sz}))\" {{ have k \"meets2x {cv} {want} {m2} anyl {z2} {x2} ({next})\" {{ assumption }}; have e \"{next} = {at} + 12 + ({sz})\" {{ arith }}; unfold_at k [e]; assumption }}\n  \
                         have \"meets2x {cv} {want} {m} anyl {z} {xs} ({at})\" {{ apply {link}x \"lo\" \"hi\" \"m0\" \"{at}\" \"{sz}\" >> {{ assumption | arith | {} | {} }} }}\n",
                        Layout::log(&z1),
                        Layout::log(&z2)
                    );
                    return Ok((m, z, xs));
                }
                self.proof += &format!(
                    "  have \"{selector} ({sz}) {code} ({at})\" {{ unfold [{selector}_def]; assumption }}\n  \
                     have \"meets2 {cv} {want} {m2} anyl {z2} ({at} + 12 + ({sz}))\" {{ have k \"meets2 {cv} {want} {m2} anyl {z2} ({next})\" {{ assumption }}; have e \"{next} = {at} + 12 + ({sz})\" {{ arith }}; unfold_at k [e]; assumption }}\n  \
                     have \"meets2 {cv} {want} {m} anyl {z} ({at})\" {{ apply {link} \"lo\" \"hi\" \"m0\" \"{at}\" \"{sz}\" >> {{ assumption | arith | {} | {} }} }}\n",
                    Layout::log(&z1),
                    Layout::log(&z2)
                );
                Ok((m, z, xs))
            }
        }
    }

    fn lay_low(&mut self, node: &Node) -> Res<(String, usize)> {
        let at = self.pos.clone();
        let got = self.lay(node)?;
        self.proof += &format!(
            "  have \"meets {c} ({at}) ({d}) pel_{s}_writes pel_{s}_spec\" {{ apply low2; assumption }}\n",
            c = self.code,
            d = got.0,
            s = node.spec
        );
        Ok(got)
    }

    fn lay_meets(&mut self, node: &Node) -> Res<(String, usize)> {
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
        if node.kids.iter().any(|k| k.conv.is_some()) && (node.kids.len() > 1 || node.deep > 0 || node.cyc) {
            return Err(format!("{} calls a function with a convention of its own; it must be the only callee, outside a recursion, for now", node.spec));
        }
        if let Some(c) = &node.conv {
            if !node.kids.is_empty() || node.deep > 0 || node.cyc {
                return Err(format!("{} keeps a convention of its own and so may call no other, for now", node.spec));
            }
            self.proof += &format!(
                "  have \"meets2 (arm {code}) {c} 0 pel_{s}_writes quiet (lift_z pel_{s}_spec) ({at})\" {{ apply {m}_accepted >> {{ assumption | arith }} }}\n",
                s = node.spec
            );
            return Ok(("0".into(), 0));
        }
        if node.deep > 0 {
            let me = format!("pel_{}", node.spec);
            let (total, deep) = (96 + node.area, node.deep);
            let mut sels = vec![];
            let mut low: (String, usize) = ("0".into(), 0);
            let mut extra = 0;
            let mut snippets: Vec<Option<(String, String)>> = vec![];
            for kid in &node.kids {
                let (sel_at, sz) = self.selector(kid, false);
                let kid_at = self.pos.clone();
                if kid.cyc {
                    let (snippet, frame, fr, floor) = self.lay_cyc(kid, &at, node, "d", 1)?;
                    if floor.1 > low.1 {
                        low = floor;
                    }
                    extra = extra.max(frame);
                    snippets.push(Some((snippet, fr)));
                    sels.push((sel_at, sz, kid_at, format!("pel_{}_writes", kid.spec), format!("(pel_{}_specd d)", kid.spec), String::new()));
                    continue;
                }
                let got = self.lay_low(kid)?;
                if got.1 > low.1 {
                    low = got.clone();
                }
                snippets.push(None);
                sels.push((sel_at, sz, kid_at, format!("pel_{}_writes", kid.spec), format!("pel_{}_spec", kid.spec), got.0));
            }
            let np = match extra {
                0 => "n".to_string(),
                e => format!("(n + {e})"),
            };
            let mut span = vec![format!("{m}_size")];
            for k in &node.kids {
                span.extend(["12".to_string(), Layout::size(k)]);
            }
            let span = span.join(" + ");
            let n = self.backs.len();
            let back = format!("{}_b{n}", self.label);
            self.backs.push(back.clone());
            self.defs += &format!(
                "evaluate {back}_code {back}_made = Cons (Branch (BACK ({span}))) Nil [{}back_diff, WORD_def];\n\n\
                 compute {back} = assemble {back}_code [{back}_code_def, split_word_def];\n\n\
                 theorem {back}_len: blen {back} = 4\nproof simp [{back}_def] qed\n\n\
                 theorem {back}_installed: !mem p. aligned p /\\ loaded {back} mem p ==> \
                 installed (Cons (Branch (BACK ({span}))) Nil) (fetch mem) p\nproof\n  rewrite [{back}_made]\n  \
                 unfold [{back}_def, {back}_code_def]\n  repeat {{\n    {}\n  }}\n  intro; apply load_nil >> assumption\nqed\n\n",
                size_defs(node),
                crate::lower::DECODE
            );
            let stub = self.put(back.clone(), "4");
            let mut inner = String::new();
            for ((_, _, kid_at, kw, kspec, dk), snippet) in sels.iter().zip(&snippets) {
                if let Some((text, frame)) = snippet {
                    let grows = kspec.trim_start_matches('(').trim_end_matches(" d)");
                    inner += text;
                    inner += &format!(
                        "    have \"meets {code} ({kid_at}) {np} {kw} {kspec}\"\n      \
                         {{ assumption | {{ apply meets_deeper \"{code}\" \"{kid_at}\" \"n + {frame}\" >> {{ assumption | arith | apply {grows}_grows }} }} }}\n"
                    );
                    continue;
                }
                inner += &format!(
                    "    have \"meets {code} ({kid_at}) {np} {kw} {kspec}\"\n      \
                     {{ apply meets_deeper \"{code}\" \"{kid_at}\" \"{dk}\" >> {{ assumption | arith | apply {kspec}_grows }} }}\n"
                );
            }
            inner += &format!(
                "    have \"meets {code} ({stub}) n {me}_writes ({me}_specd d)\"\n      \
                 {{ {{ rewrite [bk{n}]; apply stub_back >> {{ assumption | arith }} }} | {{ apply stub_back >> {{ assumption | arith }} }} }}\n"
            );
            if extra > 0 {
                inner += &format!(
                    "    have \"meets {code} ({stub}) {np} {me}_writes ({me}_specd d)\"\n      \
                     {{ apply meets_deeper \"{code}\" \"{stub}\" \"n\" >> {{ assumption | arith | apply {me}_specd_grows }} }}\n"
                );
            }
            let (mut ym, mut y, mut y_at) = (format!("{me}_writes"), format!("({me}_specd d)"), stub.clone());
            for (sel_at, sz, kid_at, kw, kspec, _) in sels.iter().rev() {
                inner += &format!(
                    "    have \"meets {code} ({sel_at} + 12 + ({sz})) {np} {ym} {y}\"\n      \
                     {{ assumption | {{ have e \"{sel_at} + 12 + ({sz}) = {y_at}\" {{ arith }}; rewrite [e]; assumption }} | {{ have e \"{sel_at} + 12 + ({sz}) = {y_at}\" {{ arith }}; rewrite [e]; simp_all []; assumption }} }}\n    \
                     have \"meets {code} ({sel_at} + 12) {np} {kw} {kspec}\" {{ assumption | {{ have e \"{sel_at} + 12 = {kid_at}\" {{ arith }}; rewrite [e]; assumption }} | {{ have e \"{sel_at} + 12 = {kid_at}\" {{ arith }}; rewrite [e]; simp_all []; assumption }} }}\n    \
                     have \"meets {code} ({sel_at}) {np} (pickm {kw} {ym}) (pick {kspec} {y})\"\n      \
                     {{ have t \"selector ({sz}) {code} ({sel_at})\" {{ unfold [selector_def]; assumption }}\n        \
                     apply pick_meets \"{code}\" \"{sel_at}\" \"{sz}\" >> assumption | arith }}\n"
                );
                y = format!("(pick {kspec} {y})");
                ym = format!("(pickm {kw} {ym})");
                y_at = sel_at.clone();
            }
            let floor = low.0.clone();
            self.proof += &format!(
                "  have \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({stub})\"\n    \
                 {{ apply installed_within {{ apply {back}_installed >> assumption }} {{ arith }} {{ simp; arith }} }}\n  \
                 have \"aligned ({stub} + 4)\" {{ apply aligned_next; assumption }}\n  \
                 have bk{n} \"{stub} = {at} + ({span})\" {{ arith }}\n  \
                 have \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({at} + ({span}))\"\n    \
                 {{ assumption | {{ have t \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({stub})\" {{ assumption }}; unfold_at t [bk{n}]; assumption }} }}\n  \
                 have \"!d n. {floor} <= n ==> meets {code} ({at}) n {me}_writes ({me}_specd d) ==> \
                 meets {code} ({at} + {m}_size) {np} {ym} {y}\"\n  {{ intro\n{inner}    assumption }}\n  \
                 have \"meets {code} ({at}) ({floor} + {deep} * {sum}) {spec}\"\n    \
                 {{ apply {m}_whole \"{code}\" \"{at}\" \"{floor}\"{earg} {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} }}\n",
                sum = match extra {
                    0 => total.to_string(),
                    e => format!("({total} + {e})"),
                },
                earg = match (extra, snippets.iter().any(|s| s.is_some())) {
                    (_, false) => String::new(),
                    (e, true) => format!(" \"{e}\""),
                }
            );
            return Ok((
                match extra {
                    0 => format!("{floor} + {deep} * {total}"),
                    e => format!("{floor} + {deep} * ({total} + {e})"),
                },
                low.1 + deep * (total + extra),
            ));
        }
        let base = format!("pel_{s}_writes quiet (lift_z pel_{s}_spec) ({at})", s = node.spec);
        if node.kids.is_empty() && (node.area > 0 || node.framed) {
            let a = node.area;
            let d = if a == 0 { "0 + 96".to_string() } else { format!("0 + 96 + {a}") };
            self.proof += &format!("  have \"meets2 (arm {code}) arm_std ({d}) {base}\" {{ apply {m}_accepted >> {{ assumption | arith }} }}\n");
            return Ok((d, 96 + a));
        }
        if node.kids.is_empty() {
            self.proof += &format!("  have \"meets2 (arm {code}) arm_std 0 {base}\" {{ apply {m}_accepted >> {{ assumption | arith }} }}\n");
            return Ok(("0".into(), 0));
        }
        let mut depth = None;
        if node.kids.len() == 1 {
            let stub = self.put("stub".into(), "4");
            self.proof += &format!(
                "  have \"installed (Cons (Branch 4) Nil) {code} ({stub})\"\n    \
                 {{ apply installed_within {{ apply stub_installed >> assumption }} {{ arith }} {{ rewrite [four]; arith }} }}\n  \
                 have \"aligned ({stub} + 4)\" {{ apply aligned_next; assumption }}\n"
            );
            let (d, n) = self.lay(&node.kids[0])?;
            let (kw, ks) = (format!("pel_{}_writes", node.kids[0].spec), format!("pel_{}_spec", node.kids[0].spec));
            let (c, moves) = match &node.kids[0].conv {
                Some(c) => (c.clone(), "apply arm_conv_moves".to_string()),
                None => ("arm_std".to_string(), "apply arm_std_moves".to_string()),
            };
            self.proof += &format!(
                "  have \"meets2 (arm {code}) {c} ({d}) {kw} quiet (lift_z {ks}) ({stub})\" {{ apply stub2 >> {{ assumption | arith | {moves} | apply quiet_refl }} }}\n"
            );
            depth = Some((d, n));
        } else {
            let count = node.kids.len();
            let extended = node.extended_selector();
            let (pick, mask, select, rule) = if extended {
                ("pick8", "pickm8", "selector8", "pick8_lifted")
            } else {
                ("pick", "pickm", "selector", "pick2_lifted")
            };
            let mut sels = vec![];
            let mut depths: Vec<(String, usize)> = vec![];
            for (i, kid) in node.kids.iter().enumerate() {
                let sel = if i + 1 < count { Some(self.selector(kid, extended)) } else { None };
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
                        "  have \"meets2 (arm {code}) arm_std ({d}) {kw} quiet (lift_z {kspec}) ({kid_at})\"\n    \
                         {{ apply deeper2 \"{code}\" \"{kid_at}\" \"{dk}\" >> {{ assumption | arith | apply {kspec}_grows }} }}\n"
                    );
                }
            }
            let (mut ym, mut y) = sels.last().map(|s| s.2.clone()).ok_or("no libraries")?;
            let mut y_at = sels.last().map(|s| s.1.clone()).ok_or("no libraries")?;
            for (sel, kid_at, (kw, kspec)) in sels.iter().rev().skip(1) {
                let (at, sz) = sel.clone().ok_or("a selector is missing")?;
                let n2 = format!("meets2 (arm {code}) arm_std ({d})");
                self.proof += &format!(
                    "  have \"{n2} {ym} quiet (lift_z {y}) ({at} + 12 + ({sz}))\"\n    \
                     {{ assumption | {{ have e \"{at} + 12 + ({sz}) = {y_at}\" {{ arith }}; rewrite [e]; assumption }} | {{ have e \"{at} + 12 + ({sz}) = {y_at}\" {{ arith }}; rewrite [e]; simp_all []; assumption }} }}\n  \
                     have \"{n2} {kw} quiet (lift_z {kspec}) ({at} + 12)\" {{ assumption | {{ have e \"{at} + 12 = {kid_at}\" {{ arith }}; rewrite [e]; assumption }} | {{ have e \"{at} + 12 = {kid_at}\" {{ arith }}; rewrite [e]; simp_all []; assumption }} }}\n  \
                     have \"{n2} ({mask} {kw} {ym}) quiet (lift_z ({pick} {kspec} {y})) ({at})\"\n    \
                     {{ have t \"{select} ({sz}) {code} ({at})\" {{ unfold [{select}_def]; assumption }}\n      \
                     apply {rule} \"{code}\" \"{at}\" \"{sz}\" >> {{ assumption | arith }} }}\n"
                );
                y = format!("({pick} {kspec} {y})");
                ym = format!("({mask} {kw} {ym})");
                y_at = at;
            }
        }
        let (d, n) = depth.ok_or("no libraries")?;
        let fr = match node.area {
            0 => "96".to_string(),
            a => format!("96 + {a}"),
        };
        let c = node.conv.clone().unwrap_or("arm_std".into());
        self.proof += &format!("  have \"meets2 (arm {code}) {c} ({d} + {fr}) {base}\" {{ apply {m}_accepted >> {{ assumption | arith }} }}\n");
        Ok((format!("{d} + {fr}"), n + 96 + node.area))
    }
}

fn size_defs(node: &Node) -> String {
    if share::is(node) {
        return "pel_far_def, ".into();
    }
    let mut out = format!("{}_size_def, ", node.module);
    for k in &node.kids {
        out += &size_defs(k);
    }
    out
}

pub fn link_modules(face: &[Item], label: &str, parts: &[&str]) -> Res<String> {
    fn walk(node: &Node, seen: &mut Vec<String>, out: &mut String) {
        for k in &node.kids {
            walk(k, seen, out);
        }
        if node.deep > 0 || node.cyc || node.conv.is_some() || node.ev || seen.contains(&node.module) {
            return;
        }
        seen.push(node.module.clone());
        let calls: Vec<(String, bool)> = node.kids.iter().map(|k| (k.spec.clone(), false)).collect();
        let kid_conv = node.kids.iter().find_map(|k| k.conv.clone());
        let stated = crate::direct::Stated {
            extended: node.extended_selector(),
            name: &node.spec,
            module: Some(&node.module),
            ev: false,
            calls: &calls,
            framed: node.kids.is_empty() && (node.area > 0 || node.framed),
            conv: None,
            kid_conv: kid_conv.as_deref(),
            area: node.area,
            by: crate::direct::By::Lift,
        };
        *out += &format!("{}\n", crate::direct::accepted(&stated));
    }
    let mut out = String::new();
    walk(&tree(parts)?, &mut vec![], &mut out);
    Ok(out + &link(face, label, parts, &[])?)
}

pub(crate) fn eight_args(face: &[Item]) -> bool {
    declared(face).and_then(signature).is_ok_and(|g| g.next == 8)
}

pub(crate) struct Component {
    pub eight_args: bool,
    pub calls: Vec<String>,
    pub frame: Option<usize>,
    pub depth: usize,
    pub cycle: bool,
    pub events: bool,
    pub convention: Option<String>,
}

pub(crate) struct Plan {
    pub text: String,
    pub batches: Option<Batches>,
}

pub(crate) fn link_project(face: &[Item], graph: &HashMap<&str, Component>, claims: &[(String, String)], inlined: Option<&str>, windows: Option<&crate::project::reading::Windows>) -> Res<Plan> {
    fn expand<'a>(name: &'a str, graph: &'a HashMap<&str, Component>, seen: &mut std::collections::HashSet<&'a str>, compact: bool) -> Res<Node> {
        let entry = graph.get(name).ok_or_else(|| format!("unknown link component {name}"))?;
        let mut kids = vec![];
        if !compact || seen.insert(name) {
            for callee in &entry.calls {
                kids.push(expand(callee, graph, seen, compact)?);
            }
        }
        Ok(Node {
            eight_args: entry.eight_args,
            module: format!("pel_{name}"), spec: name.to_string(), area: entry.frame.unwrap_or_default(), deep: entry.depth,
            cyc: entry.cycle, ev: entry.events, conv: entry.convention.as_ref().map(|c| format!("({c})")), kids, framed: entry.frame.is_some(),
        })
    }

    let compact = claims.is_empty() && flat::enabled() && graph.iter().all(|(n, entry)| {
        !entry.cycle && !entry.events && entry.convention.is_none() && flat::measured(n)
    });
    fn original_bound<'a>(
        name: &'a str,
        graph: &'a HashMap<&str, Component>,
        memo: &mut HashMap<&'a str, Option<usize>>,
    ) -> Res<usize> {
        if let Some(value) = memo.get(name) {
            return value.ok_or_else(|| "cyclic forwarding path".into());
        }
        memo.insert(name, None);
        let node = graph.get(name).ok_or_else(|| format!("unknown link component {name}"))?;
        let mut bound = 0;
        if node.frame.is_some() || !node.calls.is_empty() {
            for child in &node.calls {
                bound = bound.max(original_bound(child, graph, memo)?);
            }
            bound = bound.checked_add(96).and_then(|n| n.checked_add(node.frame.unwrap_or(0)))
                .ok_or("forwarded stack bound overflow")?;
        }
        memo.insert(name, Some(bound));
        Ok(bound)
    }

    let retained = if inlined.is_some() {
        Some(original_bound("main", graph, &mut HashMap::new())?)
    } else {
        None
    };
    let entry = inlined.unwrap_or("main");
    let root = expand(entry, graph, &mut std::collections::HashSet::new(), compact)?;
    assemble(face, "program", root, claims, true, retained, windows)
}

pub fn link(face: &[Item], label: &str, parts: &[&str], claims: &[(String, String)]) -> Res<String> {
    Ok(assemble(face, label, tree(parts)?, claims, false, None, None)?.text)
}

pub(super) fn byte_guard(f: &FnDef) -> Option<usize> {
    let (name, Type::Name(ty, None)) = f.params.last()? else { return None };
    if !matches!(ty.as_str(), "usize" | "u64") || f.requires.len() < 2 {
        return None;
    }
    f.requires.iter().position(|e| {
        matches!(&e.kind, ExprKind::Bin("<", a, b)
            if matches!(&a.kind, ExprKind::Var(x) if x == name) && matches!(&b.kind, ExprKind::Num(256)))
    })
}

fn assemble(face: &[Item], label: &str, root: Node, claims: &[(String, String)], split: bool, retained: Option<usize>, windows: Option<&crate::project::reading::Windows>) -> Res<Plan> {
    let f = declared(face)?;
    let g = checked(f)?;
    if root.spec != f.name && retained.is_none() {
        return Err(format!("the first module does not implement {}", f.name));
    }
    if root.ev {
        return Ok(Plan { text: link_ev(f, label, &root)?, batches: None });
    }
    let flat = flat::link(&root, label, claims.is_empty(), split)?;
    let root = share::dedup(root);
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
        backs: vec![],
        depth: 0,
    };
    let (depth, need) = match &flat {
        Some(fl) => (fl.depth.clone(), fl.need),
        None => lay.lay(&root)?,
    };
    if flat.is_some() {
        lay.items.push((String::new(), String::new()));
    }
    let (image, machine_defs, size_list, sel_defs, rest) = image_of(&lay, label);
    let (bytes, total) = rest.split_once('\u{1}').unwrap_or_default();
    let mut out = share::defs().to_string() + &lay.defs;
    let wr = format!("pel_{}_writes", f.name);
    let statement = if retained.is_some() { "leaf_contract" } else { "contract" };
    let claimed: String = claims.iter().map(|(_, c)| format!("({c}) /\\\n  ")).collect();
    let claim_facts: String =
        claims.iter().map(|(n, c)| format!("  have {n}_accepted \"{c}\" {{ assumption }}\n")).chain([share::fact().to_string()]).collect();
    out += &format!(
        "define {label}_image = {image};\n\n\
         evaluate {label}_machine {label}_made = {label}_image [{label}_image_def, {machine_defs}{sel_defs}stub_def, split_word_def];\n\n\
         evaluate {label}_size {label}_sized = blen {label}_machine [{label}_machine_def];\n\n\
         theorem {label}_{statement}: !h p. {claimed}aligned p /\\ loaded {label}_machine h p /\\ p + {label}_size < WORD ==>\n  \
         meets2 (arm {code}) arm_std {need} {wr} quiet (lift_z pel_{}_spec) p\nproof\n  intro\n{claim_facts}  \
         have total \"{label}_size = {}\" {{ simp [{label}_size_def, {size_list}] }}\n  \
         have tame \"!x. tame ({code} x)\" {{ apply tame_within; intro; apply tame_fetch }}\n  \
         have four \"size (Cons (Branch 4) Nil) = 4\" {{ simp }}\n  \
         have all \"loaded {label}_image h p\" {{ rewrite [{label}_made]; assumption }}\n  \
         unfold_at all [{label}_image_def, loaded_join, {bytes}stub_size]\n{}",
        f.name,
        total,
        lay.proof,
    );
    if let Some(fl) = &flat {
        out = format!(
            "{}theorem {label}_{statement}: !h p. aligned p /\\ loaded {label}_machine h p /\\ p + {label}_size < WORD ==>\n  \
             meets2 (arm {code}) arm_std {need} {wr} quiet (lift_z pel_{}_spec) p\nproof\n  intro\n{}",
            fl.text, f.name, fl.proof
        );
    }
    let (depth, need) = if let Some(bound) = retained {
        if need > bound || !claims.is_empty() {
            return Err("link: expected a forwarded entry within the declared stack limit and without assumptions".into());
        }
        let physical = &root.spec;
        let logical = &f.name;
        let specs = format!("pel_{physical}_spec_def, pel_{logical}_spec_def, pel_{physical}_call_def, pel_{logical}_call_def");
        let pre = format!("pel_{physical}_requires_def, pel_{logical}_requires_def");
        let post = format!("pel_{physical}_ensures_def, pel_{logical}_ensures_def");
        let defs = format!("{specs}, {pre}, {post}");
        let assoc = "have assoc \"!(pp:bool) qq tt. (pp /\\ qq) /\\ tt <=> pp /\\ qq /\\ tt\" { auto }";
        let mut equal = format!("{{ simp [{defs}] }} | {{ {assoc}; simp [{defs}, contract_def, contract_sq_def, contract_sqn_def, assoc] }}");
        if byte_guard(f).is_some_and(|at| at > 0 || g.shared.len() + g.unique.len() > 1) {
            let args = g.args.join(" ");
            let last = g.args.last().ok_or("missing guarded byte")?;
            let intro = "intro1; ".repeat(g.args.len());
            let rules = format!("{specs}, convert, {post}, contract_def, contract_sq_def, contract_sqn_def, assoc");
            let convert = if g.shared.len() + g.unique.len() > 1 {
                format!("{{ simp [{rules}] | {{ have slide \"!(pp:bool) qq rr. pp /\\ qq /\\ rr <=> qq /\\ pp /\\ rr\" {{ auto }}; simp [{rules}, slide] }} }}")
            } else {
                format!("simp [{rules}]")
            };
            equal += &format!(" | {{ have convert \"!{args}. pel_{logical}_requires {args} <=> {last} < 256 /\\ pel_{physical}_requires {args}\" \
                               {{ {intro}unfold [{pre}]; auto }}; {assoc}; \
                               {convert} }}");
        }
        let (depth_fact, normalize) = if depth == need.to_string() {
            (String::new(), "")
        } else {
            (format!("  have implementation_depth \"{depth} = {need}\" {{ simp }}\n"), "implementation_depth, ")
        };
        out += &format!(
            "{depth_fact}  have implementation \"meets2 (arm {code}) arm_std ({depth}) pel_{physical}_writes quiet (lift_z pel_{physical}_spec) p\" {{ assumption }}\n  \
             have ww \"pel_{physical}_writes = pel_{logical}_writes\" {{ simp [pel_{physical}_writes_def, pel_{logical}_writes_def] }}\n  \
             have ff \"pel_{physical}_spec = pel_{logical}_spec\" {{ ext; ext; ext; ext; ext; {{ {equal} }} }}\n  \
             unfold_at implementation [{normalize}ww, ff]; assumption\nqed\n\n\
             theorem {label}_contract: !h p. aligned p /\\ loaded {label}_machine h p /\\ p + {label}_size < WORD ==>\n  \
             meets2 (arm {code}) arm_std {bound} {wr} quiet (lift_z pel_{logical}_spec) p\nproof\n  intro\n  \
             have \"meets2 (arm {code}) arm_std {bound} {wr} quiet (lift_z pel_{logical}_spec) p\"\n    \
             {{ apply deeper2 \"{code}\" \"p\" \"{need}\" >> {{ {{ apply {label}_leaf_contract >> assumption }} | arith | apply pel_{logical}_spec_grows }} }}\n"
        );
        (bound.to_string(), bound)
    } else {
        (depth, need)
    };
    let mut pre = vec![];
    let (mut views, mut reads) = (vec![], String::new());
    let unique = mutable(f, &g);
    for (x, ty) in &f.params {
        match (&g.before[x], ty) {
            (Place::Slice(n, _) | Place::Unique(n, _), _) => {
                let m = n + 1;
                let mine = matches!(g.before[x], Place::Unique(..));
                if g.wide.contains(n) {
                    let w = if mine { " /\\ W x" } else { "" };
                    let sq = format!("sq_of (r {m}) (\\i. load 8 h (r {n} + 8 * i))");
                    let each = format!("!x. r {n} <= x /\\ x < r {n} + 8 * r {m} ==> R x{w} /\\ ~(r 31 <= x + {need} /\\ x < r 31)");
                    pre.push(format!("r {n} + 8 * r {m} < WORD"));
                    pre.push(format!("r {m} < {}", crate::lower::fits(true)));
                    pre.push(format!("({each})"));
                    views.push(format!("\"{sq}\""));
                    reads += &format!(
                        "  have each{n} \"{each}\" {{ assumption }}\n  \
                         have e{n}r \"!x. r {n} <= x /\\ x < r {n} + 8 * r {m} ==> R x /\\ ~(r 31 <= x + {need} /\\ x < r 31)\" {{ intro1; intro1; use each{n} \"x\"; split >> assumption }}\n  \
                         have \"sq_len ({sq}) = r {m}\" {{ apply sq_len_of }}\n  \
                         have \"readq (safe R r {need}) h (r {n}) (r {m}) (sq_at ({sq}))\"\n    \
                         {{ unfold [readq_def, safe_def]; split {{ assumption }}\n      \
                         {{ split {{ intro1; intro1; apply e{n}r >> assumption }} {{ intro1; intro1; {{ simp [] }} | {{ simp [sq_at_of] }} | {{ auto [sq_at_of] }} }} }} }}\n"
                    );
                    if mine {
                        reads += &format!(
                            "  have \"!x. r {n} <= x /\\ x < r {n} + 8 * r {m} ==> safe W r {need} x\"\n    \
                             {{ unfold [safe_def]; intro1; intro1; use each{n} \"x\"; split >> assumption }}\n"
                        );
                    }
                    continue;
                }
                let w = if mine { format!(" /\\ W (r {n} + i)") } else { String::new() };
                pre.push(format!("r {n} + r {m} < WORD"));
                pre.push(format!("r {m} < {}", crate::lower::fits(g.wide.contains(n))));
                pre.push(format!(
                    "(!i. i < r {m} ==> R (r {n} + i){w} /\\ ~(r 31 <= r {n} + i + {need} /\\ r {n} + i < r 31))"
                ));
                views.push(format!("\"sq_of (r {m}) (view r h {n})\""));
                reads += &format!(
                    "  have each{n} \"!i. i < r {m} ==> R (r {n} + i){w} /\\ ~(r 31 <= r {n} + i + {need} /\\ r {n} + i < r 31)\" {{ assumption }}\n  \
                     have \"sq_len (sq_of (r {m}) (view r h {n})) = r {m}\" {{ apply sq_len_of }}\n  \
                     have \"reads (safe R r {need}) h (r {n}) (r {m}) (sq_at (sq_of (r {m}) (view r h {n})))\"\n    \
                     {{ apply reads_sq; unfold [reads_def, safe_def, view_def]; split {{ assumption }}\n      \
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
    for (k, u) in g.unique.iter().enumerate() {
        for n in g.shared.iter().chain(&g.unique[k + 1..]) {
            pre.push(format!("(!i j. i < {} ==> j < {} ==> ~(r {u} + i = r {n} + j))", extent(&g, *u), extent(&g, *n)));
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
    let mut actual = g.actual.join(" ");
    for n in &g.wide {
        actual = actual.replace(&format!("(view r h {n})"), &format!("(\\i. load 8 h (r {n} + 8 * i))"));
    }
    pre.push(format!("pel_{}_requires {actual}", f.name));
    let name = format!("pel_{}", f.name);
    let ranges = if g.unique.len() > 2 { outputs::ranges_rule(label, g.unique.len()) } else { String::new() };
    let head = format!(
        "  have depth \"{depth} = {need}\" {{ simp }}\n  \
         have last \"meets2 (arm {code}) arm_std ({depth}) {wr} quiet (lift_z pel_{0}_spec) p\" {{ assumption }}\n  \
         unfold_at last [depth]; assumption\nqed\n\n\
         theorem {label}_grows: !h p. {claimed}aligned p /\\ loaded {label}_machine h p /\\ p + {label}_size < WORD ==>\n  \
         meets2_any (arm2 (\\x. Old ({code} x))) arm_std {need} {wr} quiet (lift_z pel_{0}_spec) p\nproof\n  \
         intro; apply grow_any; apply to_any; apply {label}_contract >> assumption\nqed\n\n\
         {ranges}theorem {label}_machine_code: !R W h p r z w nf vf.\n  {claimed}\
         loaded {label}_machine h p /\\ aligned p /\\ p + {label}_size < WORD /\\ untouched W p (p + {label}_size) /\\\n  \
         fine r h /\\ stack R W r {need} /\\\n  {1} ==>\n  \
         ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\\\n    ",
        f.name,
        pre.join(" /\\\n  ")
    );
    out += &head;
    let mut batches = flat.and_then(|fl| fl.batches);
    if let Some(w) = windows {
        if let Some(batches) = &mut batches {
            for batch in &mut batches.groups {
                batch.text = w.contracts(std::mem::take(&mut batch.text));
            }
        }
        let (linked, rest) = out.split_once("theorem program_grows:").ok_or("read_windows: missing contract")?;
        let (_, claim) = linked.split_once("theorem program_contract:").ok_or("read_windows: missing entry")?;
        let (claim, _) = claim.split_once("proof\n").ok_or("read_windows: missing proof")?;
        let masked = w.contracts(linked.replace("theorem program_contract:", "theorem program_read_window:"));
        out = format!("{masked}theorem program_contract:{claim}{}\n\ntheorem program_grows:{rest}", w.window("main").plain());
    }
    match unique {
        None => {
            let witness = match views.is_empty() {
                true => "split { simp }".to_string(),
                false => format!("exists {}", views.join(" ")),
            };
            let goal = post(f, &actual, "(k 0)")?;
            out += &format!(
                "({goal}) /\\\n    \
                 abi k r /\\ (!x. ~(r 31 <= x + {need} /\\ x < r 31) ==> h1 x = h x)\nproof\n  intro\n{reads}  \
                 have \"meets {code} p {need} {wr} {name}_spec\" {{ apply low2; apply {label}_contract >> assumption }}\n  \
                 have \"{name}_spec (safe R r {need}) (safe W r {need}) r h (\\v h1. {})\"\n    \
                 {{ unfold [{name}_spec_def, {name}_call_def, contract_def]; {witness}\n      \
                 conjs >> assumption | intro >> conjs >> assumption }}\n  \
                 note run meets_runs_ro \"R\" \"W\" \"h\" \"p\" \"p + {label}_size\" \"{need}\" \"{wr}\" \"{name}_spec\" \"r\" \"z\" \"w\" \"\\v h1. {}\"\n  \
                 apply run >> assumption | apply {name}_reads_only\nqed\n",
                post(f, &actual, "v")?,
                post(f, &actual, "v")?,
            );
        }
        Some(_) if g.unique.len() >= MANY => {
            let regions = outputs::Outputs::new(&g, need);
            let rule = if g.unique.len() == 2 { "meets_runs_in2".into() } else { format!("{label}_runs_in") };
            let result = regions.goal(f, &actual, "(k 0)")?;
            let q = regions.goal(f, &actual, "v")?;
            let outputs::Outputs { frame, keep, bounds, witnesses, .. } = regions;
            out += &format!(
                r#"{result} /\
    abi k r /\ {frame}
proof
  intro
{reads}  have "meets {code} p {need} {wr} {name}_spec" {{ apply low2; apply {label}_contract >> assumption }}
  have "{name}_spec (safe R r {need}) (safe W r {need}) r h (\v h1. {q})"
    {{ unfold [{name}_spec_def, {name}_call_def, contract_sqn_def]; exists {}
      conjs >> assumption | {{ intro1; intro1; intro1; intro1; intro1; exists {witnesses}; conjs >> assumption }} }}
  have rg "!x. {wr} r x ==> {keep}"
    {{ intro1; intro1; apply {wr}_in; assumption }}
  note run {rule} "R" "W" "h" "p" "p + {label}_size" "{need}" "{wr}" "{name}_spec" "r" "z" "w" "\v h1. {q}" {bounds}
  apply run >> assumption
qed
"#,
                views.join(" "),
            );
        }
        Some((n, _)) => {
            let m = n + 1;
            let owner = crate::owner::Owner::of(n, g.wide.contains(&n));
            let at = owner.at("r", "h1", "i");
            let hi = format!("r {n} + {}", owner.ext("r"));
            let region = match owner.wide() {
                true => format!("{{ unfold [{wr}_def]; intro1; intro1; split >> assumption }}\n"),
                false => format!(
                    "{{ intro1; intro1; have o \"{wr} r x\" {{ assumption }}; unfold_at o [{wr}_def]\n      \
                 have o2 \"owned (UPDATE (\\y. Dead) {n} Unique) (lens r) r x\" {{ {drops}assumption }}\n      \
                 note t owned_one \"{n}\" \"r\" \"x\"\n      \
                 have u \"r {n} <= x /\\ x < r {n} + r ({n} + 1)\" {{ apply t; assumption }}\n      \
                 have e \"{n} + 1 = {m}\" {{ simp }}\n      simp_at u [e]; split >> arith }}\n"
                ),
            };
            let goal = |v: &str| -> Res<String> {
                Ok(format!(
                    "(?u. (sq_len u = r {m} /\\ (!i. i < r {m} ==> {at} = sq_at u i)) /\\ {})",
                    post(f, &format!("{actual} u"), v)?
                ))
            };
            out += &format!(
                "{} /\\\n    \
                 abi k r /\\ (!x. ~(r 31 <= x + {need} /\\ x < r 31) /\\ ~(r {n} <= x /\\ x < {hi}) ==> h1 x = h x)\nproof\n  intro\n{reads}  \
                 have \"meets {code} p {need} {wr} {name}_spec\" {{ apply low2; apply {label}_contract >> assumption }}\n  \
                 have \"{name}_spec (safe R r {need}) (safe W r {need}) r h (\\v h1. {})\"\n    \
                 {{ unfold [{name}_spec_def, {name}_call_def, contract_sq_def]; exists {}\n      \
                 conjs >> assumption | {{ intro1; intro1; intro1; intro1; intro1; exists \"w\"; conjs >> assumption }} }}\n  \
                 have rg \"!x. {wr} r x ==> r {n} <= x /\\ x < {hi}\"\n    \
                 {region}  \
                 note run meets_runs_in \"R\" \"W\" \"h\" \"p\" \"p + {label}_size\" \"{need}\" \"{wr}\" \"{name}_spec\" \"r\" \"z\" \"w\" \"\\v h1. {}\" \"r {n}\" \"{hi}\"\n  \
                 apply run >> assumption\nqed\n",
                goal("(k 0)")?,
                goal("v")?,
                views.join(" "),
                goal("v")?,
            );
        }
    }
    let window = windows.map(|w| w.window("main"));
    if let Some(window) = window {
        let (_, tail) = out.split_once("theorem program_machine_code:").ok_or("read_windows: missing machine proof")?;
        let guarded = window.machine(tail, need);
        out += &guarded;
    }
    if let Some(abi) = &f.signed_abi {
        out += &abi.claim(label, g.unique.len());
    }
    if label == "program" && buffer::used(f) {
        if !claims.is_empty() || f.signed_abi.is_some() {
            return no(f.line, "the record entry requires an unconditional unsigned function");
        }
        out += &buffer::entry(f, &g, need, &pre, &actual, window)?;
    }
    Ok(Plan { text: out, batches })
}

fn image_of(lay: &Layout, label: &str) -> (String, String, String, String, String) {
    let image = lay.items.iter().rev().skip(1).fold(lay.items[lay.items.len() - 1].0.clone(), |rest, (b, _)| format!("(join {b} {rest})"));
    let machine_defs: String = lay.modules.iter().map(|m| format!("{m}_machine_def, ")).collect();
    let size_list: String = lay.modules.iter().map(|m| format!("{m}_size_def, ")).collect();
    let sel_defs: String = (0..lay.sels).map(|k| format!("{label}_s{k}_def, ")).chain(lay.backs.iter().map(|b| format!("{b}_def, "))).collect();
    let bytes: String = lay
        .modules
        .iter()
        .map(|m| format!("{m}_bytes, "))
        .chain((0..lay.sels).map(|k| format!("{label}_s{k}_bytes, ")))
        .chain(lay.backs.iter().map(|b| format!("{b}_len, ")))
        .collect();
    let total: Vec<String> = lay
        .items
        .iter()
        .map(|(b, _)| match b.as_str() {
            "stub" => "4".to_string(),
            b if lay.backs.iter().any(|x| x == b) => "4".to_string(),
            b if b.ends_with("_machine") => format!("{}_size", b.trim_end_matches("_machine")),
            _ => "12".to_string(),
        })
        .collect();
    (image, machine_defs, size_list, sel_defs, format!("{bytes}\u{1}{}", total.join(" + ")))
}

fn link_ev(f: &FnDef, label: &str, root: &Node) -> Res<String> {
    let code = "(within lo hi (fetch m0))".to_string();
    let mut lay = Layout {
        label: label.into(),
        code: code.clone(),
        items: vec![],
        pos: "p".into(),
        defs: String::new(),
        proof: String::new(),
        modules: vec![],
        sels: 0,
        backs: vec![],
        depth: 0,
    };
    let need = lay.need(root)?;
    lay.lay_evx(root, need, false)?;
    let n = &f.name;
    let exit = crate::sepgen::sepev::exit_of(n);
    let (bind, claim) = match f.diverges {
        true => (" bud", format!("meets2x tlog (sys_conv lo hi m0) {need} pel_{n}_writes pel_{n}_allowed pel_{n}_spec {exit} p")),
        false => ("", format!("meets2 tlog (sys_conv lo hi m0) {need} pel_{n}_writes pel_{n}_allowed pel_{n}_spec p")),
    };
    let (image, machine_defs, size_list, sel_defs, rest) = image_of(&lay, label);
    let (bytes, total) = rest.split_once('\u{1}').unwrap_or_default();
    Ok(format!(
        "{}define {label}_image = {image};\n\n\
         evaluate {label}_machine {label}_made = {label}_image [{label}_image_def, {machine_defs}{sel_defs}stub_def, split_word_def];\n\n\
         evaluate {label}_size {label}_sized = blen {label}_machine [{label}_machine_def];\n\n\
         theorem {label}_contract: !m0 lo hi p{bind}. aligned p /\\ loaded {label}_machine m0 p /\\ lo <= p /\\ p + {label}_size <= hi /\\ hi < WORD ==>\n  \
         {claim}\nproof\n  intro\n  \
         have total \"{label}_size = {total}\" {{ simp [{label}_size_def, {size_list}] }}\n  \
         have tame \"!x. tame ({code} x)\" {{ apply tame_within; intro; apply tame_fetch }}\n  \
         have four \"size (Cons (Branch 4) Nil) = 4\" {{ simp }}\n  \
         have all \"loaded {label}_image m0 p\" {{ rewrite [{label}_made]; assumption }}\n  \
         unfold_at all [{label}_image_def, loaded_join, {bytes}stub_size]\n{}  assumption\nqed\n",
        lay.defs, lay.proof
    ))
}

pub fn shape(items: &[Item], face: &str) -> Res<String> {
    if !items.iter().any(|i| matches!(i, Item::Fn(f) if !f.ghost)) {
        return Ok(String::new());
    }
    let f = declared(items)?;
    let g = checked(f)?;
    let name = format!("pel_{}", f.name);
    let (names, facts, _) = given(f, &g);
    let mut slices: Vec<((usize, usize), String)> = vec![];
    for (k, (x, _)) in f.params.iter().enumerate() {
        let (n, mu) = match &g.before[x] {
            Place::Slice(n, _) => (*n, false),
            Place::Unique(n, _) => (*n, true),
            _ => continue,
        };
        let tag = match (mu, g.wide.contains(&n)) {
            (false, false) => "Ro",
            (true, false) => "Mu",
            (false, true) => "Wro",
            (true, true) => "Wmu",
        };
        let rank = match g.unique.iter().position(|u| *u == n) {
            Some(p) if mu => (0, p),
            _ => (1, k),
        };
        slices.push((rank, format!("{tag} (r {n}) (r {}) s_{x}", n + 1)));
    }
    slices.sort_by_key(|s| s.0);
    let pieces = slices.iter().rev().fold("Pend".to_string(), |p, (_, s)| format!("(Pcons ({s}) {p})"));
    let start = face.find(&format!("define {name}_spec (U")).ok_or("no spec in the contract")?;
    let tail = &face[start..];
    let at = tail.find(&format!("\n    {name}_call ")).ok_or("no call in the spec")?;
    let tail = &tail[at + 5..tail.find(";\n").ok_or("no end of the spec")?];
    let nums: Vec<&String> = facts.iter().filter(|x| x.starts_with("r ") || x.starts_with("0 < r ")).collect();
    let list = names.join(" ");
    let binders: String = names.iter().map(|n| format!(" ({n}:seq)")).collect();
    let mut out = format!(
        "define {name}_pieces (r:num -> num){binders} = {pieces};\n\n\
         define {name}_layout (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num){binders} =\n  holds (stars ({name}_pieces r {list}) U V) h;\n\n\
         define {name}_spec2 (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (Q:num -> (num -> num) -> bool) =\n  \
         ?{list}. {name}_layout U V r h {list} /\\ {} /\\\n    {tail};\n\n",
        if nums.is_empty() { "T".to_string() } else { nums.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" /\\ ") }
    );
    out += &format!(
        "theorem {name}_spec2_eq: !U V r h Q. {name}_spec U V r h Q <=> {name}_spec2 U V r h Q\nproof\n  \
         intro; unfold [{name}_spec_def, {name}_spec2_def, {name}_layout_def, {name}_pieces_def, holds_stars, all_ok_def, spread_def, sunders_def, sunder_def, pok_def, mutable_def, pbase_def, plen_def, afar_def]\n  \
         {}simp []\n  split >> {{ intro; conjs >> assumption }}\nqed\n\n",
        "apply ex_iff; intro1; ".repeat(names.len())
    );
    let feet = format!("unfold [{name}_pieces_def, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, cup_at, nob_def]\n  simp []");
    let seqs: String = names.iter().map(|n| format!(" {n}")).collect();
    let how = if face.contains(&format!("theorem {name}_reads_only:")) {
        format!("have n \"~{name}_writes r p\" {{ apply {name}_reads_only }}\n  absurd")
    } else if face.contains(&format!("theorem {name}_writes_in:")) {
        let w = face.split(&format!("theorem {name}_writes_in: !r q. {name}_writes r q ==> ")).nth(1).and_then(|s| s.lines().next()).ok_or("no writes_in")?;
        format!("have w \"{}\" {{ apply {name}_writes_in; assumption }}\n  {feet}\n  cases w >> {{ rewrite [rng_at]; auto }}", w.replace(" q", " p"))
    } else if let Some(n) = g.unique.first().filter(|n| g.wide.contains(n)) {
        format!("have w \"r {n} <= p /\\ p < r {n} + 8 * r {}\" {{ have t \"{name}_writes r p\" {{ assumption }}; unfold_at t [{name}_writes_def]; split >> assumption }}\n  {feet}\n  rewrite [rng_at]; split >> arith", n + 1)
    } else {
        let n = *g.unique.first().ok_or("no unique slice")?;
        let only = g.shared.iter().fold("apply only_one".to_string(), |p, _| format!("apply only_keep; {p}"));
        format!(
            "have o \"{name}_writes r p\" {{ assumption }}\n  unfold_at o [{name}_writes_def, owned_def]\n  \
             have xn \"x = {n}\" {{ have only \"!y. {} y = Unique ==> y = {n}\" {{ {only} }}; apply only; assumption }}\n  \
             have il \"i < (r:num -> num) {m}\" {{ have t \"i < lens r x\" {{ assumption }}; simp_at t [lens_def, xn]; assumption }}\n  \
             have qe \"p = (r:num -> num) x + i\" {{ assumption }}\n  {feet}\n  rewrite [rng_at, qe, xn]; split >> arith",
            perms_of(&g),
            m = n + 1
        )
    };
    out += &format!("theorem {name}_writes_feet: !r p{seqs}. {name}_writes r p ==> feet_d ({name}_pieces r{seqs}) p\nproof\n  intro\n  {how}\nqed\n\n");
    Ok(out)
}

#[cfg(test)]
mod staged_tests {
    use super::*;

    #[test]
    fn fixed_stream_predicates_use_two_shared_byte_slices() -> Res<()> {
        let items = crate::syntax::parse("pub trust fn observe(d: usize) -> (r: usize) ensures r == 0 reads file 3 as a writes file 3 as b throughout safe(a, b) may not return;")?;
        let defs = crate::syntax::parse("spec fn safe(a: &[u8], b: &[u8]) -> bool { a.len() == b.len() }")?;
        assert!(interface(&items, &defs)?.contains("prefixes e_sys 51 52 spec_safe"));
        for signature in [
            "",
            "spec fn safe(a: &[u8]) -> bool { a.len() == 0 }",
            "spec fn safe(a: &[u8], b: &[u64]) -> bool { a.len() == b.len() }",
            "spec fn safe(a: &[u8], b: &[u8]) -> nat { b.len() }",
        ] {
            let defs = crate::syntax::parse(signature)?;
            let err = interface(&items, &defs).unwrap_err();
            assert!(err.contains("throughout requires a spec fn safe"), "{err}");
        }
        Ok(())
    }

    #[test]
    fn relative_array_access_uses_padded_byte_offsets_and_word_indices() -> Res<()> {
        let t = "(Run (Seq (Writeq 41 (Lit 2) (Read 42 (Var 4))) (Write 42 (Lit 0) (Readq 41 (Read 40 (Lit 0))))))";
        let tree = sx(t, &mut 0)?;
        let mut layout = Loosen {
            t, fb: 9, spare: &[], need: 0, relative: true, stores: vec![],
            arrays: vec![(40, 3, "a".into(), false), (41, 3, "b".into(), true), (42, 5, "c".into(), false)],
        };
        assert_eq!(layout.prog(&tree)?, "(Run (Seq (Writeq 9 (Lit 4) (Read 9 (Plus (Lit 48) (Var 4)))) (Write 9 (Lit 48) (Readq 9 (Plus (Lit 2) (Read 9 (Lit 0)))))))");
        assert_eq!(layout.need, 0);
        assert_eq!(layout.stores, [41, 42]);
        Ok(())
    }

    #[test]
    fn direct_steps_only_open_requested_opaque_specs() -> Res<()> {
        let definitions = crate::syntax::parse(
            "opaque spec fn width(v: nat) -> nat { v }
             opaque spec fn width_max(v: nat) -> nat { v }
             spec fn visible(v: nat) -> nat { v }",
        )?;
        let names = step_openings("at 1 open width(v) at 2 use invariant 1 1 (i)")?;
        let all = unfolds(&[&definitions]);
        assert!(all.contains("spec_width_max_def"));
        let failure: Res<()> = with_openings(Some(names), || {
            assert_eq!(unfolds(&[&definitions]), "spec_width_def, spec_visible_def, ");
            Err("failed proof".into())
        });
        assert!(failure.is_err());
        assert_eq!(unfolds(&[&definitions]), all);
        assert!(step_openings("at 1 open width(").is_err());
        Ok(())
    }

    #[test]
    fn setup_releases_scratch_space_after_each_assignment() {
        let deep = "(Plus (Var 3) (Times (Lit 8) (Minus (Readq 0 (Lit 0)) (Lit 1))))";
        let mut code = vec![format!("(Assign 15 {deep})"), "(Assign 14 (Lit 4))".into(),
                            "(Assign 13 (Lit 0))".into(), "(Assign 12 (Readq 40 (Lit 0)))".into()];
        assert!(check_staged(&code, 1).is_ok());
        code[3] = format!("(Assign 12 {deep})");
        assert!(check_staged(&code, 1).unwrap_err().contains("not enough registers"));
        code[3] = "(Assign 12 (Lit 1))".into();
        code.push(format!("(Assign 8 {deep})"));
        assert!(check_staged(&code, 1).is_err());
    }

    #[test]
    fn setup_respects_the_call_boundary() {
        for r in [16, 17, 31, 11, 10] {
            assert!(check_staged(&[format!("(Assign {r} (Lit 1))")], 1).is_err());
        }
        for r in [13, 14, 15] {
            let code = ["(Assign 13 (Lit 1))".into(), format!("(Assign {r} (Lit 2))")];
            assert!(check_staged(&code, 1).is_err());
        }
        assert!(check_staged(&["(Store 0 (Lit 1))".into()], 1).is_err());
    }
}
