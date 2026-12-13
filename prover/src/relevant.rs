use super::*;
use std::collections::HashSet;

fn comparison(t: &Term) -> bool {
    match crate::syntax::strip_app(t) {
        (head, args) if args.len() == 2 => match head.kind() {
            Kind::Const(name) => match name.as_ref() {
                "=" | "<" | "<=" => true,
                "/\\" | "\\/" | "==>" => args.iter().all(comparison),
                _ => false,
            },
            _ => false,
        },
        _ => dest_unary("~", t).is_some_and(|a| comparison(&a)),
    }
}

fn dependencies(t: &Term, out: &mut HashSet<Term>) {
    match t.kind() {
        Kind::Var(_) => {
            out.insert(t.clone());
        }
        Kind::App(f, x) if matches!(f.kind(), Kind::Var(_)) && x.is_closed() => {
            out.insert(t.clone());
            dependencies(x, out);
        }
        Kind::App(f, x) => {
            dependencies(f, out);
            dependencies(x, out);
        }
        Kind::Abs(_, body) => dependencies(body, out),
        _ => (),
    }
}

pub(super) fn relevant(g: &Goal, k: Next) -> Res<Thm> {
    let mut wanted = HashSet::new();
    dependencies(&g.concl, &mut wanted);
    let mut usable = vec![false; g.asms.len()];
    let mut rules = vec![];
    for (i, (_, t)) in g.asms.iter().enumerate() {
        let all = open_quant("!", t);
        let prop = all.as_ref().map_or(t, |(_, p)| p);
        if !comparison(prop) {
            continue;
        }
        let mut vars = HashSet::new();
        dependencies(t, &mut vars);
        if all.is_some() && vars.iter().any(|v| v.ty().dest_fun().is_some() && !wanted.contains(v)) {
            continue;
        }
        rules.push((i, vars));
    }
    loop {
        let before = wanted.len();
        for (i, vars) in &rules {
            if !usable[*i] && (vars.is_empty() || !vars.is_disjoint(&wanted)) {
                usable[*i] = true;
                wanted.extend(vars.iter().cloned());
            }
        }
        if wanted.len() == before {
            break;
        }
    }
    let mut sub = g.clone();
    sub.asms = g.asms.iter().zip(usable).filter_map(|(a, used)| used.then(|| a.clone())).collect();
    k(&sub)
}
