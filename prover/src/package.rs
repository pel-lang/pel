use crate::derive::*;
use crate::script::Script;
use crate::syntax::{lex, show, show_type, strip_app, Parser};
use crate::tactic::parse_cmds;
use crate::Res;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;

mod rules;

pub fn item(s: &mut Script, word: &str, p: &mut Parser) -> Res<()> {
    match word {
        "inductive" => {
            let name = p.id()?;
            let rules = p.eat("[");
            if rules {
                p.need("rules")?;
                p.need("]")?;
            }
            inductive_with(s, &name, &clauses(p)?, !rules)
        }
        "primrec" => {
            let name = p.id()?;
            primrec(s, &name, &clauses(p)?)
        }
        "datatype" => {
            let mut params = vec![];
            if p.eat("(") {
                loop {
                    params.push(p.id()?);
                    if !p.eat(",") {
                        break;
                    }
                }
                p.need(")")?;
            } else if matches!(p.peek(), Some(crate::syntax::Tok::Id(v)) if v.starts_with('\'')) {
                params.push(p.id()?);
            }
            let name = p.id()?;
            p.need("=")?;
            let mut cons = vec![];
            loop {
                let c = p.id()?;
                let mut args = vec![];
                while !p.at("|") && !p.at(";") {
                    if p.eat(&name) {
                        args.push(None);
                    } else if p.eat("(") {
                        args.push(Some(p.ty()?));
                        p.need(")")?;
                    } else {
                        let one = [p.toks[p.pos].clone()];
                        args.push(Some(Parser { toks: &one, pos: 0 }.ty()?));
                        p.pos += 1;
                    }
                }
                cons.push(Con { name: c, args });
                if !p.eat("|") {
                    break;
                }
            }
            p.need(";")?;
            datatype(s, &name, &params, &cons)
        }
        other => Err(format!("line {}: unknown command {other}", p.line())),
    }
}

fn clauses(p: &mut Parser) -> Res<Term> {
    p.need(":")?;
    let t = p.statement()?;
    p.need(";")?;
    Ok(t)
}

fn prove(s: &Script, goal: &Term, script: &str) -> Res<Thm> {
    let text = format!("{script}\nqed");
    let toks = lex(&text)?;
    let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
    s.ctx.prove(goal, &cmds).map_err(|e| format!("{}:\n{script}\n{e}", show(goal)))
}

fn prove_text(s: &mut Script, name: &str, goal: &str, script: &str, simp: bool) -> Res<()> {
    let th = prove(s, &crate::syntax::term(goal)?, script)?;
    s.save(name, &th, simp)
}

fn conjs(t: &Term) -> Vec<Term> {
    let mut pending = vec![t.clone()];
    let mut all = Vec::new();
    while let Some(next) = pending.pop() {
        if let Some((left, right)) = dest_binary("/\\", &next) {
            pending.push(right);
            pending.push(left);
        } else {
            all.push(next);
        }
    }
    all
}

fn strip_all(t: &Term) -> Res<(Vec<Term>, Term)> {
    let (mut vars, mut t) = (vec![], t.clone());
    while let Some(f) = dest_unary("!", &t) {
        let Kind::Abs(hint, _) = f.kind() else { break };
        let x = Term::var(hint, f.ty().dest_fun().ok_or("bad quantifier")?.0.clone())?;
        t = f.open(&x)?;
        vars.push(x);
    }
    Ok((vars, t))
}

fn swap(t: &Term, from: &Term, to: &Term) -> Res<Term> {
    Term::abs(from, t)?.open(to)
}

fn list_conj(op: &str, list: &[Term]) -> Res<Term> {
    let (last, rest) = list.split_last().ok_or("empty list")?;
    rest.iter().rev().try_fold(last.clone(), |t, a| binary(op, a, &t))
}

fn all_of(vars: &[Term], t: &Term, op: &str) -> Res<Term> {
    vars.iter().rev().try_fold(t.clone(), |t, x| quant(op, x, &t))
}

fn relation(name: &str, t: &Term) -> Res<Term> {
    let mut free = vec![];
    t.free_vars(&mut free);
    match &free[..] {
        [v] if matches!(v.kind(), Kind::Var(n) if &**n == name) => Ok(v.clone()),
        _ => {
            let names: Vec<String> = free.iter().map(show).collect();
            Err(format!("{name}: unexpected free variables {}", names.join(", ")))
        }
    }
}

pub fn inductive(s: &mut Script, name: &str, t: &Term) -> Res<()> {
    inductive_with(s, name, t, true)
}

fn exact_closure(def: &Thm, args: &[Term], r: &Term, closed: &Term) -> Res<(Thm, Thm)> {
    let at = args.iter().try_fold(def.clone(), |th, x| spec(x, &th))?;
    let (forward, back) = eq_imp(&at)?;
    let (relation, _) = at.dest_eq().ok_or("expected a relation definition")?;
    let instance = spec(r, &undisch(&forward)?)?;
    let step = mp(&instance, &Thm::assume(closed)?)?;
    let each = gen_all(args, &disch(relation, &step)?)?;
    Ok((gen(r, &disch(closed, &each)?)?, gen_all(args, &back)?))
}

fn inductive_with(s: &mut Script, name: &str, t: &Term, cases: bool) -> Res<()> {
    let rel = relation(name, t)?;
    let (mut ty, mut args) = (rel.ty().clone(), vec![]);
    while let Some((a, b)) = ty.dest_fun().map(|(a, b)| (a.clone(), b.clone())) {
        args.push(Term::var(&format!("a{}", args.len()), a)?);
        ty = b;
    }
    let call = |r: &Term| args.iter().try_fold(r.clone(), |f, a| Term::app(&f, a));
    let r = Term::var("closed__", rel.ty().clone())?;
    let closed_r = swap(t, &rel, &r)?;
    let body = quant("!", &r, &binary("==>", &closed_r, &call(&r)?)?)?;
    let lam = args.iter().rev().try_fold(body, |b, a| Term::abs(a, &b))?;
    s.define(name, &lam, args.len())?;
    let c = Term::constant(name, rel.ty().clone())?;
    let list = conjs(t);
    let n = list.len();
    let (def, induct) = (format!("{name}_def"), format!("{name}_induct"));
    if !cases {
        let (induction, fold) = exact_closure(&s.ctx.thms[&def], &args, &r, &closed_r)?;
        let rules = rules::derive(&list, &rel, &c, &r, &closed_r, &induction, &fold)?;
        s.save(&induct, &induction, false)?;
        for (i, proof) in rules.iter().enumerate() {
            s.save(&format!("{name}_rule{}", i + 1), proof, false)?;
        }
        return Ok(());
    }
    let each = all_of(&args, &binary("==>", &call(&c)?, &call(&r)?)?, "!")?;
    let goal = quant("!", &r, &binary("==>", &closed_r, &each)?)?;
    let h = n + 1;
    let script = format!("intro; unfold_at h{h} [{def}]; apply h{h} >> assumption");
    let (th, fold) = match prove(s, &goal, &script) {
        Ok(th) => (th, None),
        Err(e) if crate::heap::gave() => return Err(e),
        Err(_) => {
            let (th, fold) = exact_closure(&s.ctx.thms[&def], &args, &r, &closed_r)?;
            (th, Some(fold))
        }
    };
    s.save(&induct, &th, false)?;
    let (mut choices, mut bare) = (vec![], vec![]);
    for (i, clause) in list.iter().enumerate() {
        let clause = swap(clause, &rel, &c)?;
        let (vars, mut body) = strip_all(&clause)?;
        let mut prems: Vec<Term> = vec![];
        while let Some((a, b)) = dest_binary("==>", &body) {
            prems.extend(conjs(&a));
            body = b;
        }
        let quoted: String = vars.iter().map(|v| format!(" \"{}\"", show(v))).collect();
        let close = format!(
            "intro; note ind {induct} \"closed__\"; apply h{}{quoted} >> assumption | apply ind >> assumption",
            prems.len() + i + 1
        );
        let rule = format!("{name}_rule{}", i + 1);
        let th = match &fold {
            Some(fold) => {
                let goal = binary("==>", fold.concl(), &clause)?;
                let script = format!("take restore; intro; apply restore; {close}");
                mp(&prove(s, &goal, &script)?, fold)?
            }
            None => prove(s, &clause, &format!("intro; unfold [{def}]; {close}"))?,
        };
        s.save(&rule, &th, false)?;
        bare.push(vars.is_empty() && prems.is_empty());
        let mut parts = vec![];
        for (a, b) in args.iter().zip(strip_app(&body).1) {
            parts.push(Term::eq(a, &b)?);
        }
        parts.extend(prems);
        choices.push((vars, parts));
    }
    let mut disj = vec![];
    for (vars, parts) in &choices {
        disj.push(all_of(vars, &list_conj("/\\", parts)?, "?")?);
    }
    let disj = list_conj("\\/", &disj)?;
    let strong = binary("/\\", &call(&c)?, &disj)?;
    let goal = all_of(&args, &binary("==>", &call(&c)?, &strong)?, "!")?;
    let mut script = format!("apply {induct}\n");
    for (i, (vars, _)) in choices.iter().enumerate() {
        let pick = "right; ".repeat(i) + if i + 1 < n { "left; " } else { "" };
        let names: Vec<String> = vars.iter().map(|v| format!("\"{}\"", show(v))).collect();
        let names = names.join(" ");
        let exists = if names.is_empty() { String::new() } else { format!("exists {names}; ") };
        let (open, close) = match bare[i] {
            true => ("", ""),
            false => ("{ intro; split ", "}"),
        };
        script.push_str(&format!(
            "{open}{{ apply {name}_rule{} {names} >> assumption }} \
             {{ {pick}{exists}conjs >> assumption | simp }} {close}\n",
            i + 1
        ));
    }
    let strong = prove(s, &goal, &script)?;
    let mut th = strong;
    for a in &args {
        th = spec(a, &th)?;
    }
    let th = disch(&call(&c)?, &conjunct2(&undisch(&th)?)?)?;
    s.save(&format!("{name}_cases"), &gen_all(&args, &th)?, false)
}

pub struct Con {
    name: String,
    args: Vec<Option<Type>>,
}

struct Shape {
    all: String,
    plain: Vec<String>,
    recs: Vec<String>,
    names: Vec<String>,
    slot: Vec<usize>,
}

pub fn datatype(s: &mut Script, t: &str, params: &[String], cons: &[Con]) -> Res<()> {
    let mut used = std::collections::BTreeSet::new();
    for ty in cons.iter().flat_map(|c| c.args.iter().flatten()) {
        ty.vars(&mut used);
    }
    let named: Vec<&str> = used.iter().map(|v| &**v).collect();
    let given: Vec<&str> = params.iter().map(String::as_str).collect();
    if named != given || params.iter().any(|v| !v.starts_with('\'') || v == "'r") {
        return Err(format!("datatype {t}: the type variables {} must be the ones its constructors use, in order, and not 'r", given.join(", ")));
    }
    let tt = match params.len() {
        0 => t.to_string(),
        1 => format!("{} {t}", params[0]),
        _ => format!("({}) {t}", params.join(", ")),
    };
    let tt = tt.as_str();
    let mut slots: Vec<String> = vec![];
    let mut places: Vec<Vec<usize>> = vec![];
    for c in cons {
        let mut mine: Vec<usize> = vec![];
        for ty in c.args.iter().flatten() {
            let ty = format!("({})", show_type(ty));
            let free = (0..slots.len()).find(|i| slots[*i] == ty && !mine.contains(i));
            mine.push(free.unwrap_or(slots.len()));
            if free.is_none() {
                slots.push(ty);
            }
        }
        places.push(mine);
    }
    let label_ty = slots.iter().rev().fold(String::new(), |r, a| match r.is_empty() {
        true => a.clone(),
        false => format!("({a} # {r})"),
    });
    let label_ty = match label_ty.is_empty() {
        true => "num".to_string(),
        false => format!("(num # {label_ty})"),
    };
    let tree = format!("({label_ty} tree)");
    let empty: Vec<String> = slots.iter().map(|a| format!("(@x:{a}. T)")).collect();
    let is = format!("IS_{t}");
    let (abs, rep) = (format!("abs_{t}"), format!("rep_{t}"));
    let mut shapes = vec![];
    let (mut nodes, mut raw) = (vec![], vec![]);
    for (i, c) in cons.iter().enumerate() {
        let slot = places[i].clone();
        let mut sh = Shape { all: String::new(), plain: vec![], recs: vec![], names: vec![], slot };
        let mut values = empty.clone();
        for (k, a) in c.args.iter().enumerate() {
            let x = format!("x{k}");
            match a {
                Some(ty) => {
                    values[sh.slot[sh.plain.len()]] = x.clone();
                    sh.all.push_str(&format!(" ({x}:{})", show_type(ty)));
                    sh.plain.push(x.clone());
                }
                None => {
                    sh.all.push_str(&format!(" ({x}:{tt})"));
                    sh.recs.push(x.clone());
                }
            }
            sh.names.push(x);
        }
        let label = std::iter::once(i.to_string()).chain(values).collect::<Vec<_>>().join(", ");
        let kids = |wrap: &dyn Fn(&str) -> String| {
            let mut body = format!("(Leaf:{tree})");
            for (k, x) in sh.recs.iter().enumerate().rev() {
                body = format!("(if n = {k} then {} else {body})", wrap(x));
            }
            format!("(Node ({label}) (\\n. {body}))")
        };
        nodes.push(kids(&|x| format!("{rep} {x}")));
        raw.push(kids(&|x| x.to_string()));
        shapes.push(sh);
    }
    let mut rules = vec![];
    for (sh, node) in shapes.iter().zip(&raw) {
        let mut head = sh.all.replace(&format!(":{tt})"), &format!(":{tree})"));
        if !head.is_empty() {
            head = format!("!{head}. ");
        }
        let prems: Vec<String> = sh.recs.iter().map(|x| format!("{is} {x}")).collect();
        let prems = if prems.is_empty() { String::new() } else { prems.join(" /\\ ") + " ==> " };
        rules.push(format!("({head}{prems}{is} {node})"));
    }
    inductive(s, &is, &crate::syntax::term(&rules.join(" /\\ "))?)?;
    let base = shapes.iter().position(|c| c.recs.is_empty()).ok_or("the type would be empty")?;
    let mut witness = s.ctx.thms[&format!("{is}_rule{}", base + 1)].clone();
    while let Some((x, _)) = open_quant("!", witness.concl()) {
        let any = select(&x, &crate::syntax::term("T")?)?;
        witness = spec(&any, &witness)?;
    }
    let (a, b) = pel_hol::thm::define_type(t, &abs, &rep, &witness)?;
    if pel_hol::term::type_arity(t) != Some(params.len()) {
        return Err(format!("datatype {t}: the type variables do not match"));
    }
    s.save(&format!("{t}_abs_rep"), &gen_free(&a)?, false)?;
    s.save(&format!("{t}_rep_abs"), &gen_free(&b)?, false)?;
    prove_text(
        s,
        &format!("{t}_is_rep"),
        &format!("!t. {is} ({rep} t)"),
        &format!("intro; rewrite [{t}_rep_abs]; simp [{t}_abs_rep]"),
        false,
    )?;
    prove_text(
        s,
        &format!("{t}_back"),
        &format!("!r. {is} r ==> {rep} ({abs} r) = r"),
        &format!("intro; use {t}_rep_abs \"r\"; by [h1, h2]"),
        false,
    )?;
    prove_text(
        s,
        &format!("{t}_rep_inj"),
        &format!("!s t. {rep} s = {rep} t ==> s = t"),
        &format!("intro; use {t}_abs_rep \"s\"; use {t}_abs_rep \"t\"; by [h1, h2, h3]"),
        false,
    )?;
    let bind = |sh: &Shape| if sh.all.is_empty() { String::new() } else { format!("!{}. ", sh.all) };
    let call = |c: &Con, sh: &Shape| match sh.names.is_empty() {
        true => c.name.clone(),
        false => format!("({} {})", c.name, sh.names.join(" ")),
    };
    for (i, (c, sh)) in cons.iter().zip(&shapes).enumerate() {
        let lam = if sh.all.is_empty() { String::new() } else { format!("\\{}. ", sh.all) };
        let def = crate::syntax::term(&format!("{lam}{abs} {}", nodes[i]))?;
        s.define(&c.name, &def, sh.names.len())?;
        prove_text(
            s,
            &format!("{t}_rep_{}", c.name),
            &format!("{}{rep} {} = {}", bind(sh), call(c, sh), nodes[i]),
            &format!(
                "intro; unfold [{}_def]; apply {t}_back; apply {is}_rule{} >> apply {t}_is_rep",
                c.name,
                i + 1
            ),
            false,
        )?;
    }
    let primed = |text: &str, names: &[String]| {
        names.iter().fold(text.to_string(), |t, x| t.replace(x.as_str(), &format!("{x}b")))
    };
    for (i, (c, sh)) in cons.iter().zip(&shapes).enumerate() {
        let one = call(c, sh);
        for (d, dh) in cons.iter().zip(&shapes).skip(i + 1) {
            let two = primed(&call(d, dh), &dh.names);
            let bind2 = primed(&bind(dh), &dh.names);
            prove_text(
                s,
                &format!("{t}_{}_{}", c.name, d.name),
                &format!("{}{bind2}~({one} = {two})", bind(sh)),
                &format!(
                    "intro; have same \"{rep} {one} = {rep} {two}\" {{ rewrite [h1] }}\n\
                     unfold_at same [{t}_rep_{}, {t}_rep_{}]; clear h1; simp_at h2",
                    c.name, d.name
                ),
                true,
            )?;
        }
        if sh.names.is_empty() {
            continue;
        }
        let two = primed(&one, &sh.names);
        let eqs: Vec<String> = sh.names.iter().map(|x| format!("{x} = {x}b")).collect();
        let mut script = String::from("intro; split\n{ intro; conjs\n");
        for x in &sh.names {
            let (start, side) = match sh.recs.iter().position(|r| r == x) {
                Some(k) => (format!("apply {t}_rep_inj; "), format!("KID ({rep} @) {k}")),
                None => (String::new(), format!("LABEL_OF ({rep} @)")),
            };
            let (l, r) = (side.replace('@', &one), side.replace('@', &two));
            script.push_str(&format!(
                "{{ {start}have same \"{l} = {r}\" {{ rewrite [h1] }}\n\
                 unfold_at same [{t}_rep_{}]; clear h1; simp_at h2; assumption }}\n",
                c.name
            ));
        }
        script.push_str("}\n{ intro; simp }");
        let goal = format!(
            "{}{}{one} = {two} <=> {}",
            bind(sh),
            primed(&bind(sh), &sh.names),
            eqs.join(" /\\ ")
        );
        prove_text(s, &format!("{t}_{}_inj", c.name), &goal, &script, true)?;
    }
    induction(s, t, cons, &shapes, &raw, &bind, &call)?;
    recursion(s, (t, tt), cons, &shapes, slots.len(), &label_ty, &call)
}

type Text<'a> = &'a dyn Fn(&Con, &Shape) -> String;

fn induction(
    s: &mut Script,
    t: &str,
    cons: &[Con],
    shapes: &[Shape],
    raw: &[String],
    bind: &dyn Fn(&Shape) -> String,
    call: Text,
) -> Res<()> {
    let (is, abs, rep) = (format!("IS_{t}"), format!("abs_{t}"), format!("rep_{t}"));
    let mut cases = vec![];
    let mut script = format!(
        "intro; have all \"!r. {is} r ==> {is} r /\\ P ({abs} r)\" {{ apply {is}_induct\n"
    );
    for (i, (c, sh)) in cons.iter().zip(shapes).enumerate() {
        let prems: Vec<String> = sh.recs.iter().map(|x| format!("P {x}")).collect();
        let prems = if prems.is_empty() { String::new() } else { prems.join(" /\\ ") + " ==> " };
        cases.push(format!("({}{prems}P {})", bind(sh), call(c, sh)));
        let wrap = |x: &String| match sh.recs.contains(x) {
            true => format!("({abs} {x})"),
            false => x.clone(),
        };
        let args: Vec<String> = sh.names.iter().map(wrap).collect();
        let (open, close) = match sh.names.is_empty() {
            true => ("", ""),
            false => ("{ intro; split ", "}"),
        };
        script.push_str(&format!(
            "{open}{{ apply {is}_rule{k} >> assumption }}\n\
             {{ have eqn \"{abs} {} = {} {}\" {{ simp [{}_def, {t}_back] }}\n\
             rewrite [eqn]; apply h{k} >> assumption }} {close}\n",
            raw[i],
            c.name,
            args.join(" "),
            c.name,
            k = i + 1
        ));
    }
    script.push_str(&format!(
        "}}\nnote a {t}_is_rep \"t\"; note b all \"{rep} t\"\n\
         have c \"P ({abs} ({rep} t))\" {{ by [b] }}\nunfold_at c [{t}_abs_rep]; assumption"
    ));
    let goal = format!("!P. {} ==> !t. P t", cases.join(" /\\ "));
    prove_text(s, &format!("{t}_induct"), &goal, &script, false)?;
    let (mut parts, mut script) = (vec![], format!("apply {t}_induct\n"));
    for (i, (c, sh)) in cons.iter().zip(shapes).enumerate() {
        let ex = if sh.all.is_empty() { String::new() } else { format!("?{}. ", sh.all) };
        parts.push(format!("({ex}t = {})", call(c, sh)));
        let pick = "right; ".repeat(i) + if i + 1 < cons.len() { "left; " } else { "" };
        let names: Vec<String> = sh.names.iter().map(|x| format!("\"{x}\"")).collect();
        let exists = if names.is_empty() { String::new() } else { format!("exists {}; ", names.join(" ")) };
        script.push_str(&format!("{{ intro; {pick}{exists}simp }}\n"));
    }
    prove_text(s, &format!("{t}_cases"), &format!("!t. {}", parts.join(" \\/ ")), &script, false)
}

fn recursion(
    s: &mut Script,
    (t, tt): (&str, &str),
    cons: &[Con],
    shapes: &[Shape],
    slots: usize,
    label_ty: &str,
    call: Text,
) -> Res<()> {
    let (abs, rep) = (format!("abs_{t}"), format!("rep_{t}"));
    let (mut head, mut eqs, mut body) = (String::new(), vec![], "(@x:'r. T)".to_string());
    let mut branches = vec![];
    for (i, (c, sh)) in cons.iter().zip(shapes).enumerate() {
        let mut ty = String::new();
        for a in &c.args {
            let a = a.as_ref().map_or(tt.to_string(), show_type);
            ty.push_str(&format!("({a}) -> "));
        }
        ty.push_str(&"'r -> ".repeat(sh.recs.len()));
        head.push_str(&format!(" (f{i}:{ty}'r)"));
        let results: String = sh.recs.iter().map(|x| format!(" (g {x})")).collect();
        let bind = if sh.all.is_empty() { String::new() } else { format!("!{}. ", sh.all) };
        let args: String = sh.names.iter().map(|x| format!(" {x}")).collect();
        eqs.push(format!("({bind}g {} = f{i}{args}{results})", call(c, sh)));
        let mut value = format!("f{i}");
        let mut kid = 0;
        let mut places = sh.slot.iter();
        for a in &c.args {
            match a {
                Some(_) => {
                    let depth = places.next().ok_or("bad shape")? + 1;
                    let mut part = "l".to_string();
                    for _ in 0..depth {
                        part = format!("(SND {part})");
                    }
                    value.push(' ');
                    value.push_str(&if depth < slots { format!("(FST {part})") } else { part });
                }
                None => {
                    value.push_str(&format!(" ({abs} (k {kid}))"));
                    kid += 1;
                }
            }
        }
        for j in 0..kid {
            value.push_str(&format!(" (r {j})"));
        }
        branches.push(value);
    }
    let tag = if slots == 0 { "l" } else { "FST l" };
    for (i, value) in branches.iter().enumerate().rev() {
        body = format!("(if {tag} = {i} then {value} else {body})");
    }
    let reps: Vec<String> = cons.iter().map(|c| format!("{t}_rep_{}", c.name)).collect();
    let script = format!(
        "intro; use tree_rec \"@x:'r. T\" \
         \"\\(l:{label_ty}) (k:num -> {label_ty} tree) (r:num -> 'r). {body}\"\n\
         exists \"\\(t:{tt}). g ({rep} t)\"\n\
         conjs >> simp [{}, {t}_abs_rep]",
        reps.join(", ")
    );
    prove_text(s, &format!("{t}_rec"), &format!("!{head}. ?g. {}", eqs.join(" /\\ ")), &script, false)
}

fn replace_sub(t: &Term, from: &Term, to: &Term) -> Res<Term> {
    if t == from {
        return Ok(to.clone());
    }
    match t.kind() {
        Kind::App(f, x) => Term::app(&replace_sub(f, from, to)?, &replace_sub(x, from, to)?),
        Kind::Abs(hint, _) => {
            let x = fresh(hint, t.ty().dest_fun().ok_or("bad abstraction")?.0)?;
            Term::abs(&x, &replace_sub(&t.open(&x)?, from, to)?)
        }
        _ => Ok(t.clone()),
    }
}

pub fn primrec(s: &mut Script, name: &str, t: &Term) -> Res<()> {
    let f = relation(name, t)?;
    let (from, result) = f.ty().dest_fun().ok_or("primrec needs a function")?;
    let Type::App(data, args) = from else { return Err(format!("{} is not a datatype", show_type(from))) };
    let mut map = vec![("'r".into(), result.clone())];
    if let Some(Type::App(_, vars)) = pel_hol::term::const_type(&format!("rep_{data}")).as_ref().and_then(|t| t.dest_fun()).map(|t| t.0.clone()) {
        for (v, a) in vars.iter().zip(args.iter()) {
            if let Type::Var(v) = v {
                map.push((v.clone(), a.clone()));
            }
        }
    }
    let mut rec = match s.ctx.thms.get(&format!("{data}_rec")) {
        Some(th) => Thm::inst_type(&map, th)?,
        None => return Err(format!("{} is not a datatype", show_type(from))),
    };
    for clause in conjs(t) {
        let (vars, eq) = strip_all(&clause)?;
        let (l, r) = eq.dest_eq().ok_or("primrec needs equations")?;
        let (head, args) = strip_app(l);
        let Some((pattern, extra)) = args.split_first() else { return Err("bad equation".into()) };
        let (_, fields) = strip_app(pattern);
        if head != f || !fields.iter().chain(extra).all(|x| vars.contains(x)) {
            return Err(format!("bad equation {}", show(&clause)));
        }
        let mut body = extra.iter().rev().try_fold(r.clone(), |b, x| Term::abs(x, &b))?;
        let mut results = vec![];
        for x in fields.iter().filter(|x| x.ty() == from) {
            let value = fresh("r", result)?;
            body = replace_sub(&body, &Term::app(&f, x)?, &value)?;
            results.push(value);
        }
        if body.has_free(&f) {
            return Err(format!("recursion is not structural in {}", show(&clause)));
        }
        let lam = fields.iter().chain(&results).rev().try_fold(body, |b, x| Term::abs(x, &b))?;
        rec = spec(&lam, &rec)?;
    }
    let raw = format!("{name}_raw");
    s.specify(&raw, name, &beta_rule(&rec)?)?;
    let goal = swap(t, &f, &Term::constant(name, f.ty().clone())?)?;
    let th = prove(s, &goal, &format!("conjs >> intro >> rewrite [{raw}]"))?;
    s.save(&format!("{name}_def"), &th, true)
}
