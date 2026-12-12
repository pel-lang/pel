use crate::lower::{signature, spec, Place, Scope};
use crate::syntax::{EnumDef, Expr, ExprKind, FnDef, Item, Pattern, Type, TypeDef};
use crate::Res;
use std::cell::RefCell;
use std::collections::HashMap;

type Fields = Vec<(String, Type)>;

thread_local! {
    static RAW: RefCell<HashMap<String, FnDef>> = RefCell::new(HashMap::new());
    static STRUCTS: RefCell<Vec<(String, Fields)>> = const { RefCell::new(vec![]) };
    static ENUMS: RefCell<Vec<EnumDef>> = const { RefCell::new(vec![]) };
}

pub fn keep(items: &[Item], structs: &[(String, Fields)]) {
    ENUMS.with(|all| {
        let mut all = all.borrow_mut();
        for i in items {
            if let Item::Enum(d) = i {
                all.retain(|e| e.name != d.name);
                all.push(d.clone());
            }
        }
    });
    let enums: Vec<String> = ENUMS.with(|all| all.borrow().iter().map(|e| e.name.clone()).collect());
    STRUCTS.with(|all| {
        let mut all = all.borrow_mut();
        for (n, f) in structs.iter().filter(|s| !enums.contains(&s.0)) {
            all.retain(|s| s.0 != *n);
            all.push((n.clone(), f.clone()));
        }
    });
    RAW.with(|all| {
        let mut all = all.borrow_mut();
        for i in items {
            if let Item::Fn(f) = i {
                if !f.ghost {
                    all.insert(f.name.clone(), f.clone());
                }
            }
        }
    });
}

#[derive(Clone, PartialEq)]
enum Part {
    Num(Option<i128>),
    Data(String),
    Seq,
}

#[derive(Clone)]
struct Ty {
    name: String,
    fields: Vec<(String, Part)>,
    variants: Option<Vec<(String, Vec<Part>)>>,
    maps: Vec<Vec<usize>>,
}

fn payload(t: &Ty, v: usize, a: &[String]) -> Res<(Vec<String>, Vec<String>)> {
    let mut starts = vec![];
    let mut at = 1;
    for (_, p) in &t.fields {
        starts.push(at);
        at += match p {
            Part::Num(_) => 1,
            Part::Data(u) => words(u)?.len(),
            Part::Seq => 0,
        };
    }
    let ps = &t.variants.as_ref().ok_or("not an enum")?[v].1;
    let (mut args, mut tys) = (vec![], vec![]);
    for (j, p) in ps.iter().enumerate() {
        let mut pos = starts[t.maps[v][j]];
        args.push(term(p, a, &mut pos)?);
        tys.push(hol(p));
    }
    Ok((args, tys))
}

const KEPT: [&str; 8] = ["one", "ro", "mut", "wro", "wmut", "num", "stack", "val"];

fn small(t: &str) -> Option<Option<i128>> {
    match t {
        "u8" => Some(Some(256)),
        "u16" => Some(Some(1 << 16)),
        "u32" => Some(Some(1i128 << 32)),
        "u64" | "usize" => Some(None),
        _ => None,
    }
}

fn is_type(name: &str) -> bool {
    STRUCTS.with(|s| s.borrow().iter().any(|d| d.0 == name)) || ENUMS.with(|e| e.borrow().iter().any(|d| d.name == name))
}

fn part(t: &Type) -> Res<Part> {
    match t {
        Type::Name(n, _) if n == "bool" => Ok(Part::Num(Some(2))),
        Type::Name(n, _) => match small(n) {
            Some(l) => Ok(Part::Num(l)),
            None if is_type(n) => Ok(Part::Data(n.clone())),
            None => Err(format!("a field of type {n}")),
        },
        Type::Slice(false, e, _) if e == "u8" || e == "u64" => Ok(Part::Seq),
        _ => Err("a field that is a &mut slice".into()),
    }
}

fn ty(name: &str) -> Res<Ty> {
    if KEPT.contains(&name) {
        return Err(format!("the type name {name}"));
    }
    let open = ENUMS.with(|e| e.borrow().iter().any(|d| d.name == name));
    if let Some(fields) = STRUCTS.with(|s| s.borrow().iter().find(|d| d.0 == name && !open).map(|d| d.1.clone())) {
        let mut out = vec![];
        for (f, t) in &fields {
            out.push((f.clone(), part(t)?));
        }
        return Ok(Ty { name: name.to_string(), fields: out, variants: None, maps: vec![] });
    }
    let Some(d) = ENUMS.with(|e| e.borrow().iter().find(|d| d.name == name).cloned()) else {
        return Err(format!("the type {name}"));
    };
    let mut variants = vec![];
    for (v, ts) in &d.variants {
        let mut ps = vec![];
        for t in ts {
            let p = part(t)?;
            if p == Part::Seq {
                return Err("an enum that holds a slice".into());
            }
            ps.push(p);
        }
        variants.push((v.clone(), ps));
    }
    let (slots, maps) = crate::tags::layout(&d);
    let mut fields = vec![];
    for (j, t) in slots.iter().enumerate() {
        fields.push((format!("pel__p{j}"), part(t)?));
    }
    Ok(Ty { name: name.to_string(), fields, variants: Some(variants), maps })
}

fn words(name: &str) -> Res<Vec<Option<i128>>> {
    let t = ty(name)?;
    let mut out = vec![];
    if let Some(vs) = &t.variants {
        out.push(Some(vs.len() as i128));
    }
    for (_, p) in &t.fields {
        match p {
            Part::Num(l) => out.push(*l),
            Part::Data(u) => {
                if !seqs(u)?.is_empty() {
                    return Err("a slice inside a nested type".into());
                }
                out.extend(words(u)?)
            }
            Part::Seq => {}
        }
    }
    Ok(out)
}

pub fn packed(name: &str) -> Option<Vec<(u32, u32)>> {
    if !seqs(name).ok()?.is_empty() {
        return None;
    }
    let mut out = vec![];
    let mut at = 0u32;
    for l in words(name).ok()? {
        let bits = match l {
            Some(l) => (128 - (l - 1).leading_zeros()).max(1),
            None => 64,
        };
        out.push((at, bits));
        at += bits;
    }
    (at <= 64 && !out.is_empty()).then_some(out)
}

fn seqs(name: &str) -> Res<Vec<String>> {
    let t = ty(name)?;
    Ok(t.fields.iter().filter(|f| f.1 == Part::Seq).map(|f| f.0.clone()).collect())
}

fn leaves(prefix: &str, name: &str) -> Res<(Vec<String>, Vec<String>)> {
    let t = ty(name)?;
    let (mut ws, mut ss) = (vec![], vec![]);
    if let Some(vs) = &t.variants {
        ws.push(format!("{prefix}_pel__tag{}", vs.len()));
    }
    for (f, p) in &t.fields {
        let n = format!("{prefix}_{f}");
        match p {
            Part::Num(_) => ws.push(n),
            Part::Data(u) => {
                let (a, b) = leaves(&n, u)?;
                ws.extend(a);
                ss.extend(b);
            }
            Part::Seq => ss.push(n),
        }
    }
    Ok((ws, ss))
}

fn cons(name: &str, v: &str, args: &[String]) -> String {
    match args.is_empty() {
        true => format!("spec_{name}_{v}"),
        false => format!("(spec_{name}_{v} {})", args.join(" ")),
    }
}

fn term(p: &Part, a: &[String], at: &mut usize) -> Res<String> {
    Ok(match p {
        Part::Num(_) => {
            *at += 1;
            a[*at - 1].clone()
        }
        Part::Data(u) => {
            let k = words(u)?.len();
            *at += k;
            format!("(dec_{u} {})", a[*at - k..*at].join(" "))
        }
        Part::Seq => String::new(),
    })
}

fn decoded(name: &str, a: &[String], d: &[String]) -> Res<String> {
    let t = ty(name)?;
    match &t.variants {
        None => {
            let (mut at, mut s, mut args) = (0, 0, vec![]);
            for (_, p) in &t.fields {
                match p {
                    Part::Seq => {
                        args.push(d[s].clone());
                        s += 1;
                    }
                    _ => args.push(term(p, a, &mut at)?),
                }
            }
            Ok(cons(name, "mk", &args))
        }
        Some(vs) => {
            let mut arms = vec![];
            for (vi, (v, _)) in vs.iter().enumerate() {
                let (args, _) = payload(&t, vi, a)?;
                arms.push(cons(name, v, &args));
            }
            let mut out = arms.last().cloned().unwrap_or_default();
            for (i, arm) in arms.iter().enumerate().rev().skip(1) {
                out = format!("(if {} = {i} then {arm} else {out})", a[0]);
            }
            Ok(out)
        }
    }
}

fn hol(p: &Part) -> String {
    match p {
        Part::Num(_) => "num".into(),
        Part::Data(u) => format!("spec_{u}"),
        Part::Seq => "seq".into(),
    }
}

fn typedef(name: &str) -> Res<TypeDef> {
    let t = ty(name)?;
    let s = |p: &Part| match p {
        Part::Num(_) => "int".to_string(),
        Part::Data(u) => u.clone(),
        Part::Seq => "[u8]".to_string(),
    };
    let variants = match &t.variants {
        None => vec![("mk".to_string(), t.fields.iter().map(|f| s(&f.1)).collect())],
        Some(vs) => vs.iter().map(|(v, ps)| (v.clone(), ps.iter().map(s).collect())).collect(),
    };
    Ok(TypeDef { line: 0, name: name.to_string(), params: vec![], variants })
}

fn off(a: &str, j: usize) -> String {
    match j {
        0 if a.contains(' ') => format!("({a})"),
        0 => a.to_string(),
        _ => format!("({a} + {})", 8 * j),
    }
}

fn names(k: usize, p: &str) -> Vec<String> {
    (0..k).map(|j| format!("{p}{j}")).collect()
}

fn binders(xs: &[String], t: &str) -> String {
    xs.iter().map(|x| format!(" ({x}:{t})")).collect()
}

fn fits(a: &[String], ws: &[Option<i128>]) -> String {
    let parts: Vec<String> = ws.iter().zip(a).filter_map(|(l, x)| l.map(|l| format!("{x} < {l}"))).collect();
    match parts.is_empty() {
        true => "T".into(),
        false => parts.join(" /\\ "),
    }
}

fn order(all: &[String]) -> Res<Vec<String>> {
    fn visit(n: &str, out: &mut Vec<String>, open: &mut Vec<String>) -> Res<()> {
        if out.iter().any(|x| x == n) {
            return Ok(());
        }
        if open.iter().any(|x| x == n) {
            return Err(format!("the type {n} holds itself"));
        }
        open.push(n.to_string());
        for (_, p) in ty(n)?.fields {
            if let Part::Data(u) = p {
                visit(&u, out, open)?;
            }
        }
        open.pop();
        out.push(n.to_string());
        Ok(())
    }
    let mut out = vec![];
    for n in all {
        visit(n, &mut out, &mut vec![])?;
    }
    Ok(out)
}

pub fn types() -> Vec<String> {
    let enums: Vec<String> = ENUMS.with(|e| e.borrow().iter().map(|d| d.name.clone()).collect());
    let mut all: Vec<String> = STRUCTS.with(|s| s.borrow().iter().map(|d| d.0.clone()).filter(|n| !enums.contains(n)).collect());
    all.extend(enums);
    all.sort();
    let ok: Vec<String> = all.into_iter().filter(|n| words(n).is_ok() && seqs(n).is_ok()).collect();
    order(&ok).unwrap_or_default()
}

fn one(name: &str) -> Res<String> {
    let t = ty(name)?;
    let ws = words(name)?;
    let ss = seqs(name)?;
    let k = ws.len();
    let a = names(k, "a");
    let d = names(ss.len(), "d");
    let mut out = crate::spectype::theory(&typedef(name)?);
    let tn = format!("spec_{name}");
    if t.variants.is_none() {
        let xs = names(t.fields.len(), "x");
        let whole = format!("({tn}_mk {})", xs.join(" "));
        for (i, (f, _)) in t.fields.iter().enumerate() {
            out += &format!("primrec {tn}_{f}: !{}. {tn}_{f} {whole} = x{i};\n\n", xs.join(" "));
        }
    }
    let la = binders(&a, "num");
    let ld = binders(&d, "seq");
    let ds: String = d.iter().map(|x| format!(" {x}")).collect();
    let all: Vec<String> = a.iter().chain(&d).cloned().collect();
    out += &format!("define dec_{name}{la}{ld} = {};\n\n", decoded(name, &a, &d)?);
    out += &format!("define fit_{name}{la} = ({});\n\n", fits(&a, &ws));
    let loads: Vec<String> = (0..k).map(|j| format!("(load 8 h {})", off("a", j))).collect();
    let dec_at = format!("dec_{name} {}", loads.iter().chain(&d).cloned().collect::<Vec<_>>().join(" "));
    out += &format!("define at_{name} a{ld} (x:{tn}) (h:num -> num) = (fit_{name} {} /\\ x = {dec_at});\n\n", loads.join(" "));
    let range = "(!p. a <= p /\\ p < a + 8 * n ==> U p)";
    let vrange = "(!p. a <= p /\\ p < a + 8 * n ==> V p)";
    out += &format!("define rep_{name}_ok (U:num -> bool) (V:num -> bool) a n{ld} (x:{tn}) (h:num -> num) = (n = {k} /\\ a + 8 * n < WORD /\\ {range} /\\ {vrange} /\\ at_{name} a{ds} x h);\n\n");
    out += &format!("define rep_{name} U V a n{ld} (x:{tn}) (D:num -> bool) (E:num -> bool) (h:num -> num) = (D = rng a (8 * n) /\\ E = nob /\\ rep_{name}_ok U V a n{ds} x h);\n\n");
    out += &format!("define rep_{name}_rok (U:num -> bool) a n{ld} (x:{tn}) (h:num -> num) = (n = {k} /\\ a + 8 * n < WORD /\\ {range} /\\ at_{name} a{ds} x h);\n\n");
    out += &format!("define rep_{name}_ro U a n{ld} (x:{tn}) (D:num -> bool) (E:num -> bool) (h:num -> num) = (D = nob /\\ E = rng a (8 * n) /\\ rep_{name}_rok U a n{ds} x h);\n\n");
    out += &format!("define rep_{name}_val{la}{ld} (x:{tn}) = pure (fit_{name} {} /\\ x = dec_{name} {});\n\n", a.join(" "), all.join(" "));
    out += &format!("define room_{name}_ok (U:num -> bool) (V:num -> bool) a n (h:num -> num) = (n = {k} /\\ a + 8 * n < WORD /\\ {range} /\\ {vrange});\n\n");
    out += &format!("define room_{name} U V a n (D:num -> bool) (E:num -> bool) (h:num -> num) = (D = rng a (8 * n) /\\ E = nob /\\ room_{name}_ok U V a n h);\n\n");
    let feet = "[foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def]";
    out += &format!("theorem rep_{name}_feet: !U V a n{ds} x D E h. rep_{name} U V a n{ds} x D E h <=> D = foot_d (Wmu a n SNil) /\\ E = foot_e (Wmu a n SNil) /\\ rep_{name}_ok U V a n{ds} x h\nproof intro; unfold [rep_{name}_def]; unfold {feet}; simp qed\n\n");
    out += &format!("theorem rep_{name}_ro_feet: !U a n{ds} x D E h. rep_{name}_ro U a n{ds} x D E h <=> D = foot_d (Wro a n SNil) /\\ E = foot_e (Wro a n SNil) /\\ rep_{name}_rok U a n{ds} x h\nproof intro; unfold [rep_{name}_ro_def]; unfold {feet}; simp qed\n\n");
    out += &format!("theorem room_{name}_feet: !U V a n D E h. room_{name} U V a n D E h <=> D = foot_d (Wmu a n SNil) /\\ E = foot_e (Wmu a n SNil) /\\ room_{name}_ok U V a n h\nproof intro; unfold [room_{name}_def]; unfold {feet}; simp qed\n\n");
    for j in 0..k {
        let fix = match j {
            0 => String::new(),
            _ => format!("; have z \"a + 8 * {j} = a + {}\" {{ arith }}; rewrite [z]", 8 * j),
        };
        out += &format!(
            "theorem words_{name}_{j}: !a (h:num -> num). sq_at (sq_of {k} (\\i. load 8 h (a + 8 * i))) {j} = load 8 h {}\nproof intro; simp{fix} qed\n\n",
            off("a", j)
        );
    }
    let at: Vec<String> = (0..k).map(|j| format!("(sq_at s {j})")).collect();
    let mut gets = String::new();
    for j in 0..k {
        let z = match j {
            0 => "have z \"a + 0 = a\" { arith }".to_string(),
            _ => format!("have z \"a + 8 * {j} = a + {}\" {{ arith }}", 8 * j),
        };
        gets += &format!("  have e{j} \"load 8 h {} = sq_at s {j}\" {{ have t \"load 8 h (a + 8 * {j}) = sq_at s {j}\" {{ apply l; arith }}; {z}; unfold_at t [z]; assumption }}\n", off("a", j));
    }
    let es: Vec<String> = (0..k).map(|j| format!("e{j}")).collect();
    let dec_s = format!("dec_{name} {}", at.iter().chain(&d).cloned().collect::<Vec<_>>().join(" "));
    let accs: String = ss.iter().map(|f| format!(", {tn}_{f}_def")).collect();
    let close = "split >> { assumption | simp }".to_string();
    out += &format!(
        "theorem at_{name}_of: !a n s h{}. n = {k} /\\ sq_len s = n /\\ (!i. i < n ==> load 8 h (a + 8 * i) = sq_at s i) /\\ fit_{name} {} ==> at_{name} a{ds} ({dec_s}) h\nproof\n  intro\n  have l \"!i. i < n ==> load 8 h (a + 8 * i) = sq_at s i\" {{ assumption }}\n{gets}  unfold [at_{name}_def]; rewrite [{}]\n  {close}\nqed\n\n",
        d.iter().map(|x| format!(" {x}")).collect::<String>(),
        at.join(" "),
        es.join(", ")
    );
    let _ = accs;
    if let Some(vs) = &t.variants {
        let mut hands = vec![];
        let mut sides = vec![];
        let mut at = 1;
        let _ = &mut at;
        for (i, _) in vs.iter().enumerate() {
            let (args, tys) = payload(&t, i, &a)?;
            let arrow: String = tys.iter().map(|t| format!("{t} -> ")).collect();
            hands.push(format!("(b{i}:{arrow}bool)"));
            let call = match args.is_empty() {
                true => format!("b{i}"),
                false => format!("b{i} {}", args.join(" ")),
            };
            sides.push(format!("({} = {i} ==> {call})", a[0]));
        }
        let bs: Vec<String> = (0..vs.len()).map(|i| format!("b{i}")).collect();
        let n = vs.len();
        let mut cases = format!("{{ have e \"{} = {}\" {{ arith }}; simp [spec_{name}_case_def, e] }}", a[0], n - 1);
        for i in (0..n - 1).rev() {
            cases = format!("cases \"{} = {i}\" {{ simp [spec_{name}_case_def] }} {{ {cases} }}", a[0]);
        }
        if n == 1 {
            cases = format!("have e \"{} = 0\" {{ arith }}; simp [spec_{name}_case_def, e]", a[0]);
        }
        out += &format!(
            "theorem dec_{name}_holds: !{} {}. {} < {n} ==> (spec_{name}_case (dec_{name} {}) {} <=> {})\nproof\n  intro; unfold [dec_{name}_def]\n  {cases}\nqed\n\n",
            a.join(" "),
            hands.join(" "),
            a[0],
            a.join(" "),
            bs.join(" "),
            sides.join(" /\\ ")
        );
    }
    let lo: Vec<String> = (0..k).map(|j| format!("have l{j} \"load 8 g {} = load 8 h {}\" {{ apply load_same; intro; apply s; WHICH; rewrite [rng_at]; arith }}", off("a", j), off("a", j))).collect();
    let ls: Vec<String> = (0..k).map(|j| format!("l{j}")).collect();
    for (rep, side, ok) in [(format!("rep_{name}"), "left", format!("rep_{name}_ok")), (format!("rep_{name}_ro"), "right", format!("rep_{name}_rok"))] {
        let (args, set) = match side {
            "left" => (format!("U V a n{ds} x"), "D"),
            _ => (format!("U a n{ds} x"), "E"),
        };
        let args = args.as_str();
        let haves: Vec<String> = lo.iter().map(|l| l.replace("WHICH", &format!("{side}; have q \"{set} = rng a (8 * n)\" {{ assumption }}; rewrite [q]"))).collect();
        out += &format!(
            "theorem {rep}_local: !{}. onlyin ({rep} {args})\nproof\n  intro; unfold [onlyin_def]; intro\n  have s \"!p. D p \\/ E p ==> (g:num -> num) p = h p\" {{ assumption }}\n  unfold_at h1 [{rep}_def, {ok}_def, at_{name}_def]\n  {}\n  unfold [{rep}_def, {ok}_def, at_{name}_def]; rewrite [{}]; conjs >> assumption\nqed\n\n",
            args.split(' ').collect::<Vec<_>>().join(" "),
            haves.join("\n  "),
            ls.join(", ")
        );
    }
    if t.variants.is_none() {
        let mut j = 0;
        for (f, p) in &t.fields {
            match p {
                Part::Num(_) => {
                    out += &format!(
                        "theorem rep_{name}_get_{f}: !U V a n{ds} x B D E h. star (rep_{name} U V a n{ds} x) B D E h ==> load 8 h {} = {tn}_{f} x\nproof\n  intro; unfold_at h1 [star_def, rep_{name}_def, rep_{name}_ok_def, at_{name}_def]\n  have e \"x = {dec_at}\" {{ assumption }}\n  rewrite [e]; unfold [dec_{name}_def]; simp [{tn}_{f}_def]\nqed\n\n",
                        off("a", j)
                    );
                    j += 1;
                }
                Part::Data(u) => j += words(u)?.len(),
                Part::Seq => {}
            }
        }
    }
    Ok(out)
}

pub fn theory() -> Res<String> {
    let mut out = String::new();
    for n in types() {
        out += &one(&n)?;
        out += &writes(&n)?;
    }
    Ok(out)
}

enum Spot {
    Num(Option<i128>),
    Enum(String),
}

fn spots(name: &str, at: usize, path: &[String], out: &mut Vec<(Vec<String>, usize, Spot)>) -> Res<()> {
    let t = ty(name)?;
    if t.variants.is_some() {
        out.push((path.to_vec(), at, Spot::Enum(name.to_string())));
        return Ok(());
    }
    let mut j = at;
    for (f, p) in &t.fields {
        let mut here = path.to_vec();
        here.push(f.clone());
        match p {
            Part::Num(l) => {
                out.push((here, j, Spot::Num(*l)));
                j += 1;
            }
            Part::Data(u) => {
                spots(u, j, &here, out)?;
                j += words(u)?.len();
            }
            Part::Seq => {}
        }
    }
    Ok(())
}

fn field_type(name: &str, f: &str) -> Res<String> {
    match ty(name)?.fields.into_iter().find(|g| g.0 == f) {
        Some((_, Part::Data(u))) => Ok(u),
        _ => Err(format!("no field {f} of {name} holds a type")),
    }
}

fn getter(name: &str, path: &[String], x: &str) -> Res<String> {
    match path.split_first() {
        None => Ok(x.to_string()),
        Some((f, [])) => Ok(format!("(spec_{name}_{f} {x})")),
        Some((f, rest)) => getter(&field_type(name, f)?, rest, &format!("(spec_{name}_{f} {x})")),
    }
}

fn setter(name: &str, path: &[String], x: &str, v: &str) -> Res<String> {
    match path.split_first() {
        None => Ok(v.to_string()),
        Some((f, [])) => Ok(format!("(spec_{name}_put_{f} {x} {v})")),
        Some((f, rest)) => Ok(format!("(spec_{name}_put_{f} {x} {})", setter(&field_type(name, f)?, rest, &format!("(spec_{name}_{f} {x})"), v)?)),
    }
}

fn reached(name: &str, out: &mut Vec<String>) -> Res<()> {
    if out.iter().any(|n| n == name) {
        return Ok(());
    }
    out.push(name.to_string());
    let t = ty(name)?;
    for (_, p) in &t.fields {
        if let Part::Data(u) = p {
            reached(u, out)?;
        }
    }
    for (_, ps) in t.variants.iter().flatten() {
        for p in ps {
            if let Part::Data(u) = p {
                reached(u, out)?;
            }
        }
    }
    Ok(())
}

fn dees(name: &str) -> Res<(String, String)> {
    let d = names(seqs(name)?.len(), "d");
    Ok((d.iter().map(|x| format!(" {x}")).collect(), binders(&d, "seq")))
}

fn written(name: &str, stores: &[(usize, String)], value: &str, binds: &[(String, String)], label: &str) -> Res<String> {
    let k = words(name)?.len();
    let (ds, ld) = dees(name)?;
    let mut layers: Vec<String> = vec!["h".to_string()];
    for (sj, v) in stores {
        let below = layers.last().cloned().unwrap_or_default();
        layers.push(format!("(store 8 {below} {} {v})", off("a", *sj)));
    }
    let mem = layers.last().cloned().unwrap_or_default();
    let loads: Vec<String> = (0..k).map(|j| format!("(load 8 h {})", off("a", j))).collect::<Vec<_>>();
    let loads: Vec<String> = loads.into_iter().chain(ds.split_whitespace().map(|x| x.to_string())).collect();
    let mut types = vec![];
    reached(name, &mut types)?;
    let defs: Vec<String> = types.iter().map(|t| format!("dec_{t}_def")).collect();
    let mut accs: Vec<String> = vec![];
    for t in &types {
        let tt = ty(t)?;
        if tt.variants.is_none() {
            for (f, _) in &tt.fields {
                accs.push(format!("spec_{t}_{f}_def"));
                accs.push(format!("spec_{t}_put_{f}_def"));
            }
        }
    }
    let mut haves = String::new();
    for j in 0..k {
        let at = off("a", j);
        let mut steps = vec![];
        let mut value = format!("load 8 h {at}");
        let mut hit = false;
        for i in (0..stores.len()).rev() {
            let (sj, v) = &stores[i];
            if *sj == j {
                steps.push("apply storeq_hit; { assumption | { unfold [WORD_def]; arith } }".to_string());
                value = v.clone();
                hit = true;
                break;
            }
            steps.push(format!("have s{i} \"load 8 {} {at} = load 8 {} {at}\" {{ apply storeq_away; arith }}; rewrite [s{i}]", layers[i + 1], layers[i]));
        }
        let _ = hit;
        haves += &format!("  have l{j} \"load 8 {mem} {at} = {value}\" {{ {} }}\n", steps.join("; "));
    }
    let ls: Vec<String> = (0..k).map(|j| format!("l{j}")).collect();
    let bound: String = binds.iter().map(|(x, _)| format!(" ({x}:num)")).collect();
    let pre: String = binds.iter().map(|(x, l)| format!(" /\\ {x} < {l}")).collect();
    let tn = format!("spec_{name}");
    let inst: String = binds.iter().map(|(x, _)| format!(" \"{x}\"")).collect();
    let dsq: String = ds.split_whitespace().map(|x| format!(" \"{x}\"")).collect();
    let mut out = format!(
        "theorem at_{name}_{label}: !a{ld} (x:{tn}) (h:num -> num){bound}. at_{name} a{ds} x h{pre} ==> at_{name} a{ds} {value} {mem}\nproof\n  intro\n  have t \"at_{name} a{ds} x h\" {{ assumption }}\n  unfold_at t [at_{name}_def, fit_{name}_def]\n  have e \"x = dec_{name} {}\" {{ assumption }}\n{haves}  unfold [at_{name}_def, fit_{name}_def]; rewrite [{}, e]\n  repeat {{ unfold [{}] }}\n  {{ {{ simp [{}]; conjs >> {{ assumption | arith | {{ unfold [WORD_def]; arith }} }} }} | {{ simp [{}] }} }}\nqed\n\n",
        loads.join(" "),
        ls.join(", "),
        defs.join(", "),
        accs.join(", "),
        accs.join(", ")
    );
    out += &format!(
        "theorem rep_{name}_{label}: !U V a n{ld} (x:{tn}) B D E h{bound}. onlyin B /\\ star (rep_{name} U V a n{ds} x) B D E h{pre} ==>\n  star (rep_{name} U V a n{ds} {value}) B D E {mem}\nproof\n  intro\n  apply frame_mem \"rep_{name} U V a n{ds} x\" \"rep_{name} U V a n{ds} {value}\" \"B\" \"D\" \"E\" \"h\" \"{mem}\"\n  {{ assumption }} {{ assumption }}\n  {{ intro1; intro1; take \"m\"; unfold_at m [rep_{name}_def, rep_{name}_ok_def]; unfold [rep_{name}_def, rep_{name}_ok_def]; conjs >> {{ assumption | {{ apply at_{name}_{label} \"a\"{dsq} \"x\" \"h\"{inst} >> assumption }} }} }}\n  {{ intro1; intro1; intro1; take \"m\"; take \"np\"\n    unfold_at m [rep_{name}_def, rep_{name}_ok_def]\n    have d \"D1 = rng a (8 * n)\" {{ assumption }}\n    unfold_at np [d, rng_at]\n    cases \"p < a\" {{ {} }} {{ cases \"p < a + 8 * n\" {{ have both \"a <= p /\\ p < a + 8 * n\" {{ split >> arith }}; absurd }} {{ {} }} }} }}\nqed\n\n",
        outside(&layers, stores, true),
        outside(&layers, stores, false)
    );
    Ok(out)
}

fn outside(layers: &[String], stores: &[(usize, String)], low: bool) -> String {
    let side = match low {
        true => "left; arith",
        false => "right; arith",
    };
    let steps: Vec<String> = (0..stores.len())
        .rev()
        .map(|i| format!("have s{i} \"{} p = {} p\" {{ apply store_outside; {side} }}; rewrite [s{i}]", layers[i + 1], layers[i]))
        .collect();
    steps.join("; ")
}

fn writes(name: &str) -> Res<String> {
    let t = ty(name)?;
    let (ds, _) = dees(name)?;
    let mut out = String::new();
    if t.variants.is_none() {
        let xs = names(t.fields.len(), "x");
        let tn = format!("spec_{name}");
        for (i, (f, _)) in t.fields.iter().enumerate() {
            let mut ys = xs.clone();
            ys[i] = "v".to_string();
            out += &format!("primrec {tn}_put_{f}: !{} v. {tn}_put_{f} ({tn}_mk {}) v = {tn}_mk {};\n\n", xs.join(" "), xs.join(" "), ys.join(" "));
        }
        for (f, _) in &t.fields {
            for (g, _) in &t.fields {
                let rhs = match f == g {
                    true => "v".to_string(),
                    false => format!("{tn}_{g} x"),
                };
                out += &format!("theorem {tn}_{g}_put_{f} [simp]: !x v. {tn}_{g} ({tn}_put_{f} x v) = {rhs}\nproof apply {tn}_induct; intro; simp [{tn}_put_{f}_def, {tn}_{g}_def] qed\n\n");
            }
        }
    }
    let mut list = vec![];
    spots(name, 0, &[], &mut list)?;
    let k = words(name)?.len();
    let lim = |l: &Option<i128>| l.map(|l| l.to_string()).unwrap_or("WORD".to_string());
    for (path, j, spot) in &list {
        let label = path.join("_");
        match spot {
            Spot::Num(l) => {
                let x = "x";
                let newx = setter(name, path, x, "v")?;
                out += &written(name, &[(*j, "v".to_string())], &newx, &[("v".to_string(), lim(l))], &format!("set_{label}"))?;
                let got = getter(name, path, x)?;
                if path.len() > 1 {
                    let mut types = vec![];
                    reached(name, &mut types)?;
                    let defs: Vec<String> = types.iter().map(|t| format!("dec_{t}_def")).collect();
                    let accs: Vec<String> = types
                        .iter()
                        .filter_map(|t| ty(t).ok().filter(|tt| tt.variants.is_none()).map(|tt| tt.fields.iter().map(|(f, _)| format!("spec_{t}_{f}_def")).collect::<Vec<_>>()))
                        .flatten()
                        .collect();
                    let loads: Vec<String> = (0..k).map(|i| format!("(load 8 h {})", off("a", i))).chain(ds.split_whitespace().map(|x| x.to_string())).collect();
                    out += &format!(
                        "theorem rep_{name}_get_{label}: !U V a n{ds} x B D E h. star (rep_{name} U V a n{ds} x) B D E h ==> load 8 h {} = {got}\nproof\n  intro; unfold_at h1 [star_def, rep_{name}_def, rep_{name}_ok_def, at_{name}_def]\n  have e \"x = dec_{name} {}\" {{ assumption }}\n  rewrite [e]; repeat {{ unfold [{}] }}; simp [{}]\nqed\n\n",
                        off("a", *j),
                        loads.join(" "),
                        defs.join(", "),
                        accs.join(", ")
                    );
                }
            }
            Spot::Enum(e) => {
                let te = ty(e)?;
                let Some(vs) = te.variants.clone() else { continue };
                let slots = words(e)?;
                let offs: Vec<usize> = {
                    let mut at = 1;
                    te.fields
                        .iter()
                        .map(|(_, p)| {
                            let o = at;
                            at += match p {
                                Part::Num(_) => 1,
                                Part::Data(u) => words(u).map(|w| w.len()).unwrap_or(0),
                                Part::Seq => 0,
                            };
                            o
                        })
                        .collect()
                };
                for (vi, (v, ps)) in vs.iter().enumerate() {
                    if ps.iter().any(|p| !matches!(p, Part::Num(_))) {
                        continue;
                    }
                    let ys: Vec<String> = (0..ps.len()).map(|i| format!("y{i}")).collect();
                    let mut stores = vec![(*j, vi.to_string())];
                    let mut binds = vec![];
                    for (i, p) in ps.iter().enumerate() {
                        stores.push((j + offs[te.maps[vi][i]], ys[i].clone()));
                        let l = match p {
                            Part::Num(l) => lim(l),
                            _ => "WORD".to_string(),
                        };
                        binds.push((ys[i].clone(), l));
                    }
                    let _ = &slots;
                    let made = cons(e, v, &ys);
                    let newx = setter(name, path, "x", &made)?;
                    let label = match label.is_empty() {
                        true => format!("put_{v}"),
                        false => format!("put_{label}_{v}"),
                    };
                    out += &written(name, &stores, &newx, &binds, &label)?;
                }
            }
        }
    }
    out += &format!(
        "theorem rep_{name}_at: !U V a n{ds} x B D E h. star (rep_{name} U V a n{ds} x) B D E h ==> at_{name} a{ds} x h\nproof intro; unfold_at h1 [star_def, rep_{name}_def, rep_{name}_ok_def]; assumption qed\n\n"
    );
    out += &format!(
        "theorem rep_{name}_holds_at: !U V a n{ds} x h. holds (rep_{name} U V a n{ds} x) h ==> at_{name} a{ds} x h\nproof intro; unfold_at h1 [holds_def, rep_{name}_def, rep_{name}_ok_def]; assumption qed\n\n"
    );
    out += &format!(
        "theorem rep_{name}_ro_at: !U a n{ds} x B D E h. star (rep_{name}_ro U a n{ds} x) B D E h ==> at_{name} a{ds} x h\nproof intro; unfold_at h1 [star_def, rep_{name}_ro_def, rep_{name}_rok_def]; assumption qed\n\n"
    );
    Ok(out)
}

enum P {
    Num(String, usize),
    Slice(String, usize, bool, bool),
    Val(String, String, Vec<usize>, Vec<(String, usize, bool)>),
    Ref(String, String, usize, bool),
    Res(String, String, usize),
    Pack(String, String, Vec<String>),
}

fn pack_terms(v: &str, bits: &[(u32, u32)]) -> Vec<String> {
    bits.iter()
        .enumerate()
        .map(|(j, (o, b))| {
            let last = j + 1 == bits.len();
            let mut e = v.to_string();
            if *o > 0 {
                e = format!("(DIV {e} {})", 1u128 << o);
            }
            if !last {
                e = format!("(MOD {e} {})", 1u128 << b);
            }
            e
        })
        .collect()
}

fn place(g: &crate::lower::Signature, x: &str) -> Res<(usize, bool, bool)> {
    match g.before.get(x) {
        Some(Place::Slice(n, _)) => Ok((*n, false, g.wide.contains(n))),
        Some(Place::Unique(n, _)) => Ok((*n, true, g.wide.contains(n))),
        Some(Place::Param(n)) => Ok((*n, false, false)),
        _ => Err(format!("no place for {x}")),
    }
}

pub(crate) fn walk(e: &Expr, see: &mut dyn FnMut(&Expr) -> bool) -> bool {
    if !see(e) {
        return false;
    }
    let mut ok = true;
    let mut go = |x: &Expr| ok &= walk(x, see);
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Var(_) | ExprKind::Old(_) => {}
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => go(a),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) | ExprKind::Part(_, a, b, _) => {
            go(a);
            go(b);
        }
        ExprKind::Call(_, args) | ExprKind::Make(_, _, args) => args.iter().for_each(go),
        ExprKind::If(c, a, b) => {
            go(c);
            go(a);
            go(b);
        }
        ExprKind::Match(a, arms) => {
            go(a);
            arms.iter().for_each(|(_, b)| go(b));
        }
        ExprKind::Quant(_, _, lo, hi, b) => {
            go(lo);
            go(hi);
            go(b);
        }
    }
    ok
}

fn owner(variant: &str) -> Option<String> {
    ENUMS.with(|e| e.borrow().iter().find(|d| d.variants.iter().any(|v| v.0 == variant)).map(|d| d.name.clone()))
}

fn rewrite(e: &Expr, olds: &[String]) -> Expr {
    crate::lower::rebuild(e, &|x| match &x.kind {
        ExprKind::Old(p) if olds.iter().any(|b| p == b || p.starts_with(&format!("{b}."))) => Some(Expr { line: x.line, kind: ExprKind::Var(format!("old#{p}")) }),
        ExprKind::Match(s, arms) if arms.iter().any(|a| a.0.of.is_empty()) => {
            let list = arms
                .iter()
                .map(|(p, b)| {
                    let of = if p.of.is_empty() { owner(&p.variant).unwrap_or_default() } else { p.of.clone() };
                    (Pattern { of, variant: p.variant.clone(), binds: p.binds.clone() }, rewrite(b, olds))
                })
                .collect();
            Some(Expr { line: x.line, kind: ExprKind::Match(Box::new(rewrite(s, olds)), list) })
        }
        _ => None,
    })
}

fn truths(base: &str, name: &str, out: &mut Vec<String>) {
    let fields = STRUCTS.with(|s| s.borrow().iter().find(|d| d.0 == name).map(|d| d.1.clone())).unwrap_or_default();
    for (f, t) in fields {
        match &t {
            Type::Name(n, _) if n == "bool" => out.push(format!("{base}.{f}")),
            Type::Name(n, _) if is_type(n) => truths(&format!("{base}.{f}"), n, out),
            _ => {}
        }
    }
}

fn truth(e: &Expr, bools: &[String]) -> Expr {
    crate::lower::rebuild(e, &|x| match &x.kind {
        ExprKind::Var(v) | ExprKind::Old(v) if bools.iter().any(|b| b == v || format!("old#{b}") == *v) => {
            Some(Expr { line: x.line, kind: ExprKind::Bin("!=", Box::new(x.clone()), Box::new(Expr { line: x.line, kind: ExprKind::Num(0) })) })
        }
        _ => None,
    })
}

pub(crate) fn fields(b: &str, t: &str) -> Vec<(String, String)> {
    let t = t.strip_prefix("spec_").unwrap_or(t);
    let mut list = vec![];
    match ty(t) {
        Ok(_) if paths(b, &format!("v_{b}"), t, &mut list).is_ok() => list.into_iter().filter(|(k, _)| k != b).collect(),
        _ => vec![],
    }
}

fn paths(base: &str, text: &str, name: &str, out: &mut Vec<(String, String)>) -> Res<()> {
    out.push((base.to_string(), text.to_string()));
    let t = ty(name)?;
    if t.variants.is_some() {
        return Ok(());
    }
    for (f, p) in &t.fields {
        let inner = format!("(spec_{name}_{f} {text})");
        match p {
            Part::Data(u) => paths(&format!("{base}.{f}"), &inner, u, out)?,
            _ => out.push((format!("{base}.{f}"), inner)),
        }
    }
    Ok(())
}

fn leaves_of(v: &str, t: &str, out: &mut Vec<String>) -> Option<()> {
    let tt = ty(t).ok()?;
    if tt.variants.is_some() {
        return None;
    }
    for (f, p) in &tt.fields {
        match p {
            Part::Num(_) => out.push(format!("{v}.{f}")),
            Part::Data(u) => leaves_of(&format!("{v}.{f}"), u, out)?,
            Part::Seq => return None,
        }
    }
    Some(())
}

fn type_at(v: &str, env: &HashMap<String, String>) -> Option<String> {
    let mut parts = v.split('.');
    let mut cur = env.get(parts.next()?)?.clone();
    for f in parts {
        let tt = ty(&cur).ok()?;
        match tt.fields.iter().find(|(g, _)| g == f) {
            Some((_, Part::Data(u))) => cur = u.clone(),
            _ => return None,
        }
    }
    Some(cur)
}

fn expand(e: &Expr, env: &HashMap<String, String>) -> Expr {
    crate::lower::rebuild(e, &|x| match &x.kind {
        ExprKind::Call(g, args) => {
            let mut list = vec![];
            for a in args {
                let a = expand(a, env);
                let (v, old) = match &a.kind {
                    ExprKind::Var(v) => (v.clone(), false),
                    ExprKind::Old(v) => (v.clone(), true),
                    _ => {
                        list.push(a);
                        continue;
                    }
                };
                let mut ls = vec![];
                match type_at(&v, env).and_then(|t| leaves_of(&v, &t, &mut ls)) {
                    Some(()) => list.extend(ls.into_iter().map(|l| Expr { line: a.line, kind: if old { ExprKind::Old(l) } else { ExprKind::Var(l) } })),
                    None => list.push(a),
                }
            }
            Some(Expr { line: x.line, kind: ExprKind::Call(g.clone(), list) })
        }
        ExprKind::Match(s, arms) => {
            let st = match &s.kind {
                ExprKind::Var(v) | ExprKind::Old(v) => type_at(v, env),
                _ => None,
            };
            let list = arms
                .iter()
                .map(|(p, b)| {
                    let mut inner = env.clone();
                    if let Some(tt) = st.as_ref().and_then(|t| ty(t).ok()) {
                        if let Some(vs) = &tt.variants {
                            if let Some((_, parts)) = vs.iter().find(|(n, _)| *n == p.variant) {
                                for (bnd, part) in p.binds.iter().zip(parts) {
                                    match part {
                                        Part::Data(u) => inner.insert(bnd.clone(), u.clone()),
                                        _ => inner.remove(bnd),
                                    };
                                }
                            }
                        }
                    }
                    (p.clone(), expand(b, &inner))
                })
                .collect();
            Some(Expr { line: x.line, kind: ExprKind::Match(Box::new(expand(s, env)), list) })
        }
        _ => None,
    })
}

fn plain(e: &Expr, structs: &[String]) -> bool {
    walk(e, &mut |x| match &x.kind {
        ExprKind::Make(..) => false,
        ExprKind::Call(_, args) => !args.iter().any(|a| matches!(&a.kind, ExprKind::Var(v) | ExprKind::Old(v) if structs.iter().any(|s| v == s || v.starts_with(&format!("{s}."))) && !is_leaf(v, structs))),
        ExprKind::Bin(op, a, b) if *op == "==" || *op == "!=" => {
            let whole = |y: &Expr| matches!(&y.kind, ExprKind::Var(v) | ExprKind::Old(v) if structs.iter().any(|s| v == s || v.starts_with(&format!("{s}."))) && !is_leaf(v, structs));
            whole(a) == whole(b)
        }
        _ => true,
    })
}

thread_local! {
    static LEAVES: RefCell<Vec<String>> = const { RefCell::new(vec![]) };
}

fn is_leaf(v: &str, _structs: &[String]) -> bool {
    LEAVES.with(|l| l.borrow().iter().any(|x| x == v))
}

pub fn face(name: &str, flat: &FnDef) -> Res<Option<String>> {
    let Some(raw) = RAW.with(|r| r.borrow().get(name).cloned()) else { return Ok(None) };
    if raw.reads.is_some() || raw.conv.is_some() {
        return Ok(None);
    }
    let named = |t: &Type| match t {
        Type::Name(n, _) if is_type(n) => Some(n.clone()),
        Type::Slice(_, n, _) if n.starts_with('&') && is_type(&n[1..]) => Some(n[1..].to_string()),
        Type::Slice(_, n, _) if n.starts_with('[') => Some(n.clone()),
        _ => None,
    };
    let result = raw.result.as_ref().and_then(|(x, t)| named(t).map(|n| (x.clone(), n)));
    if !raw.params.iter().any(|p| named(&p.1).is_some()) && result.is_none() {
        return Ok(None);
    }
    let g = signature(flat)?;
    let mut ps: Vec<P> = vec![];
    let mut structs: Vec<String> = vec![];
    let mut leafs: Vec<String> = vec![];
    for (x, t) in &raw.params {
        match (t, named(t)) {
            (Type::Name(n, _), Some(_)) => {
                if words(n).is_err() || seqs(n).is_err() {
                    return Ok(None);
                }
                let (ws, ss) = leaves(x, n)?;
                let mut regs = vec![];
                for w in &ws {
                    regs.push(place(&g, w)?.0);
                }
                let mut sl = vec![];
                for s in &ss {
                    let (n, _, wide) = place(&g, s)?;
                    sl.push((s.clone(), n, wide));
                }
                structs.push(x.clone());
                paths(x, &format!("v_{x}"), n, &mut vec![])?;
                let hidden: Vec<P> = sl.iter().map(|(s, r, w)| P::Slice(s.clone(), *r, false, *w)).collect();
                ps.push(P::Val(x.clone(), n.clone(), regs, sl));
                ps.extend(hidden);
            }
            (Type::Slice(unique, _, _), Some(inner)) => {
                if inner.starts_with('[') || words(&inner).is_err() || seqs(&inner).is_err() {
                    return Ok(None);
                }
                let (n, _, _) = place(&g, x)?;
                structs.push(x.clone());
                ps.push(P::Ref(x.clone(), inner.clone(), n, *unique));
                for f in seqs(&inner)? {
                    let (r, mu, wide) = place(&g, &format!("{x}_{f}"))?;
                    if mu {
                        return Ok(None);
                    }
                    ps.push(P::Slice(format!("{x}_{f}"), r, false, wide));
                }
            }
            (Type::Slice(unique, e, _), None) if e == "u8" || e == "u64" => {
                let (n, _, wide) = place(&g, x)?;
                ps.push(P::Slice(x.clone(), n, *unique, wide));
            }
            (Type::Name(n, _), None) if small(n).is_some() => {
                let (r, _, _) = place(&g, x)?;
                ps.push(P::Num(x.clone(), r));
            }
            _ => return Ok(None),
        }
    }
    let mut kept_pk = vec![];
    if let Some((x, n)) = &result {
        if words(n).is_err() || seqs(n).map(|s| !s.is_empty()).unwrap_or(true) {
            return Ok(None);
        }
        if let Some(bits) = packed(n) {
            let terms = pack_terms(&format!("v_{x}"), &bits);
            for (t, l) in terms.iter().zip(words(n)?) {
                if let Some(l) = l.filter(|l| l & (l - 1) != 0) {
                    kept_pk.push(format!("({t} < {l})"));
                }
            }
            structs.push(x.clone());
            ps.push(P::Pack(x.clone(), n.clone(), terms));
        } else {
            let (r, _, _) = place(&g, x)?;
            structs.push(x.clone());
            ps.push(P::Res(x.clone(), n.clone(), r));
        }
    }
    for p in &ps {
        if let P::Val(x, n, ..) | P::Ref(x, n, ..) | P::Res(x, n, _) | P::Pack(x, n, _) = p {
            let mut list = vec![];
            paths(x, "", n, &mut list)?;
            leafs.extend(list.into_iter().filter(|(b, _)| *b != *x).map(|(b, _)| b));
        }
    }
    let muts = ps.iter().filter(|p| matches!(p, P::Slice(_, _, true, _) | P::Ref(_, _, _, true) | P::Res(..))).count();
    if muts > 1 {
        return Ok(None);
    }
    for p in &ps {
        if let P::Val(_, n, ..) | P::Ref(_, n, ..) | P::Res(_, n, _) = p {
            let mut list = vec![];
            paths("x", "", n, &mut list)?;
            let _ = list;
        }
    }
    LEAVES.with(|l| *l.borrow_mut() = leafs.iter().filter(|p| {
        let base = p.split('.').next().unwrap_or("");
        let _ = base;
        true
    }).cloned().collect());
    let leaf_ok = |v: &str| -> bool {
        let mut parts = v.split('.');
        let base = parts.next().unwrap_or("");
        let Some(t) = ps.iter().find_map(|p| match p {
            P::Val(x, n, ..) | P::Ref(x, n, ..) | P::Res(x, n, _) | P::Pack(x, n, _) if x == base => Some(n.clone()),
            _ => None,
        }) else {
            return true;
        };
        let mut cur = t;
        for f in parts {
            let Ok(tt) = ty(&cur) else { return false };
            match tt.fields.iter().find(|(g, _)| g == f) {
                Some((_, Part::Data(u))) => cur = u.clone(),
                Some(_) => return true,
                None => return false,
            }
        }
        false
    };
    LEAVES.with(|l| *l.borrow_mut() = leafs.iter().filter(|p| leaf_ok(p)).cloned().collect());
    let env: HashMap<String, String> = ps.iter().filter_map(|p| match p {
        P::Val(x, n, ..) | P::Ref(x, n, ..) | P::Res(x, n, _) | P::Pack(x, n, _) => Some((x.clone(), n.clone())),
        _ => None,
    }).collect();
    let mut raw = raw;
    raw.requires = raw.requires.iter().map(|e| expand(e, &env)).collect();
    raw.ensures = raw.ensures.iter().map(|e| expand(e, &env)).collect();
    if !raw.requires.iter().chain(&raw.ensures).all(|e| plain(e, &structs)) {
        return Ok(None);
    }
    let olds: Vec<String> = ps.iter().filter_map(|p| if let P::Ref(x, _, _, true) = p { Some(x.clone()) } else { None }).collect();
    let mut stripped = raw.clone();
    stripped.params.retain(|(_, t)| named(t).is_none());
    stripped.result = None;
    let gs = signature(&stripped)?;
    let mut before: Scope = gs.before.clone();
    let mut after: Scope = gs.after.clone();
    let fres = flat.result.as_ref().map(|r| r.0.clone()).unwrap_or_default();
    if result.is_none() {
        if let Some((x, _)) = &raw.result {
            after.insert(x.clone(), Place::Logic);
        }
    }
    for p in &ps {
        match p {
            P::Val(x, n, ..) | P::Ref(x, n, _, false) => {
                let mut list = vec![];
                paths(x, &format!("v_{x}"), n, &mut list)?;
                for (k, v) in list {
                    before.insert(k.clone(), Place::Value(v.clone()));
                    after.insert(k, Place::Value(v));
                }
            }
            P::Ref(x, n, _, true) => {
                let mut list = vec![];
                paths(x, &format!("v_{x}"), n, &mut list)?;
                for (k, v) in &list {
                    before.insert(k.clone(), Place::Value(v.clone()));
                    after.insert(format!("old#{k}"), Place::Value(v.clone()));
                }
                let mut list = vec![];
                paths(x, &format!("w_{x}"), n, &mut list)?;
                for (k, v) in list {
                    after.insert(k, Place::Value(v));
                }
            }
            P::Res(x, n, _) => {
                let mut list = vec![];
                paths(x, &format!("w_{x}"), n, &mut list)?;
                for (k, v) in list {
                    after.insert(k, Place::Value(v));
                }
            }
            P::Pack(x, n, terms) => {
                let mut list = vec![];
                paths(x, &format!("(dec_{n} {})", terms.join(" ")), n, &mut list)?;
                for (k, v) in list {
                    after.insert(k, Place::Value(v));
                }
            }
            _ => {}
        }
    }
    let mut defs = vec![];
    for t in types() {
        defs.push(typedef(&t)?);
    }
    let saved: Vec<Option<TypeDef>> = defs.iter().map(|d| crate::spectype::find(&d.name)).collect();
    for d in &defs {
        crate::spectype::declare(d);
    }
    let mut bools = vec![];
    for p in &ps {
        if let P::Val(x, n, ..) | P::Ref(x, n, ..) | P::Res(x, n, _) | P::Pack(x, n, _) = p {
            truths(x, n, &mut bools);
        }
    }
    let printed = (|| -> Res<(String, String)> {
        let rq: Res<Vec<String>> = raw.requires.iter().map(|e| spec(&truth(&rewrite(e, &olds), &bools), &before, false)).collect();
        let en: Res<Vec<String>> = raw.ensures.iter().map(|e| spec(&truth(&rewrite(e, &olds), &bools), &after, false)).collect();
        Ok((crate::lower::join(&rq?, "/\\", "T"), crate::lower::join(&en?, "/\\", "T")))
    })();
    for (d, s) in defs.iter().zip(saved) {
        match s {
            Some(old) => crate::spectype::declare(&old),
            None => crate::spectype::forget(&d.name),
        }
    }
    let Ok((requires, mut ensures)) = printed else { return Ok(None) };
    if !kept_pk.is_empty() {
        let mut all = vec![ensures];
        all.extend(kept_pk);
        ensures = all.join(" /\\ ");
    }
    Ok(Some(build(name, flat, &g, &ps, &requires, &ensures, &fres)?))
}

fn ty_of(flat: &FnDef) -> String {
    match &flat.result {
        Some((_, Type::Name(t, _))) => t.clone(),
        _ => "usize".into(),
    }
}

fn vpost(f: &str, args: &str, value: &str, t: &str) -> String {
    let name = format!("{f} {args}");
    match t {
        "bool" => format!("{name} ({value} = 1) /\\ ({value} = 0 \\/ {value} = 1)"),
        "usize" => format!("{name} {value}"),
        t => format!("{name} {value} /\\ {value} < {}", crate::lower::limit(t).unwrap_or("0")),
    }
}

fn q(s: &str) -> String {
    format!("\"{s}\"")
}

fn build(name: &str, flat: &FnDef, g: &crate::lower::Signature, ps: &[P], requires: &str, ensures: &str, fres: &str) -> Res<String> {
    let n = format!("pel_{name}");
    let rt = ty_of(flat);
    let rty = if rt == "bool" { "bool" } else { "num" };
    let resarg = if rt == "bool" { "(v = 1)" } else { "v" };
    let (fnames, ffacts, factual) = crate::modular::given(flat, g);
    let flist = &g.list;
    let fargs = g.args.join(" ");
    let mut vlist = String::new();
    let mut vargs = vec![];
    let mut vact = vec![];
    let mut vals_in = vec![];
    let mut vals_d1 = vec![];
    let mut vals_d2 = vec![];
    let mut binds = vec![];
    let mut pures = vec![];
    let mut reps = vec![];
    let mut pieces = vec![];
    let mut numfacts = vec![];
    let mut sizes = vec![];
    let mut sizes_d1 = vec![];
    let mut fits_in = vec![];
    let mut fits_in_d1 = vec![];
    let mut fits_out = vec![];
    let mut cases_in: Vec<(String, Vec<String>)> = vec![];
    let mut cases_out: Vec<(String, Vec<String>)> = vec![];
    let mut wit1 = vec![];
    let mut wit2 = vec![];
    let mut decs: Vec<String> = vec![];
    let mut accs: Vec<String> = vec![];
    let mut words_used: Vec<String> = vec![];
    let mut out_kind: Option<(String, Option<String>, usize, bool)> = None;
    let mut at_alts = vec![];
    let mut pure_haves = vec![];
    let mut ref_haves1 = vec![];
    let mut ref_haves2 = vec![];
    let mut e_names = vec![];
    let mut fits_pk: Vec<String> = vec![];
    fn note_types(t: &str, decs: &mut Vec<String>, accs: &mut Vec<String>) -> Res<()> {
        let tt = ty(t)?;
        if tt.variants.is_none() {
            let d = format!("dec_{t}_def");
            if !decs.contains(&d) {
                decs.push(d);
            }
            for (f, _) in &tt.fields {
                let a = format!("spec_{t}_{f}_def");
                if !accs.contains(&a) {
                    accs.push(a);
                }
            }
        }
        for (_, p) in &tt.fields {
            if let Part::Data(u) = p {
                note_types(u, decs, accs)?;
            }
        }
        if let Some(vs) = &tt.variants {
            for (_, ps) in vs {
                for p in ps {
                    if let Part::Data(u) = p {
                        note_types(u, decs, accs)?;
                    }
                }
            }
        }
        Ok(())
    }
    fn enum_sites(t: &str, a: &[String], out: &mut Vec<(String, Vec<String>)>) -> Res<()> {
        let tt = ty(t)?;
        let k = words(t)?.len();
        if tt.variants.is_some() {
            out.push((t.to_string(), a[..k].to_vec()));
        }
        let mut at = if tt.variants.is_some() { 1 } else { 0 };
        for (_, p) in &tt.fields {
            match p {
                Part::Num(_) => at += 1,
                Part::Data(u) => {
                    let ku = words(u)?.len();
                    enum_sites(u, &a[at..at + ku], out)?;
                    at += ku;
                }
                Part::Seq => {}
            }
        }
        Ok(())
    }
    for p in ps {
        match p {
            P::Num(x, r) => {
                vlist += &format!(" (v_{x}:num)");
                vargs.push(format!("v_{x}"));
                vact.push(format!("(r {r})"));
                vals_in.push(format!("v_{x}"));
                vals_d1.push(format!("(r {r})"));
                vals_d2.push(format!("(r {r})"));
                if let Some(t) = flat.params.iter().find(|p| p.0 == *x).and_then(|p| if let Type::Name(t, _) = &p.1 { Some(t.clone()) } else { None }) {
                    if let Some(b) = crate::lower::limit(&t).filter(|b| *b != "WORD") {
                        numfacts.push(format!("r {r} < {b}"));
                    }
                }
            }
            P::Slice(x, r, unique, wide) => {
                vlist += &format!(" (s_{x}:seq)");
                vargs.push(format!("s_{x}"));
                vact.push(format!("s_{x}"));
                vals_in.push(format!("s_{x}"));
                vals_d1.push(format!("s_{x}"));
                vals_d2.push(format!("s_{x}"));
                binds.push(format!("s_{x}"));
                wit1.push(format!("s_{x}"));
                let tag = match (unique, wide) {
                    (false, false) => "Ro",
                    (true, false) => "Mu",
                    (false, true) => "Wro",
                    (true, true) => "Wmu",
                };
                pieces.push(format!("{tag} (r {r}) (r {}) s_{x}", r + 1));
                numfacts.push(format!("r {} < {}", r + 1, crate::lower::fits(*wide)));
                if *unique {
                    out_kind = Some((x.clone(), None, *r, *wide));
                }
            }
            P::Val(x, t, regs, _) => {
                let tn = format!("spec_{t}");
                vlist += &format!(" (v_{x}:{tn})");
                vargs.push(format!("v_{x}"));
                vact.push(format!("v_{x}"));
                binds.push(format!("v_{x}"));
                let (ws, ss) = leaves(x, t)?;
                let sn: String = ss.iter().map(|s| format!(" s_{s}")).collect();
                let flat_names: Vec<String> = ws.iter().map(|w| format!("v_{w}")).collect();
                vals_in.push(format!("(dec_{t} {}{sn})", flat_names.join(" ")));
                let rs: Vec<String> = regs.iter().map(|r| format!("(r {r})")).collect();
                vals_d1.push(format!("(dec_{t} {}{sn})", rs.join(" ")));
                vals_d2.push(format!("(dec_{t} {}{sn})", rs.join(" ")));
                wit1.push(format!("dec_{t} {}{sn}", rs.join(" ")));
                pures.push(format!("rep_{t}_val {}{sn} v_{x}", rs.join(" ")));
                for (w, nm) in ws.iter().zip(&flat_names) {
                    if let Some(k) = crate::tags::limit(w.rsplit('_').next().unwrap_or("")) {
                        let _ = k;
                    }
                    if let Some(num) = w.rsplit_once("_pel__tag").and_then(|p| p.1.parse::<i128>().ok()) {
                        fits_in.push(format!("{nm} < {num}"));
                        let r = regs[ws.iter().position(|z| z == w).unwrap_or(0)];
                        fits_in_d1.push(format!("r {r} < {num}"));
                    }
                }
                enum_sites(t, &flat_names, &mut cases_in)?;
                note_types(t, &mut decs, &mut accs)?;
                let fit = words(t)?.iter().any(|l| l.is_some());
                if fit {
                    pure_haves.push(format!("have fv_{x} \"fit_{t} {}\" {{ assumption }}; unfold_at fv_{x} [fit_{t}_def]", rs.join(" ")));
                }
                pure_haves.push(format!("have ev_{x} \"v_{x} = dec_{t} {}{sn}\" {{ assumption }}", rs.join(" ")));
                e_names.push(format!("ev_{x}"));
            }
            P::Ref(x, t, r, unique) => {
                let tn = format!("spec_{t}");
                let ws = words(t)?;
                let k = ws.len();
                let sn: String = seqs(t)?.iter().map(|f| format!(" s_{x}_{f}")).collect();
                let snq: String = seqs(t)?.iter().map(|f| format!(" \"s_{x}_{f}\"")).collect();
                vlist += &format!(" (v_{x}:{tn})");
                vargs.push(format!("v_{x}"));
                vact.push(format!("v_{x}"));
                binds.push(format!("v_{x}"));
                let at: Vec<String> = (0..k).map(|j| format!("(sq_at s_{x} {j})")).collect();
                vals_in.push(format!("(dec_{t} {}{sn})", at.join(" ")));
                vals_d1.push(format!("(dec_{t} {}{sn})", at.join(" ")));
                let w2 = format!("(sq_of {k} (\\i. load 8 h (r {r} + 8 * i)))");
                let at2: Vec<String> = (0..k).map(|j| format!("(sq_at {w2} {j})")).collect();
                vals_d2.push(format!("(dec_{t} {}{sn})", at2.join(" ")));
                wit1.push(format!("dec_{t} {}{sn}", at.join(" ")));
                let m = r + 1;
                let rep = match unique {
                    true => format!("rep_{t} U V (r {r}) (r {m}){sn} v_{x}"),
                    false => format!("rep_{t}_ro U (r {r}) (r {m}){sn} v_{x}"),
                };
                let piece = match unique {
                    true => format!("Wmu (r {r}) (r {m}) SNil"),
                    false => format!("Wro (r {r}) (r {m}) SNil"),
                };
                let feet = match unique {
                    true => format!("rep_{t}_feet"),
                    false => format!("rep_{t}_ro_feet"),
                };
                reps.push((rep, piece, feet));
                sizes.push(format!("sq_len s_{x} = {k}"));
                sizes_d1.push(format!("sq_len s_{x} = {k}"));
                for (j, l) in ws.iter().enumerate() {
                    if let Some(l) = l {
                        fits_in.push(format!("sq_at s_{x} {j} < {l}"));
                        fits_in_d1.push(format!("sq_at s_{x} {j} < {l}"));
                    }
                }
                enum_sites(t, &at, &mut cases_in)?;
                note_types(t, &mut decs, &mut accs)?;
                words_used.extend((0..k).map(|j| format!("words_{t}_{j}")));
                if *unique {
                    let atw: Vec<String> = (0..k).map(|j| format!("(sq_at t_{x} {j})")).collect();
                    for (j, l) in ws.iter().enumerate() {
                        if let Some(l) = l {
                            fits_out.push(format!("sq_at t_{x} {j} < {l}"));
                        }
                    }
                    enum_sites(t, &atw, &mut cases_out)?;
                    out_kind = Some((x.clone(), Some(t.clone()), *r, true));
                }
                at_alts.push(format!("{{ apply at_{t}_of \"r {r}\" \"r {m}\" \"s_{x}\" \"h\"{snq} >> {{ assumption | arith | {{ unfold [fit_{t}_def]; conjs >> {{ assumption | simp }} }} }} }}"));
                ref_haves1.push(format!("have l_{x} \"r {m} = {k}\" {{ arith }}"));
                let loads: Vec<String> = (0..k).map(|j| format!("(load 8 h {})", off(&format!("r {r}"), j))).collect();
                ref_haves2.push(format!(
                    "have l_{x} \"r {m} = {k}\" {{ assumption }}\n    have a_{x} \"at_{t} (r {r}){sn} v_{x} h\" {{ assumption }}; unfold_at a_{x} [at_{t}_def, fit_{t}_def]\n    have e_{x} \"v_{x} = dec_{t} {}{sn}\" {{ assumption }}",
                    loads.join(" ")
                ));
                e_names.push(format!("e_{x}"));
                wit2.push((x.clone(), w2));
            }
            P::Pack(_, t, terms) => {
                note_types(t, &mut decs, &mut accs)?;
                let mut sites = vec![];
                enum_sites(t, terms, &mut sites)?;
                for (e, a) in &sites {
                    let n = ty(e)?.variants.map(|v| v.len()).unwrap_or(0);
                    fits_pk.push(format!("{} < {n}", a[0]));
                }
                cases_out.extend(sites);
            }
            P::Res(x, t, r) => {
                let ws = words(t)?;
                let k = ws.len();
                let m = r + 1;
                reps.push((format!("room_{t} U V (r {r}) (r {m})"), format!("Wmu (r {r}) (r {m}) SNil"), format!("room_{t}_feet")));
                sizes.push(format!("sq_len s_{x} = {k}"));
                sizes_d1.push(format!("sq_len s_{x} = {k}"));
                let atw: Vec<String> = (0..k).map(|j| format!("(sq_at t_{x} {j})")).collect();
                for (j, l) in ws.iter().enumerate() {
                    if let Some(l) = l {
                        fits_out.push(format!("sq_at t_{x} {j} < {l}"));
                    }
                }
                enum_sites(t, &atw, &mut cases_out)?;
                note_types(t, &mut decs, &mut accs)?;
                words_used.extend((0..k).map(|j| format!("words_{t}_{j}")));
                out_kind = Some((x.clone(), Some(t.clone()), *r, true));
                ref_haves1.push(format!("have l_{x} \"r {m} = {k}\" {{ arith }}"));
                ref_haves2.push(format!("have l_{x} \"r {m} = {k}\" {{ assumption }}"));
                wit2.push((x.clone(), format!("(sq_of {k} (\\i. load 8 h (r {r} + 8 * i)))")));
            }
        }
    }
    let _ = &mut vals_d2;
    let vargs_s = vargs.join(" ");
    let osn = match &out_kind {
        Some((x, Some(t), _, _)) => seqs(t)?.iter().map(|f| format!(" s_{x}_{f}")).collect::<String>(),
        _ => String::new(),
    };
    let osnq: String = osn.split_whitespace().map(|x| format!(" \"{x}\"")).collect();
    let (out_b, out_v, out_flat) = match &out_kind {
        None => (String::new(), String::new(), String::new()),
        Some((x, None, _, _)) => (format!(" (t_{x}:seq)"), format!(" t_{x}"), format!(" t_{x}")),
        Some((x, Some(t), _, _)) => {
            let k = words(t)?.len();
            let atw: Vec<String> = (0..k).map(|j| format!("(sq_at t_{x} {j})")).collect();
            (format!(" (w_{x}:spec_{t})"), format!(" (dec_{t} {}{osn})", atw.join(" ")), format!(" t_{x}"))
        }
    };
    let mut out = String::new();
    out += &format!("define {n}_vrequires{vlist} =\n  {requires};\n\n");
    out += &format!("define {n}_vensures{vlist}{out_b} (v_{fres}:{rty}) =\n  {ensures};\n\n");
    let (qty, body) = match &out_kind {
        None => ("num -> bool".to_string(), format!("(!v. {} ==> Q v)", vpost(&format!("{n}_vensures"), &vargs_s, "v", &rt))),
        Some((_, None, _, _)) => ("num -> seq -> bool".to_string(), format!("(!w v. {} ==> Q v w)", vpost(&format!("{n}_vensures"), &format!("{vargs_s} w"), "v", &rt))),
        Some((_, Some(t), _, _)) => (format!("num -> spec_{t} -> bool"), format!("(!w v. {} ==> Q v w)", vpost(&format!("{n}_vensures"), &format!("{vargs_s} w"), "v", &rt))),
    };
    out += &format!("define {n}_vcall{vlist} (Q:{qty}) =\n  {n}_vrequires {vargs_s} /\\ {body};\n\n");
    let mut rest = format!("stars {} U V", pieces.iter().rev().fold("Pend".to_string(), |p, s| format!("(Pcons ({s}) {p})")));
    for (rep, _, _) in reps.iter().rev() {
        rest = format!("star ({rep}) ({rest})");
    }
    let mut product = rest.clone();
    for pu in pures.iter().rev() {
        product = format!("star ({pu}) ({product})");
    }
    let outcond_v = match &out_kind {
        None => String::new(),
        Some((_, None, r, wide)) => match wide {
            true => format!("sq_len w = r {m} /\\ (!i. i < r {m} ==> load 8 h1 (r {r} + 8 * i) = sq_at w i)", m = r + 1),
            false => format!("sq_len w = r {m} /\\ (!i. i < r {m} ==> h1 (r {r} + i) = sq_at w i)", m = r + 1),
        },
        Some((_, Some(t), r, _)) => format!("at_{t} (r {r}){osn} w h1"),
    };
    let outcond_f = match &out_kind {
        None => String::new(),
        Some((_, _, r, wide)) => match wide {
            true => format!("sq_len w = r {m} /\\ (!i. i < r {m} ==> load 8 h1 (r {r} + 8 * i) = sq_at w i)", m = r + 1),
            false => format!("sq_len w = r {m} /\\ (!i. i < r {m} ==> h1 (r {r} + i) = sq_at w i)", m = r + 1),
        },
    };
    let qpost = match &out_kind {
        None => "(\\v. !h1. Q v h1)".to_string(),
        Some(_) => format!("(\\v w. !h1. {outcond_v} ==> Q v h1)"),
    };
    let head = match binds.is_empty() {
        true => String::new(),
        false => format!("?{}. ", binds.join(" ")),
    };
    let nf = match numfacts.is_empty() {
        true => String::new(),
        false => format!(" /\\ {}", numfacts.join(" /\\ ")),
    };
    out += &format!(
        "define {n}_vspec (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (Q:num -> (num -> num) -> bool) =\n  {head}holds ({product}) h{nf} /\\\n    {n}_vcall {} {qpost};\n\n",
        vact.join(" ")
    );
    let conj = |xs: &[String]| xs.join(" /\\ ");
    let fe = format!("{fargs}{out_flat} v_{fres}");
    let ve = format!("{}{out_v} v_{fres}", vals_in.join(" "));
    let ens_binders = format!("{flist}{} (v_{fres}:{rty})", match &out_kind {
        None => String::new(),
        Some((x, _, _, _)) => format!(" (t_{x}:seq)"),
    });
    let fall: String = g.args.iter().map(|a| format!(" {a}")).collect();
    let fall_e = format!("{fall}{} v_{fres}", match &out_kind {
        None => String::new(),
        Some((x, _, _, _)) => format!(" t_{x}"),
    });
    let _ = &ens_binders;
    let case_have = |sites: &[(String, Vec<String>)], tag: &str| -> Res<String> {
        let mut s = String::new();
        for (i, (t, a)) in sites.iter().enumerate() {
            let tt = ty(t)?;
            let vs = tt.variants.clone().unwrap_or_default();
            let mut hands = vec![];
            let mut sides = vec![];
            for (vi, _) in vs.iter().enumerate() {
                let (args, tys) = payload(&tt, vi, a)?;
                let arrow: String = tys.iter().map(|t| format!("{t} -> ")).collect();
                hands.push(format!("(b{vi}:{arrow}bool)"));
                let call = match args.is_empty() {
                    true => format!("b{vi}"),
                    false => format!("b{vi} {}", args.join(" ")),
                };
                sides.push(format!("({} = {vi} ==> {call})", a[0]));
            }
            let bs: Vec<String> = (0..vs.len()).map(|i| format!("b{i}")).collect();
            s += &format!(
                "  have {tag}{i} \"!{}. spec_{t}_case (dec_{t} {}) {} <=> {}\" {{ intro; apply dec_{t}_holds; assumption }}\n",
                hands.join(" "),
                a.join(" "),
                bs.join(" "),
                sides.join(" /\\ ")
            );
        }
        Ok(s)
    };
    let cnames = |sites: &[(String, Vec<String>)], tag: &str| -> Vec<String> { (0..sites.len()).map(|i| format!("{tag}{i}")).collect() };
    let unf_vals = {
        let mut list: Vec<String> = decs.clone();
        list.extend(accs.clone());
        match list.is_empty() {
            true => String::new(),
            false => format!("\n  repeat {{ {} }}", list.iter().map(|d| format!("unfold [{d}]")).collect::<Vec<_>>().join(" | ")),
        }
    };
    let rw = |names: &[String]| match names.is_empty() {
        true => String::new(),
        false => format!("\n  repeat {{ rewrite [{}] }}{unf_vals}", names.join(", ")),
    };
    let mut prem_in = fits_in.clone();
    let req_rhs = {
        let mut v = sizes.clone();
        v.push(format!("{n}_vrequires {}", vals_in.join(" ")));
        conj(&v)
    };
    let pre = |xs: &[String]| match xs.is_empty() {
        true => String::new(),
        false => format!("{} ==> ", conj(xs)),
    };
    out += &format!(
        "theorem {n}_vreq_eq: !{}. {}({n}_requires {fargs} <=> {req_rhs})\nproof\n  intro\n{}  unfold [{n}_requires_def, {n}_vrequires_def]{unf_vals}{}\n  {{ simp; split >> {{ intro; conjs >> {{ assumption | simp }} }} | split >> {{ intro; conjs >> {{ assumption | simp }} }} }}\nqed\n\n",
        g.args.join(" "),
        pre(&prem_in),
        case_have(&cases_in, "c")?,
        rw(&cnames(&cases_in, "c"))
    );
    let fit_haves = |fs: &[String], text: &str, def: &str| -> String {
        fs.iter()
            .enumerate()
            .map(|(i, b)| format!("  have f{i} \"{b}\" {{ have t \"{text}\" {{ assumption }}; unfold_at t [{def}]; assumption }}\n"))
            .collect()
    };
    out += &format!(
        "theorem {n}_vreq_to: !{}. {n}_requires {fargs} ==> {n}_vrequires {}\nproof\n  intro\n{}  have e \"{n}_requires {fargs} <=> {req_rhs}\" {{ apply {n}_vreq_eq >> assumption }}\n  have t \"{n}_requires {fargs}\" {{ assumption }}\n  unfold_at t [e]; assumption\nqed\n\n",
        g.args.join(" "),
        vals_in.join(" "),
        fit_haves(&fits_in, &format!("{n}_requires {fargs}"), &format!("{n}_requires_def"))
    );
    let mut from_prem = sizes.clone();
    from_prem.extend(fits_in.clone());
    from_prem.push(format!("{n}_vrequires {}", vals_in.join(" ")));
    out += &format!(
        "theorem {n}_vreq_from: !{}. {} ==> {n}_requires {fargs}\nproof\n  intro\n  have e \"{n}_requires {fargs} <=> {req_rhs}\" {{ apply {n}_vreq_eq >> assumption }}\n  rewrite [e]; conjs >> assumption\nqed\n\n",
        g.args.join(" "),
        conj(&from_prem)
    );
    prem_in.extend(fits_out.clone());
    prem_in.extend(fits_pk.clone());
    let mut all_cases = cases_in.clone();
    let shift: Vec<(String, Vec<String>)> = cases_out.clone();
    all_cases.extend(shift);
    let vars_e: Vec<String> = fall_e.split_whitespace().map(|s| s.to_string()).collect();
    out += &format!(
        "theorem {n}_vens_eq: !{}. {}({n}_ensures {fe} <=> {n}_vensures {ve})\nproof\n  intro\n{}  unfold [{n}_ensures_def, {n}_vensures_def]{unf_vals}{}\n  {{ simp; split >> {{ intro; conjs >> {{ assumption | simp }} }} | split >> {{ intro; conjs >> {{ assumption | simp }} }} }}\nqed\n\n",
        vars_e.join(" "),
        pre(&prem_in),
        case_have(&all_cases, "c")?,
        rw(&cnames(&all_cases, "c"))
    );
    let mut to_prem = fits_in.clone();
    to_prem.push(format!("{n}_ensures {fe}"));
    let pk_haves = |text: &str, def: &str| -> String {
        fits_pk
            .iter()
            .enumerate()
            .map(|(i, b)| format!("  have p{i} \"{b}\" {{ arith | {{ have t \"{text}\" {{ assumption }}; unfold_at t [{def}]; assumption }} }}\n"))
            .collect()
    };
    out += &format!(
        "theorem {n}_vens_to: !{}. {} ==> {n}_vensures {ve}\nproof\n  intro\n{}  have e \"{n}_ensures {fe} <=> {n}_vensures {ve}\" {{ apply {n}_vens_eq >> assumption }}\n  have t \"{n}_ensures {fe}\" {{ assumption }}\n  unfold_at t [e]; assumption\nqed\n\n",
        vars_e.join(" "),
        conj(&to_prem),
        fit_haves(&fits_out, &format!("{n}_ensures {fe}"), &format!("{n}_ensures_def")).replace("have f", "have g") + &pk_haves(&format!("{n}_ensures {fe}"), &format!("{n}_ensures_def"))
    );
    let mut from_e = fits_in.clone();
    from_e.extend(fits_out.clone());
    from_e.push(format!("{n}_vensures {ve}"));
    out += &format!(
        "theorem {n}_vens_from: !{}. {} ==> {n}_ensures {fe}\nproof\n  intro\n{}  have e \"{n}_ensures {fe} <=> {n}_vensures {ve}\" {{ apply {n}_vens_eq >> assumption }}\n  rewrite [e]; assumption\nqed\n\n",
        vars_e.join(" "),
        conj(&from_e),
        pk_haves(&format!("{n}_vensures {ve}"), &format!("{n}_vensures_def"))
    );
    let _ = (&fnames, &ffacts, &vals_d2, &sizes_d1, &fits_in_d1);
    let all_pieces = {
        let mut list: Vec<String> = reps.iter().map(|r| r.1.clone()).collect();
        list.extend(pieces.clone());
        list.iter().rev().fold("Pend".to_string(), |p, s| format!("(Pcons ({s}) {p})"))
    };
    let base = pieces.iter().rev().fold("Pend".to_string(), |p, s| format!("(Pcons ({s}) {p})"));
    let mut chain = "apply stars_feet".to_string();
    for (_, _, feet) in reps.iter().rev() {
        chain = format!("apply star_feet >> {{ {{ apply {feet} }} | {{ {chain} }} }}");
    }
    let _ = base;
    let lay_vars: Vec<String> = binds.clone();
    let lay = format!(
        "  have lay \"!{}. holds ({rest}) h <=> stars_okp {all_pieces} h\" {{ intro; apply holds_feet \"{all_pieces}\"; {chain} }}\n",
        if lay_vars.is_empty() { "x:num".to_string() } else { lay_vars.join(" ") }
    );
    let _ = lay;
    let mut ok_defs: Vec<String> = vec![];
    for p in ps {
        match p {
            P::Ref(_, t, _, true) => ok_defs.push(format!("rep_{t}_ok_def")),
            P::Ref(_, t, _, false) => ok_defs.push(format!("rep_{t}_rok_def")),
            P::Res(_, t, _) => ok_defs.push(format!("room_{t}_ok_def")),
            _ => {}
        }
    }
    ok_defs.dedup();
    let pure_defs: Vec<String> = {
        let mut v: Vec<String> = ps.iter().filter_map(|p| if let P::Val(_, t, ..) = p { Some(format!("rep_{t}_val_def")) } else { None }).collect();
        v.dedup();
        v
    };
    let lay_have = {
        let mut also = "stars_ok BASE U V".replace("BASE", &pieces.iter().rev().fold("Pend".to_string(), |p, s| format!("(Pcons ({s}) {p})")));
        let mut tail = pieces.iter().rev().fold("Pend".to_string(), |p, s| format!("(Pcons ({s}) {p})"));
        for (rep, piece, _) in reps.iter().rev() {
            let okp = rep_ok_of(rep);
            also = format!("also ({okp}) ({also}) ({piece}) {tail}");
            tail = format!("(Pcons ({piece}) {tail})");
        }
        let vars = match lay_vars.is_empty() {
            true => String::new(),
            false => format!("!{}. ", lay_vars.join(" ")),
        };
        format!("  have lay \"{vars}holds ({rest}) h <=> {also} h\" {{ {}apply holds_feet \"{all_pieces}\"; {chain} }}\n", if lay_vars.is_empty() { "" } else { "intro; " })
    };
    let call_defs = match &out_kind {
        None => "contract_def",
        Some(_) => "contract_sq_def",
    };
    let pure_rw = match pure_defs.is_empty() {
        true => String::new(),
        false => format!("\n  rewrite [{}]\n  rewrite [holds_pure]", pure_defs.join(", ")),
    };
    let unfold_all = format!(
        "unfold [{n}_spec_def, {n}_call_def, {call_defs}, {n}_vcall_def, also_def, stars_ok_def, all_ok_def, spread_def, sunders_def, sunder_def, pok_def, mutable_def, pbase_def, plen_def, afar_def{}, readq_def, reads_def]\n  repeat {{ rewrite [cond_true, cond_false] }}",
        ok_defs.iter().map(|d| format!(", {d}")).collect::<String>()
    );
    let fpost1 = |args: &str| vpost(&format!("{n}_ensures"), args, "v", &rt);
    let ktext = |args: &str| match &out_kind {
        None => format!("!v. {} ==> (!h1. Q v h1)", fpost1(args)),
        Some(_) => format!("!w v. {} ==> (!h1. {outcond_f} ==> Q v h1)", fpost1(&format!("{args} w"))),
    };
    let vktext = match &out_kind {
        None => format!("!v. {} ==> (!h1. Q v h1)", vpost(&format!("{n}_vensures"), &vact.join(" "), "v", &rt)),
        Some(_) => format!("!w v. {} ==> (!h1. {outcond_v} ==> Q v h1)", vpost(&format!("{n}_vensures"), &format!("{} w", vact.join(" ")), "v", &rt)),
    };
    let fa1 = factual.join(" ");
    let size_haves1: String = sizes_d1
        .iter()
        .chain(&fits_in_d1)
        .enumerate()
        .map(|(i, b)| format!("    have z{i} \"{b}\" {{ have t \"{n}_requires {fa1}\" {{ assumption }}; unfold_at t [{n}_requires_def]; assumption }}\n"))
        .collect();
    let insts1: String = factual.iter().map(|a| format!(" {}", q(a.trim_start_matches('(').trim_end_matches(')')))).collect();
    let words_rw = match words_used.is_empty() {
        true => String::new(),
        false => format!("rewrite [{}]; ", words_used.join(", ")),
    };
    let pure_alt = ps
        .iter()
        .filter_map(|p| if let P::Val(_, t, ..) = p { Some(format!("{{ unfold [fit_{t}_def]; conjs >> {{ assumption | simp }} }}")) } else { None })
        .collect::<Vec<_>>();
    let wf = match &out_kind {
        Some((_, Some(t), r, _)) => {
            let k = words(t)?.len();
            format!("sq_of {k} (\\i. load 8 h1 (r {r} + 8 * i))")
        }
        _ => "w".to_string(),
    };
    let vens1 = match &out_kind {
        None => format!(
            "{{ intro\n      have k \"{}\" {{ assumption }}\n      apply k \"v\" >> {{ assumption | {{ apply {n}_vens_from{insts1} \"{resarg}\" >> assumption }} }} }}",
            ktext(&fa1)
        ),
        Some((_, None, _, _)) => format!(
            "{{ intro\n      have k \"{}\" {{ assumption }}\n      apply k \"w\" \"v\" >> {{ assumption | {{ apply {n}_vens_from{insts1} \"w\" \"{resarg}\" >> assumption }} }} }}",
            ktext(&fa1)
        ),
        Some((x, Some(t), r, _)) => {
            let k = words(t)?.len();
            let loads: Vec<String> = (0..k).map(|j| format!("(load 8 h1 {})", off(&format!("r {r}"), j))).collect();
            let wrs: Vec<String> = (0..k).map(|j| format!("words_{t}_{j}")).collect();
            let _ = x;
            format!(
                "{{ intro\n      have k \"{}\" {{ assumption }}\n      have a \"at_{t} (r {r}){osn} w h1\" {{ assumption }}\n      unfold_at a [at_{t}_def, fit_{t}_def]\n      have e \"w = dec_{t} {}{osn}\" {{ assumption }}\n      have ve \"{n}_vensures {} w {resarg}\" {{ assumption }}\n      unfold_at ve [e]\n      apply k {} \"v\" >> {{ assumption | {{ apply {n}_vens_from{insts1} {} \"{resarg}\" >> {{ assumption | {{ rewrite [{}]; assumption }} }} }} | {{ intro; rewrite [l_{x}]; simp }} | {{ simp; rewrite [l_{x}] }} | {{ simp }} }} }}",
                ktext(&fa1),
                loads.join(" "),
                vals_d1.join(" "),
                q(&wf),
                q(&wf),
                wrs.join(", ")
            )
        }
    };
    let mut alts1: Vec<String> = vec!["assumption".into(), "arith".into()];
    alts1.extend(at_alts.clone());
    alts1.extend(pure_alt.clone());
    alts1.push(format!("{{ apply {n}_vreq_to{insts1} >> assumption }}"));
    alts1.push(vens1);
    alts1.push("{ simp }".into());
    let wit1s: String = wit1.iter().map(|w| format!(" {}", q(w))).collect();
    let dir1 = format!(
        "  {{ intro\n{size_haves1}{}    {}\n    conjs >> {{\n      {}\n    }}\n  }}",
        ref_haves1.iter().map(|h| format!("    {h}\n")).collect::<String>(),
        if wit1.is_empty() { String::new() } else { format!("exists{wit1s}") },
        alts1.join("\n    | ")
    );
    let fwit: Vec<String> = fnames
        .iter()
        .map(|nm| {
            let x = nm.trim_start_matches("s_");
            wit2.iter().find(|w| w.0 == x).map(|w| w.1.clone()).unwrap_or_else(|| nm.clone())
        })
        .collect();
    let fa2: Vec<String> = factual
        .iter()
        .map(|a| {
            let x = a.trim_start_matches("s_");
            wit2.iter().find(|w| w.0 == x && a.starts_with("s_")).map(|w| w.1.clone()).unwrap_or_else(|| a.clone())
        })
        .collect();
    let fa2s = fa2.join(" ");
    let insts2: String = fa2.iter().map(|a| format!(" {}", q(a.strip_prefix('(').and_then(|s| s.strip_suffix(')')).unwrap_or(a)))).collect();
    let e_rw = match e_names.is_empty() {
        true => String::new(),
        false => format!("unfold_at vr [{}]; ", e_names.join(", ")),
    };
    let vreq2 = format!(
        "{{ apply {n}_vreq_from{insts2} >> {{ assumption | {{ simp }} | {{ {words_rw}assumption }} | {{ {words_rw}have vr \"{n}_vrequires {}\" {{ assumption }}; {e_rw}assumption }} }} }}",
        vact.join(" ")
    );
    let e_goal = match e_names.is_empty() {
        true => String::new(),
        false => format!("rewrite [{}]; ", e_names.join(", ")),
    };
    let ve_words = match words_used.is_empty() {
        true => String::new(),
        false => format!("unfold_at ve [{}]; ", words_used.join(", ")),
    };
    let vw = match &out_kind {
        Some((_, Some(t), _, _)) => {
            let k = words(t)?.len();
            let atw: Vec<String> = (0..k).map(|j| format!("(sq_at w {j})")).collect();
            format!("dec_{t} {}{osn}", atw.join(" "))
        }
        _ => "w".into(),
    };
    let fo_haves: String = match &out_kind {
        Some((x, Some(_), _, _)) => fits_out
            .iter()
            .enumerate()
            .map(|(i, b)| {
                let b = b.replace(&format!("t_{x}"), "w");
                format!("      have o{i} \"{b}\" {{ have t \"{} ==> T\" {{ intro; simp }}; have u \"{n}_ensures {fa2s} w {resarg}\" {{ assumption }}; unfold_at u [{n}_ensures_def]; assumption }}\n", b)
            })
            .collect(),
        _ => String::new(),
    };
    let vout2 = match &out_kind {
        None => String::new(),
        Some((_, None, _, _)) => " w".into(),
        Some((_, Some(_), _, _)) => format!(" ({vw})"),
    };
    let ens2 = match &out_kind {
        None => format!(
            "{{ intro\n      have vk \"{vktext}\" {{ assumption }}\n      have ve \"{n}_vensures {} {resarg}\" {{ apply {n}_vens_to{insts2} \"{resarg}\" >> {{ assumption | {{ {words_rw}assumption }} }} }}\n      apply vk \"v\" >> {{ assumption | {{ {e_goal}{ve_words}assumption }} }} }}",
            vals_d2.join(" ")
        ),
        Some((_, None, _, _)) => format!(
            "{{ intro\n      have vk \"{vktext}\" {{ assumption }}\n      have ve \"{n}_vensures {} w {resarg}\" {{ apply {n}_vens_to{insts2} \"w\" \"{resarg}\" >> {{ assumption | {{ {words_rw}assumption }} }} }}\n      apply vk \"w\" \"v\" >> {{ assumption | {{ {e_goal}{ve_words}assumption }} }} }}",
            vals_d2.join(" ")
        ),
        Some((_, Some(t), r, _)) => format!(
            "{{ intro\n{fo_haves}      have vk \"{vktext}\" {{ assumption }}\n      have ve \"{n}_vensures {}{vout2} {resarg}\" {{ apply {n}_vens_to{insts2} \"w\" \"{resarg}\" >> {{ assumption | {{ {words_rw}assumption }} }} }}\n      apply vk {} \"v\" >> {{ assumption | {{ {e_goal}{ve_words}assumption }} | {{ apply at_{t}_of \"r {r}\" \"r {m}\" \"w\" \"h1\"{osnq} >> {{ assumption | arith | {{ unfold [fit_{t}_def]; conjs >> {{ assumption | simp }} }} }} }} }} }}",
            vals_d2.join(" "),
            q(&vw),
            m = r + 1
        ),
    };
    let mut alts2: Vec<String> = vec!["assumption".into(), "arith".into()];
    alts2.push(vreq2);
    alts2.push(ens2);
    for (x, _) in &wit2 {
        alts2.push(format!("{{ intro; rewrite [l_{x}]; simp }}"));
        alts2.push(format!("{{ simp; rewrite [l_{x}] }}"));
    }
    alts2.push("{ simp }".into());
    let fwits: String = fwit.iter().map(|w| format!(" {}", q(w))).collect();
    let dir2 = format!(
        "  {{ intro\n{}{}    have vk0 \"{vktext}\" {{ assumption }}\n    {}\n    conjs >> {{\n      {}\n    }}\n  }}",
        pure_haves.iter().map(|h| format!("    {h}\n")).collect::<String>(),
        ref_haves2.iter().map(|h| format!("    {h}\n")).collect::<String>(),
        if fwit.is_empty() { String::new() } else { format!("exists{fwits}") },
        alts2.join("\n    | ")
    );
    let lay_rw = String::new();
    out += &format!(
        "theorem {n}_vspec_eq: !U V r h Q. {n}_spec U V r h Q <=> {n}_vspec U V r h Q\nproof\n  intro\n{lay_have}  unfold [{n}_vspec_def]{pure_rw}\n  rewrite [lay]{lay_rw}\n  {unfold_all}\n  split\n{dir1}\n{dir2}\nqed\n\n",
    );
    out += &format!("theorem {n}_vspec_same: {n}_spec = {n}_vspec\nproof ext; ext; ext; ext; ext; rewrite [{n}_vspec_eq] qed\n\n");
    out += &format!("theorem {n}_vspec_back: {n}_vspec = {n}_spec\nproof rewrite [{n}_vspec_same] qed\n\n");
    let _ = (&ens_binders, &resarg);
    if let Some(text) = vdoor(&n, g, ps, &vlist, &binds, &vact, &pures, &reps, &pieces, &numfacts, &out_kind, &vktext, &rt)? {
        out += &text;
    }
    Ok(out)
}

fn tokens(s: &str, from: &str, to: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in s.chars().chain(std::iter::once(' ')) {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        out += if word == from { to } else { &word };
        word.clear();
        out.push(c);
    }
    out.pop();
    out
}

fn chain(items: &[String], last: &str) -> Vec<String> {
    let mut terms = vec![last.to_string()];
    for it in items.iter().rev() {
        let t = format!("star ({it}) ({})", terms[0]);
        terms.insert(0, t);
    }
    terms
}

#[allow(clippy::too_many_arguments)]
fn vdoor(
    n: &str,
    g: &crate::lower::Signature,
    ps: &[P],
    vlist: &str,
    binds: &[String],
    vact: &[String],
    pures: &[String],
    reps: &[(String, String, String)],
    pieces: &[String],
    numfacts: &[String],
    out_kind: &Option<(String, Option<String>, usize, bool)>,
    vktext: &str,
    rt: &str,
) -> Res<Option<String>> {
    let out = match out_kind {
        None => None,
        Some((x, Some(t), r, true)) => Some((x.clone(), t.clone(), *r)),
        _ => return Ok(None),
    };
    let typed: String = binds
        .iter()
        .map(|b| {
            let at = vlist.find(&format!("({b}:")).unwrap_or(0);
            let end = vlist[at..].find(')').map(|e| at + e + 1).unwrap_or(vlist.len());
            format!(" {}", &vlist[at..end])
        })
        .collect();
    let stars = format!("stars {} U V", pieces.iter().rev().fold("Pend".to_string(), |p, s| format!("(Pcons ({s}) {p})")));
    let mut items: Vec<String> = pures.to_vec();
    items.extend(reps.iter().map(|r| r.0.clone()));
    let start = chain(&items, &stars)[0].clone();
    let mut end_items = pures.to_vec();
    let mut at_out = None;
    for (i, (rep, _, _)) in reps.iter().enumerate() {
        let mut e = rep.clone();
        if let Some((x, t, r)) = &out {
            if rep.ends_with(&format!(" v_{x}")) || rep.starts_with(&format!("room_{t} U V (r {r}) ")) {
                e = format!("rep_{t} U V (r {r}) (r {}) w", r + 1);
                at_out = Some(pures.len() + i);
            }
        }
        end_items.push(e);
    }
    if out.is_some() && at_out.is_none() {
        return Ok(None);
    }
    let ends_terms = chain(&end_items, &stars);
    let post = |args: &str| vpost(&format!("{n}_vensures"), args, "(k 0)", rt);
    let acts = vact.join(" ");
    let frame = match &out {
        Some((_, _, r)) => format!("(!p. ~(r {r} <= p /\\ p < r {r} + 8 * r {}) ==> h1 p = h p)", r + 1),
        None => "(!p. h1 p = h p)".to_string(),
    };
    let ends = match &out {
        Some(_) => format!("(?w. holds ({}) h1 /\\ {})", ends_terms[0], post(&format!("{acts} w"))),
        None => post(&acts),
    };
    let mut hyps = vec![
        format!("installed {n}_code f q"),
        format!("q + {n}_size < WORD"),
        "(!y. r y < WORD)".to_string(),
        "(!p. h p < 256)".to_string(),
        "(!p. U p ==> R p)".to_string(),
        "(!p. V p ==> W p)".to_string(),
        format!("holds ({start}) h"),
    ];
    hyps.extend(numfacts.iter().cloned());
    hyps.push(format!("{n}_vrequires {acts}"));
    let fin_body = format!("p1 = r 30 /\\ (!y. 16 <= y ==> k y = r y) /\\ {frame} /\\ {ends}");
    let head = format!(
        "!f R W U V q (r:num -> num) z c h nf vf{typed}.\n  {} ==>\n  ?u. reaches f R W (Mach r z c q h nf vf) u /\\ at u (\\k z1 c1 p1 h1. {fin_body})",
        hyps.join(" /\\\n  ")
    );
    let su = "(safe R r n)";
    let sv = "(safe W r n)";
    let safe = |t: &str| tokens(&tokens(t, "U", su), "V", sv);
    let insts: String = binds.iter().map(|b| format!(" \"{b}\"")).collect();
    let q_proof = match &out {
        None => "apply cq >> assumption".to_string(),
        Some((_, t, r)) => {
            let k = at_out.unwrap_or(0);
            let terms: Vec<String> = ends_terms.iter().map(|t| safe(t)).collect();
            let mut steps = format!("have z0 \"holds ({}) h1\" {{ assumption }}", terms[0]);
            for i in 0..k {
                steps += &format!("; have z{} \"holds ({}) h1\" {{ apply holds_right \"{}\" \"{}\" \"h1\"; assumption }}", i + 1, terms[i + 1], safe(&end_items[i]), terms[i + 1]);
            }
            steps += &format!("; have zt \"holds ({}) h1\" {{ apply holds_left \"{}\" \"{}\" \"h1\"; assumption }}", safe(&end_items[k]), safe(&end_items[k]), terms[k + 1]);
            format!("apply cq \"w\" \"k 0\" >> {{ assumption | {{ {steps}; apply rep_{t}_holds_at \"{su}\" \"{sv}\" \"r {r}\" \"r {}\" \"w\" \"h1\"; assumption }} }}", r + 1)
        }
    };
    let frame_proof = match &out {
        Some((_, _, r)) => format!(
            "{{ intro1; intro\n        have nw \"~(r {r} <= p /\\ p < r {r} + 8 * r {m})\"\n          {{ intro\n            have ow \"{n}_writes r p\" {{ unfold [{n}_writes_def]; arith }}\n            absurd }}\n        auto }}",
            m = r + 1
        ),
        None => "{ intro1; intro; auto }".to_string(),
    };
    let _ = (g, ps);
    let contract = format!(
        "theorem {n}_contract: !f q n. installed {n}_code f q /\\ q + {n}_size < WORD ==>\n  meets f q n {n}_writes {n}_vspec\nproof\n  intro\n  unfold [meets_def]\n  intro\n  \
         have fn \"fine r h\" {{ assumption }}\n  unfold_at fn [fine_def]\n  \
         have sp \"{n}_vspec (safe R r n) (safe W r n) r h Q\" {{ assumption }}\n  \
         unfold_at sp [{n}_vspec_def, {n}_vcall_def]\n  \
         have cq \"{vktext}\" {{ assumption }}\n  \
         obtain \"?u. reaches f R W (Mach r z c q h nf vf) u /\\ at u (\\k z1 c1 p1 h1. {})\"\n    \
         {{ apply {n}_vpro \"f\" \"R\" \"W\" \"{su}\" \"{sv}\" \"q\" \"r\" \"z\" \"c\" \"h\" \"nf\" \"vf\"{insts} >> {{ assumption | {{ intro1; take \"s\"; unfold_at s [safe_def]; assumption }} }} }}\n  \
         obtain \"?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\\ {}\"\n    \
         {{ apply at_reach \"f\" \"R\" \"W\" \"Mach r z c q h nf vf\" \"u\" >> assumption }}\n  \
         exists \"k\" \"z1\" \"c1\" \"h1\" \"nf1\" \"vf1\"\n  \
         have pe \"p1 = r 30\" {{ assumption }}\n  \
         conjs >> {{ {{ have e \"r 30 = p1\" {{ rewrite [pe] }}; rewrite [e]; assumption }}\n    \
         | {{ {q_proof} }}\n    | {{ unfold [abi_def]; intro1; intro; auto }}\n    | {frame_proof} }}\nqed\n",
        safe(&fin_body),
        safe(&fin_body)
    );
    let mut text = format!("-- value door of {n}\n");
    text += &format!("-- theorem {n}_vpro: {head}\n").replace('\n', "\n-- ").trim_end_matches("-- ").to_string();
    text += "-- the contract\n";
    for l in contract.lines() {
        text += &format!("-- {l}\n");
    }
    text += "-- end of the value door\n\n";
    Ok(Some(text))
}

pub fn vgoal(name: &str, shape: &str) -> Option<(String, String)> {
    let start = shape.find(&format!("-- value door of pel_{name}\n"))?;
    let rest = &shape[start..];
    let stop = rest.find("-- end of the value door\n")?;
    let block = &rest[..stop];
    let (thm, contract) = block.split_once("-- the contract\n")?;
    let lines = |t: &str| t.lines().filter_map(|l| l.strip_prefix("-- ").or(l.strip_prefix("--"))).collect::<Vec<_>>().join("\n");
    let thm = lines(thm);
    let thm = thm.split_once('\n').map(|x| x.1.to_string()).unwrap_or_default();
    Some((thm, lines(contract)))
}

pub fn vstated(name: &str, shape: &str, body: &str) -> Option<String> {
    let (thm, contract) = vgoal(name, shape)?;
    Some(format!("{thm}\nproof\n{}\nqed\n\n{contract}\n", body.trim_end()))
}

fn rep_ok_of(rep: &str) -> String {
    let mut parts: Vec<&str> = rep.split(' ').collect();
    let head = parts[0].to_string();
    let ok = if head.starts_with("room_") {
        format!("{head}_ok")
    } else if head.ends_with("_ro") {
        format!("{}_rok", &head[..head.len() - 3])
    } else {
        format!("{head}_ok")
    };
    parts[0] = &ok;
    let s = parts.join(" ");
    s
}

pub fn door(name: &str, stated: &str) -> String {
    let n = format!("pel_{name}");
    let head = format!("theorem {n}_contract: !f q n. installed {n}_code f q /\\ q + {n}_size < WORD ==>\n  meets f q n {n}_writes {n}_spec\n");
    match stated.contains(&head) {
        false => stated.to_string(),
        true => format!(
            "{}\n\ntheorem {n}_contract: !f q n. installed {n}_code f q /\\ q + {n}_size < WORD ==>\n  meets f q n {n}_writes {n}_vspec\nproof\n  rewrite [{n}_vspec_back]; intro; apply {n}_fcontract >> assumption\nqed\n",
            stated.replacen(&head, &head.replacen("_contract:", "_fcontract:", 1), 1).trim_end()
        ),
    }
}

pub fn accepted(name: &str, flat: &str) -> String {
    let n = format!("pel_{name}");
    let value = flat.replacen(&format!("theorem {n}_accepted:"), &format!("theorem {n}_vaccepted:"), 1).replacen(&format!("(lift_z {n}_spec) q"), &format!("(lift_z {n}_vspec) q"), 1);
    let at = flat.find("\nproof\n").unwrap_or(flat.len());
    format!("{}\n\n{}\nproof\n  rewrite [{n}_vspec_same]; intro; apply {n}_vaccepted >> assumption\nqed\n", value.trim_end(), &flat[..at])
}

pub fn shown(name: &str, shape: &str, accepted: &str) -> String {
    let n = format!("pel_{name}");
    if !shape.contains(&format!("theorem {n}_vspec_same:")) {
        return String::new();
    }
    let heads = [format!("define {n}_vrequires "), format!("define {n}_vensures "), format!("define {n}_vcall "), format!("define {n}_vspec ")];
    let defs: Vec<String> = shape
        .split("\n\n")
        .filter(|b| heads.iter().any(|h| b.trim_start().starts_with(h.as_str())))
        .flat_map(|b| b.trim().lines().map(|l| format!("--   {l}")).collect::<Vec<_>>())
        .collect();
    let stated = match accepted.find(&format!("theorem {n}_accepted:")) {
        Some(at) => accepted[at..].replacen(&format!("theorem {n}_accepted:"), &format!("theorem {n}_vaccepted:"), 1).replacen(&format!("(lift_z {n}_spec) q"), &format!("(lift_z {n}_vspec) q"), 1),
        None => String::new(),
    };
    format!(
        "-- The same contract over struct and enum values, from build/{name}_shape.thy.\n\
         -- rep_T, room_T, at_T, dec_T and fit_T are in build/values.thy; the build proves {n}_vspec_same: {n}_spec = {n}_vspec.\n\
         -- The build states {n}_contract over {n}_vspec: from {n}_vpro for given code with a value door, else from {n}_fcontract.\n{}\n\n{}\n\n",
        defs.join("\n"),
        stated.trim_end()
    )
}
