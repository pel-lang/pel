use super::{Prover, Unit};
use crate::lower::{signature, Place, Signature};
use crate::syntax::{Expr, ExprKind};
use pel_optimizer::{Bound, ReadSpan};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy)]
struct Affine<'a> {
    variable: &'a str,
    scale: u64,
    offset: u64,
}

fn literal(e: &Expr) -> Option<u64> {
    if let ExprKind::Num(n) = e.kind {
        u64::try_from(n).ok()
    } else {
        None
    }
}

fn affine(e: &Expr) -> Option<Affine<'_>> {
    match &e.kind {
        ExprKind::Var(s) => Some(Affine {
            variable: s,
            scale: 1,
            offset: 0,
        }),
        ExprKind::Bin(op @ ("+" | "*"), left, right) => {
            let (mut x, n) = if let Some(n) = literal(right) {
                (affine(left)?, n)
            } else {
                (affine(right)?, literal(left)?)
            };
            if *op == "+" {
                x.offset = x.offset.checked_add(n)?;
            } else {
                x.scale = x.scale.checked_mul(n)?;
                x.offset = x.offset.checked_mul(n)?;
            }
            (x.scale != 0).then_some(x)
        }
        _ => None,
    }
}

const RESULT: usize = 8;
const SLOTS: usize = RESULT + 1;
type Order = [[Option<u8>; SLOTS]; SLOTS];

fn register(g: &Signature, name: &str, result: Option<&str>) -> Option<usize> {
    if Some(name) == result {
        return Some(RESULT);
    }
    let Place::Param(i) = g.before.get(name)? else {
        return None;
    };
    (*i < 8).then_some(*i)
}

fn unknown(register: usize) -> Bound {
    Bound {
        register,
        min: 0,
        max: u64::MAX,
        below: 0,
    }
}

fn collect<'a>(
    e: &'a Expr,
    g: &Signature,
    ranges: &mut BTreeMap<&'a str, Bound>,
    order: &mut Order,
    result: Option<&str>,
) {
    let ExprKind::Bin(op, a, b) = &e.kind else {
        return;
    };
    if *op == "&&" {
        collect(a, g, ranges, order, result);
        collect(b, g, ranges, order, result);
        return;
    }
    let (lhs, rhs) = if matches!(*op, ">" | ">=") {
        (b, a)
    } else {
        (a, b)
    };
    if !matches!(*op, "<" | ">" | "<=" | ">=" | "==") {
        return;
    }
    let strict = u64::from(matches!(*op, "<" | ">"));
    if let (ExprKind::Var(x), ExprKind::Var(y)) = (&lhs.kind, &rhs.kind) {
        if let (Some(i), Some(j)) = (register(g, x, result), register(g, y, result)) {
            ranges.entry(x).or_insert(unknown(i));
            ranges.entry(y).or_insert(unknown(j));
            order[i][j] = order[i][j].max(Some(strict as u8));
            if *op == "==" {
                order[j][i] = order[j][i].max(Some(0));
            }
        }
        return;
    }
    let upper = affine(lhs).zip(literal(rhs));
    let lower = affine(rhs).zip(literal(lhs));
    let Some((term, n)) = upper.or(lower) else {
        return;
    };
    let Some(i) = register(g, term.variable, result) else {
        return;
    };
    let b = ranges.entry(term.variable).or_insert(unknown(i));
    if upper.is_some() || *op == "==" {
        if let Some(max) = n
            .checked_sub(strict)
            .and_then(|x| x.checked_sub(term.offset))
        {
            b.max = b.max.min(max / term.scale);
        }
    }
    if lower.is_some() || *op == "==" {
        if let Some(min) = n
            .checked_add(strict)
            .and_then(|x| x.checked_sub(term.offset))
        {
            b.min = b.min.max(min.div_ceil(term.scale));
        }
    }
}

fn close(ranges: &mut BTreeMap<&str, Bound>, mut order: Order) -> bool {
    for pivot in 0..SLOTS {
        for from in 0..SLOTS {
            let Some(a) = order[from][pivot] else {
                continue;
            };
            for to in 0..SLOTS {
                let Some(b) = order[pivot][to] else { continue };
                let Some(d) = a.checked_add(b) else {
                    return false;
                };
                if from == to && d != 0 {
                    return false;
                }
                order[from][to] = order[from][to].max(Some(d));
            }
        }
    }
    let originals: Vec<_> = ranges.values().copied().collect();
    for b in ranges.values_mut() {
        for a in &originals {
            if let Some(d) = order[a.register][b.register] {
                let Some(lower) = a.min.checked_add(u64::from(d)) else {
                    return false;
                };
                b.min = b.min.max(lower);
            }
            if let Some(d) = order[b.register][a.register] {
                if d > 0 {
                    b.below |= 1 << a.register;
                }
                if a.max < u64::MAX {
                    let Some(upper) = a.max.checked_sub(u64::from(d)) else {
                        return false;
                    };
                    b.max = b.max.min(upper);
                }
            }
        }
        if b.min > b.max {
            return false;
        }
    }
    true
}

pub(super) struct Proved {
    pub libraries: Vec<PathBuf>,
    pub bounds: Vec<Bound>,
    results: BTreeMap<String, (u64, u64)>,
    pub read_span: Option<ReadSpan>,
    pub write_base: Option<usize>,
}

impl Proved {
    pub(super) fn apply(&self, hints: &mut crate::opt::Hints) {
        hints.bounds = self.bounds.clone();
        if !self.results.is_empty() {
            hints.returns = hints
                .targets
                .iter()
                .map(|name| self.results.get(name).copied())
                .collect();
        }
        hints.read_span = self.read_span;
        hints.write_base = self.write_base;
    }
}

mod results;

fn span_theorem(
    window: &super::reading::Window,
    f: &crate::syntax::FnDef,
    g: &Signature,
    premise: &str,
    text: &str,
) -> Option<(ReadSpan, String, String)> {
    let (span, lo) = window.read_span.as_ref()?;
    let mut equalities = String::new();
    let mut steps = String::new();
    let mut labels = Vec::new();
    for (x, _) in &f.params {
        let (i, term) = match g.before[x] {
            Place::Param(i) if i < 8 => (i, format!("v_{x}")),
            Place::Slice(i, _) if i == span.base && i < 7 => (i + 1, format!("sq_len s_{x}")),
            _ => return None,
        };
        let claim = format!("r {i} = {term}");
        equalities += &format!("{claim} ==> ");
        let label = format!("reg{i}");
        steps += &format!("; have {label} \"{claim}\" {{ assumption }}");
        labels.push(label);
    }
    let claim = format!("!{} (r:num -> num) (h:num -> num) j. {premise} ==> {equalities}j < {} ==> {} r h (r {} + {lo} + j)",
                         g.list, span.bytes, window.external, span.base);
    let key = pel_digest::hex(&pel_digest::sha256(format!("{text}\n{claim}").as_bytes()));
    let label = format!(
        "pel_{}_bound_read_{}_{}_{key}",
        f.name, span.base, span.bytes
    );
    let proof = format!("\ntheorem {label}: {claim}\nproof\n  intro; have pre \"{premise}\" {{ assumption }}; unfold_at pre [pel_{}_requires_def]{steps}; simp [{}]; conjs >> arith\nqed\n",f.name,labels.join(", "));
    Some((*span, label, proof))
}

fn write_theorem(
    f: &crate::syntax::FnDef,
    g: &Signature,
    text: &str,
) -> Option<(usize, String, String)> {
    let &[base] = g.unique.as_slice() else {
        return None;
    };
    if base >= 7
        || !g.shared.is_empty()
        || g.wide.contains(&base)
        || !f.params.iter().any(|(x, ty)| {
            matches!(ty, crate::syntax::Type::Slice(true, t, _) if t == "u8")
                && matches!(g.before.get(x), Some(Place::Unique(i, _)) if *i == base)
        })
    {
        return None;
    }
    let claim = format!(
        "!r i. i < r {} ==> pel_{}_writes r (r {base} + i)",
        base + 1,
        f.name,
    );
    let key = pel_digest::hex(&pel_digest::sha256(format!("{text}\n{claim}").as_bytes()));
    let label = format!("pel_{}_bound_write_{base}_{key}", f.name);
    let proof = format!("\ntheorem {label}: {claim}\nproof\n  intro\n  rewrite [pel_{}_writes_def]\n  apply owned_take \"UPDATE (\\y. Dead) {base} Unique\" \"lens r\" \"r\" \"{base}\" >> {{ {{ simp [UPDATE_def] }} | arith | {{ simp [lens_def]; arith }} }}\nqed\n", f.name);
    Some((base, label, proof))
}

fn certify<T>(
    prover: &Prover,
    base: &[PathBuf],
    face: &Path,
    key: &str,
    script: &str,
    pending: &[(String, T)],
) -> Option<PathBuf> {
    let thy = prover.out.join(format!("{key}.thy"));
    let prepare = || {
        let mut deps = base.to_vec();
        deps.push(face.to_path_buf());
        crate::pool::write_generated(&thy, script).ok()?;
        let title = format!("the contract bounds for {key}");
        let library = prover.run(key, &deps, &thy, &[], &title).ok()?;
        if std::fs::read_to_string(&thy).ok()? != script {
            return None;
        }
        let exports = std::fs::read_to_string(&library).ok()?;
        let proof = std::fs::read_to_string(library.with_extension("holproof")).ok()?;
        checked(pending, &exports, &proof).then_some(library)
    };
    let result = prepare();
    if result.is_none() {
        super::forget(&prover.out, key);
        println!("  {key}: could not certify the bounds, ignoring them");
    }
    result
}

pub(super) fn prove(
    prover: &Prover,
    units: &[Unit],
    texts: &[String],
    faces: &HashMap<String, PathBuf>,
    base: &[PathBuf],
    selected: Option<&str>,
    windows: Option<&super::reading::Windows>,
    exported: bool,
    memory: bool,
) -> HashMap<String, Proved> {
    let mut results = HashMap::new();
    let mut providers = HashMap::new();
    let mut cached = HashMap::new();
    if exported {
        providers.extend(
            units
                .iter()
                .zip(texts)
                .map(|(u, text)| (&u.name, (u, text))),
        );
    }
    for (unit, text) in units.iter().zip(texts) {
        if selected.is_some_and(|id| unit.name != id) {
            continue;
        }
        if unit.trusted
            || unit.given.is_some()
            || unit.again
            || unit.back.is_some()
            || !unit.cycle.is_empty()
            || !unit.calls.is_empty() && !exported
        {
            continue;
        }
        let Ok(f) = crate::modular::declared(&unit.face) else {
            continue;
        };
        if f.reads.is_some()
            || (f.requires.is_empty() && unit.calls.is_empty())
        {
            continue;
        }
        let Ok(g) = signature(f) else { continue };
        let mut ranges = BTreeMap::new();
        let mut order = [[None; SLOTS]; SLOTS];
        for e in &f.requires {
            collect(e, &g, &mut ranges, &mut order, None);
        }
        if !close(&mut ranges, order) {
            continue;
        }
        let spec = format!("pel_{}_requires", f.name);
        let premise = format!("{spec} {}", g.args.join(" "));
        let mut pending = Vec::new();
        let mut script = String::new();
        for (&x, &bound) in &ranges {
            if bound == unknown(bound.register) {
                continue;
            }
            let mut props = Vec::new();
            if bound.min > 0 {
                props.push(format!("{} <= v_{x}", bound.min));
            }
            if bound.max < u64::MAX {
                props.push(format!("v_{x} <= {}", bound.max));
            }
            for (&y, other) in &ranges {
                if bound.below & (1 << other.register) != 0 {
                    props.push(format!("v_{x} < v_{y}"));
                }
            }
            let statement = format!("!{}. {premise} ==> {}", g.list, props.join(" /\\ "));
            let key = pel_digest::hex(&pel_digest::sha256(
                format!("{text}\n{statement}").as_bytes(),
            ));
            let name = format!("pel_{}_bound_{}_{}", f.name, bound.register, key);
            let prove = if props.len() == 1 {
                "arith"
            } else {
                "conjs >> arith"
            };
            script += &format!("\ntheorem {name}: {statement}\nproof\n  intro; have pre \"{premise}\" {{ assumption }}; unfold_at pre [{spec}_def]; {prove}\nqed\n");
            pending.push((name, Some(bound)));
        }
        let read_span = windows
            .and_then(|w| span_theorem(w.window(&unit.name), f, &g, &premise, text))
            .map(|(span, label, theorem)| {
                script += &theorem;
                pending.push((label, None));
                span
            });
        let write_base = windows
            .filter(|_| memory)
            .and_then(|_| write_theorem(f, &g, text))
            .map(|(base, label, theorem)| {
                script += &theorem;
                pending.push((label, None));
                base
            });
        let mut returned = BTreeMap::new();
        let mut libraries = Vec::new();
        if exported {
            for name in &unit.calls {
                if name == &unit.name || returned.contains_key(name) {
                    continue;
                }
                let Some(&(provider, public)) = providers.get(name) else {
                    continue;
                };
                let proof = cached.entry(name).or_insert_with(|| {
                    let (range, label, theorem) = results::prove_for(provider, public)?;
                    let key = format!("{name}_result");
                    let library =
                        certify(prover, base, &faces[name], &key, &theorem, &[(label, ())])?;
                    Some((range, library))
                });
                if let Some((range, lib)) = proof {
                    libraries.push(lib.clone());
                    returned.insert(name.clone(), *range);
                }
            }
        }
        let mut proved = Proved {
            libraries,
            bounds: Vec::new(),
            results: returned,
            read_span: None,
            write_base: None,
        };
        if !pending.is_empty() {
            let key = format!("{}_ranges", unit.name);
            if let Some(library) =
                certify(prover, base, &faces[&unit.name], &key, &script, &pending)
            {
                proved.libraries.push(library);
                proved.bounds = pending.into_iter().filter_map(|(_, b)| b).collect();
                proved.read_span = read_span;
                proved.write_base = write_base;
            }
        }
        if !proved.libraries.is_empty() {
            results.insert(unit.name.clone(), proved);
        }
    }
    results
}

fn checked<T>(pending: &[(String, T)], exports: &str, proof: &str) -> bool {
    let mut facts = exports.lines().filter_map(|s| s.strip_prefix("fact "));
    let mut lemmas = proof.lines().filter_map(|s| s.strip_prefix("lemma "));
    for (label, _) in pending {
        if !facts
            .next()
            .and_then(|s| s.split_once(" false "))
            .is_some_and(|(n, i)| n == label && i.parse::<usize>().is_ok())
            || !lemmas
                .next()
                .and_then(|s| s.split_once(" 0 "))
                .is_some_and(|(n, i)| n == label && i.parse::<usize>().is_ok())
        {
            return false;
        }
    }
    facts.next().is_none() && lemmas.next().is_none()
}

pub(super) fn sweep(
    path: &Path,
    used: &std::cell::OnceCell<std::collections::HashSet<std::ffi::OsString>>,
) {
    let Some(out) = path.parent() else { return };
    let Some(key) = path.file_stem().and_then(|n| n.to_str()) else {
        return;
    };
    let lib = path.with_extension("lib");
    let prefix = if let Some(name) = key.strip_suffix("_ranges") {
        let active = out.join(format!("{name}_code.uses"));
        if std::fs::read_to_string(&active).is_ok_and(|list| {
            list.lines()
                .any(|p| Path::new(p).file_name() == lib.file_name())
        }) {
            return;
        }
        format!("\ntheorem pel_{name}_bound_")
    } else if let Some(name) = key.strip_suffix("_result") {
        let active = used.get_or_init(|| {
            std::fs::read_to_string(out.join("program.uses"))
                .unwrap_or_default()
                .lines()
                .filter_map(|p| Path::new(p).file_name().map(|n| n.to_owned()))
                .collect()
        });
        if lib.file_name().is_some_and(|n| active.contains(n)) {
            return;
        }
        format!("\ntheorem pel_{name}_bound_result_")
    } else {
        return;
    };
    if std::fs::read_to_string(path).is_ok_and(|text| text.starts_with(&prefix)) {
        super::forget(out, key);
        let _ = std::fs::remove_file(path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn derive(params: &str, clause: &str) -> Option<BTreeMap<String, Bound>> {
        let source = format!("pub fn main({params}) -> (r: usize) {clause} {{ return 0; }}");
        let items = crate::syntax::parse(&source).unwrap();
        let crate::syntax::Item::Fn(f) = &items[0] else {
            panic!()
        };
        let signature = signature(f).unwrap();
        let mut ranges = BTreeMap::new();
        let mut order = [[None; SLOTS]; SLOTS];
        for req in &f.requires {
            collect(req, &signature, &mut ranges, &mut order, None);
        }
        if !close(&mut ranges, order) {
            return None;
        }
        Some(
            ranges
                .into_iter()
                .map(|(x, b)| (x.to_string(), b))
                .collect(),
        )
    }

    #[test]
    fn affine_forms_round_outwards_and_use_physical_arguments() {
        let params = "a: &[u8], x: usize, y: usize";
        let bounds = derive(params, "requires 3 * (2 + x) < 28, 8 <= 3 * x, y == 7").unwrap();
        assert_eq!(
            bounds["x"],
            Bound {
                register: 2,
                min: 3,
                max: 7,
                below: 0
            }
        );
        assert_eq!(
            bounds["y"],
            Bound {
                register: 3,
                min: 7,
                max: 7,
                below: 0
            }
        );
        let bounds = derive(params, "requires 21 > x * 3, 1 < 3 * x").unwrap();
        assert_eq!((bounds["x"].min, bounds["x"].max), (1, 6));
    }

    #[test]
    fn conclusions_and_conditional_hypotheses_are_not_guarantees() {
        let params = "x: usize, y: usize";
        for clause in [
            "ensures x < 256",
            "requires x < 256 || y == 0",
            "requires 0 < y ==> x < 256",
            "requires x * y < 256",
            "requires 0 * x < 256",
            "requires 2 * (18446744073709551615 * x) < 256",
            "requires x + 18446744073709551615 + 3 < 256",
        ] {
            assert!(derive(params, clause).unwrap().is_empty(), "{clause}");
        }
        assert!(derive(params, "requires 256 <= x, x < 256").is_none());
    }

    #[test]
    fn compose_non_strict_and_strict_hypotheses_in_both_directions() {
        let params = "x: usize, y: usize, z: usize";
        let bounds = derive(params, "requires 8 <= x, y > x, z >= y, z < 257").unwrap();
        assert_eq!(
            bounds["x"],
            Bound {
                register: 0,
                min: 8,
                max: 255,
                below: 6
            }
        );
        assert_eq!(
            bounds["y"],
            Bound {
                register: 1,
                min: 9,
                max: 256,
                below: 0
            }
        );
        assert_eq!(
            bounds["z"],
            Bound {
                register: 2,
                min: 9,
                max: 256,
                below: 0
            }
        );
        let bounds = derive(params, "requires x == y, y < z, z <= 16").unwrap();
        assert_eq!((bounds["x"].max, bounds["x"].below), (15, 4));
        assert!(derive(params, "requires x <= z, z < y, y <= x").is_none());
        assert!(derive(params, "requires x < y, y < z, z <= 1").is_none());
        assert!(derive(params, "requires 18446744073709551615 <= x, x < y").is_none());
    }

    #[test]
    fn exports_and_closed_proofs_are_required_in_order() {
        let pending = [("x".to_string(), unknown(0)), ("z".to_string(), unknown(2))];
        let lib = "fact x false 11\nfact z false 20";
        let trace = "lemma x 0 32\nlemma z 0 56";
        assert!(checked(&pending, lib, trace));
        for bad in [
            "",
            "fact x false 11",
            "fact x true 11\nfact z false 20",
            "fact z false 11\nfact x false 20",
            "fact x false x\nfact z false 20",
        ] {
            assert!(!checked(&pending, bad, trace));
        }
        for bad in [
            "",
            "lemma x 0 32",
            "lemma x 0 32\nlemma z 1 56",
            "lemma x 0 32\nlemma x 0 56",
            "lemma x 0 1\nlemma z 0 1\nlemma y 0 1",
        ] {
            assert!(!checked(&pending, lib, bad));
        }
    }
}
