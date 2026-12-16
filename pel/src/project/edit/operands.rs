use super::super::Prover;
use crate::sepgen::rename;
use crate::Res;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

const LIMIT: usize = 1 << 20;

pub(in crate::project) struct Previous {
    unit: String,
    code: String,
    body: String,
    slots: Vec<(usize, usize)>,
    failed: Arc<AtomicBool>,
}

pub(in crate::project) struct Instance {
    unit: String,
    lemma: String,
    proof: String,
    seconds: u64,
    failed: Arc<AtomicBool>,
}

fn instruction_list(text: &str, unit: &str) -> Option<String> {
    let header = format!("print pel_{unit}_code = ");
    let mut lists = text.lines().filter_map(|line| line.strip_prefix(&header));
    let code = lists.next()?;
    if lists.next().is_some() || code.len() > LIMIT || !code.starts_with("Cons ") {
        return None;
    }
    let mut depth = 0usize;
    for byte in code.bytes() {
        match byte {
            b'(' => depth += 1,
            b')' => depth = depth.checked_sub(1)?,
            b' ' | b'_' | b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z' => {}
            _ => return None,
        }
    }
    (depth == 0 && code.trim_end_matches(')').ends_with(" Nil")).then(|| code.to_string())
}

fn operand(part: &str) -> Option<(&str, u16, u32, &str)> {
    let (fields, rest) = part.strip_prefix('(')?.split_once(')')?;
    let (head, literal) = fields.rsplit_once(' ')?;
    let mut words = head.split(' ');
    let (count, limit) = match words.next()? {
        "Movz" => (1, 65536),
        "Addi" | "Subi" => (2, 4096),
        _ => return None,
    };
    for _ in 0..count {
        let register = words.next()?;
        let r = register.parse::<u8>().ok()?;
        if r > 31 || r.to_string() != register {
            return None;
        }
    }
    let n = literal.parse::<u16>().ok()?;
    (words.next().is_none() && u32::from(n) < limit && n.to_string() == literal)
        .then_some((head, n, limit, rest))
}

struct Parameter {
    first: usize,
    before: u16,
    after: u16,
    limit: u32,
}

struct Slots {
    program: String,
    words: usize,
    positions: Vec<(usize, usize)>,
    values: Vec<Parameter>,
}

impl Slots {
    fn between(old: &str, new: &str) -> Option<Self> {
        let mut before = old.split("Cons ").skip(1);
        let mut program = String::with_capacity(new.len());
        let mut positions = vec![];
        let mut values = Vec::<Parameter>::new();
        let mut words = 0;
        for after in new.split("Cons ").skip(1) {
            words += 1;
            program.push_str("Cons ");
            let prior = before.next()?;
            if prior == after {
                program.push_str(after);
                continue;
            }
            let (head, a, _, rest) = operand(prior)?;
            let (other, b, limit, next) = operand(after)?;
            if head != other || a == b || rest != next || positions.len() >= 8 {
                return None;
            }
            let first = if let Some(p) = values.iter_mut().find(|p| (p.before, p.after) == (a, b)) {
                p.limit = p.limit.min(limit);
                p.first
            } else {
                values.push(Parameter { first: words, before: a, after: b, limit });
                words
            };
            positions.push((words, first));
            write!(program, "({head} pelimm{first}){rest}").ok()?;
        }
        (before.next().is_none() && !values.is_empty()).then_some(Self { program, words, positions, values })
    }

    fn generate(&self, unit: &str, body: &str, failed: Arc<AtomicBool>) -> Option<Instance> {
        let base = format!("pel_{unit}");
        let stem = format!("{base}_operand");
        let (top, tail) = body.split_once("\nqed")?;
        let (statement, script) = top.split_once("\nproof\n")?;
        let args = statement.strip_prefix(&format!("theorem {base}_tri: !f "))?;
        if body.contains("pelimm") || body.contains(&stem) || !script.contains(&format!("drive [{base}")) {
            return None;
        }
        let mut params = String::new();
        let mut variables = String::new();
        let mut bound = String::new();
        let mut terms = String::new();
        let mut specs = String::new();
        let mut facts = String::new();
        for Parameter { first: i, after: n, limit, .. } in &self.values {
            write!(params, " (pelimm{i}:num)").ok()?;
            write!(variables, " pelimm{i}").ok()?;
            write!(bound, "pelimm{i} < {limit} ==> ").ok()?;
            write!(terms, " {n}").ok()?;
            write!(specs, " \"{n}\"").ok()?;
            writeln!(facts, "  have lim{i} \"{n} < {limit}\" {{ arith }}").ok()?;
        }
        let abstracted = |text: &str| {
            let mut text = rename(text, &format!("{base}_code"), &format!("({stem}_code{variables})"));
            for suffix in ["code_def", "size", "size_def"] {
                text = rename(&text, &format!("{base}_{suffix}"), &format!("{stem}_{suffix}"));
            }
            text
        };
        let size = self.words.checked_mul(4)?;
        let lemma = format!(
            "define {stem}_code{params} = {};\n\ndefine {stem}_size = {size};\n\n\
             theorem {stem}_tri: !{}. {bound}!f {}\nproof\n{}\nqed\n",
            self.program, params.trim_start(), abstracted(args), abstracted(script)
        );
        let proof = format!(
            "{statement}\nproof\n{facts}  have sc \"{base}_code = {stem}_code{terms}\" {{ unfold [{base}_code_def, {stem}_code_def]; refl }}\n  \
             have sz \"{base}_size = {stem}_size\" {{ unfold [{base}_size_def, {stem}_size_def]; refl }}\n  \
             use {stem}_tri{specs}\n  unfold_last []\n  rewrite [sc, sz]\n  assumption\nqed{tail}"
        );
        let seconds = (self.words as u64).div_ceil(64).clamp(1, 12);
        Some(Instance { unit: unit.to_string(), lemma, proof, seconds, failed })
    }
}

pub(in crate::project) fn preview(unit: &str, theory: &str) -> Option<String> {
    let (_, rest) = theory.split_once(&format!("define pel_{unit}_code = "))?;
    let (ops, _) = rest.split_once(";\n")?;
    let ops = ops.replacen(" (Nil)", " Nil", 1);
    let printed = format!("print pel_{unit}_code = {ops}\n");
    let code = instruction_list(&printed, unit)?;
    let words = code.matches("Cons ").count();
    (128..=4096).contains(&words).then_some(printed)
}

pub(in crate::project) fn concrete(unit: &str, printed: &str, body: &str) -> Option<Instance> {
    if body.len() > LIMIT || body.contains("pelimm") {
        return None;
    }
    let base = format!("pel_{unit}");
    let stem = format!("{base}_operand");
    let code = instruction_list(printed, unit)?;
    let words = code.matches("Cons ").count();
    let (top, tail) = body.split_once("\nqed")?;
    let (statement, script) = top.split_once("\nproof\n")?;
    if !statement.starts_with(&format!("theorem {base}_tri: !f ")) || body.contains(&stem)
        || !script.contains(&format!("drive [{base}")) {
        return None;
    }
    let mut claim = top.to_string();
    for suffix in ["tri", "code", "code_def", "size", "size_def"] {
        claim = rename(&claim, &format!("{base}_{suffix}"), &format!("{stem}_{suffix}"));
    }
    let size = words.checked_mul(4)?;
    let lemma = format!(
        "define {stem}_code = {code};\n\ndefine {stem}_size = {size};\n\n{claim}\nqed\n"
    );
    let proof = format!(
        "{statement}\nproof\n  have sc \"{base}_code = {stem}_code\" {{ unfold [{base}_code_def, {stem}_code_def]; refl }}\n  \
         have sz \"{base}_size = {stem}_size\" {{ unfold [{base}_size_def, {stem}_size_def]; refl }}\n  \
         use {stem}_tri\n  unfold_last []\n  rewrite [sc, sz]\n  assumption\nqed{tail}"
    );
    let seconds = (words as u64).div_ceil(64).clamp(1, 12);
    Some(Instance { unit: unit.to_string(), lemma, proof, seconds, failed: Arc::default() })
}

pub(in crate::project) fn prepare(previous: &mut Option<Previous>, unit: &str, out: &Path, body: &str, preview: Option<&str>) -> Option<Instance> {
    let prior = previous.take();
    if body.len() > LIMIT || !body.starts_with(&format!("theorem pel_{unit}_tri: ")) {
        return None;
    }
    let code = if let Some(printed) = preview {
        instruction_list(printed, unit)?
    } else {
        let path = out.join(format!("{unit}_code.out"));
        if path.metadata().ok()?.len() > (4 * LIMIT) as u64 {
            return None;
        }
        instruction_list(&std::fs::read_to_string(path).ok()?, unit)?
    };
    let current = previous.insert(Previous {
        unit: unit.to_string(),
        body: body.to_string(),
        code,
        slots: vec![],
        failed: Arc::default(),
    });
    if !matches!(out.join(format!("{unit}_operand.given")).try_exists(), Ok(false)) {
        return None;
    }
    let old = prior.filter(|p| p.unit == unit && p.body == body)?;
    if old.code == current.code {
        current.slots = old.slots;
        current.failed = old.failed;
        return None;
    }
    let slots = Slots::between(&old.code, &current.code)?;
    current.slots = slots.positions.clone();
    if current.slots == old.slots {
        current.failed = old.failed;
        if current.failed.load(Ordering::Relaxed) {
            return None;
        }
    } else if slots.values.len() > 1 {
        return None;
    }
    slots.generate(unit, body, current.failed.clone())
}

impl Instance {
    pub(in crate::project) fn matches(&self, unit: &str) -> bool {
        self.unit == unit
    }

    pub(in crate::project) fn establish(&self, prover: &Prover, uses: &[PathBuf], limit: Option<u64>) -> Res<PathBuf> {
        let unit = &self.unit;
        let kind = format!("{unit}_operand");
        let code = prover.out.join(format!("{unit}_code.lib"));
        let loading = prover.out.join(format!("{unit}_loading.lib"));
        let deps: Vec<_> = uses.iter().filter(|p| **p != code && **p != loading).cloned().collect();
        if !uses.contains(&code) || deps.len() + 1 + usize::from(uses.contains(&loading)) != uses.len()
            || prover.out.join(format!("{kind}.given")).exists() {
            return Err("ineligible code dependencies".into());
        }
        let source = prover.out.join(format!("{kind}.thy"));
        crate::pool::write_generated(&source, &self.lemma).map_err(|e| e.to_string())?;
        let budget = Some(limit.unwrap_or(self.seconds).min(self.seconds));
        prover.run_limited(&kind, &deps, &source, &[], &format!("instruction operands of {unit}"), budget)
    }

    pub(in crate::project) fn attempt(&self, prover: &Prover, uses: &[PathBuf], thy: &Path, limit: Option<u64>, what: &str) -> Res<PathBuf> {
        let unit = &self.unit;
        let lib = self.establish(prover, uses, limit)?;
        let mut deps = uses.to_vec();
        deps.push(lib);
        crate::pool::write_generated(thy, &self.proof).map_err(|e| e.to_string())?;
        let mut closer = prover.clone();
        if prover.overlap {
            closer.worker = prover.worker.auxiliary();
        }
        closer.run_limited(&format!("{unit}_body"), &deps, thy, &[], what, limit)
    }

    pub(in crate::project) fn reject(&self) {
        self.failed.store(true, Ordering::Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    const BODY: &str = "theorem pel_f_tri: !f q. T pel_f_code pel_f_size pel_f_code_next\nproof\n  drive [pel_f_code_def, pel_f_size_def]\nqed\n\ntheorem rest: T\nproof\n  trivial\nqed\n";

    fn code(v: &str) -> String {
        format!("Cons (Movz 7 {v}) (Cons (Movz 7 1) (Cons (Nop) Nil))")
    }

    #[test]
    fn parallel_image_requires_the_same_unit_and_a_bounded_list() {
        let definition = |n: usize| format!("define pel_f_code = {}Cons Ret (Nil){};\n", "Cons (Nop) (".repeat(n - 1), ")".repeat(n - 1));
        for n in [2, 127, 4097] {
            assert!(preview("f", &definition(n)).is_none());
        }
        let text = definition(128);
        assert!(preview("g", &text).is_none());
        assert!(preview("f", &text.replace("Ret", "Ret)")).is_none());
        let code = preview("f", &text).unwrap();
        assert!(code.contains("Cons Ret Nil)"));
        let inst = concrete("f", &code, BODY).unwrap();
        assert!(inst.lemma.contains("define pel_f_operand_size = 512;"));
        assert!(inst.proof.contains("pel_f_code = pel_f_operand_code"));
        assert!(concrete("g", &code, BODY).is_none());
        assert!(concrete("f", &code, &BODY.replace("drive", "bad")).is_none());
    }

    #[test]
    fn bounded_canonical_machine_output() {
        let list = code("3");
        let line = format!("print pel_f_code = {list}");
        assert_eq!(instruction_list(&format!("other\n{line}\nfooter"), "f"), Some(list));
        for bad in [
            format!("{line}\n{line}"), format!("{line})"), format!("{line} script"),
            line.replace("pel_f_code", "pel_g_code"), line.replace("Nil", "pelimm1"),
            line.replace("Movz", "Movz;"), line.replace(" 7 ", " ) "),
            line.replace("Nop", &"X".repeat(LIMIT)),
        ] {
            assert!(instruction_list(&bad, "f").is_none());
        }
        for bad in ["(Movz 1 65536)", "(Movz 32 1)", "(Movz 00 1)", "(Movz 0 01)",
                    "(Movz +7 1)", "(Movz 0 -1)", "(Movz 0 1 2)", "(Movk 0 1)"] {
            assert!(operand(bad).is_none(), "{bad}");
        }
        assert_eq!(operand("(Movz 31 65535) Nil)"), Some(("Movz 31", 65535, 65536, " Nil)")));
        assert_eq!(operand("(Movz 0 0) ("), Some(("Movz 0", 0, 65536, " (")));
    }

    #[test]
    fn changing_other_fields_never_makes_a_parameter() {
        let base = code("1");
        for other in [base.clone(), code("2").replace("7", "5"), code("2").replace("Nop", "Ret"),
                      code("2").replace("Movz", "Add"), code("2").replace(") (Cons (Nop) Nil)", ") Nil"),
                      code("2").replace(") (Cons", ")  (Cons"), code("2") + " (Cons (Nop) Nil)"] {
            assert!(Slots::between(&base, &other).is_none(), "{other}");
        }
        let nine = format!("{}Nil{}", "Cons (Movz 7 1) (".repeat(9), ")".repeat(9));
        assert!(Slots::between(&nine, &nine.replace("7 1", "7 2")).is_none());
    }

    #[test]
    fn proof_binds_only_the_changed_operands_and_preserves_the_public_claim() {
        let base = code("1");
        let a = Slots::between(&base, &code("3")).unwrap();
        let b = Slots::between(&base, &code("8")).unwrap();
        assert_eq!(a.positions, [(1, 1)]);
        assert_eq!(a.values[0].after, 3);
        let instance = |s: &Slots| s.generate("f", BODY, Arc::default()).unwrap();
        let first = instance(&a);
        let second = instance(&b);
        assert_eq!(first.lemma, second.lemma);
        assert_ne!(first.proof, second.proof);
        assert!(first.lemma.contains("Movz 7 pelimm1) (Cons (Movz 7 1)"));
        assert!(first.lemma.contains("pel_f_operand_size = 12"));
        assert!(first.lemma.contains("!f q. T (pel_f_operand_code pelimm1) pel_f_operand_size pel_f_code_next"));
        assert!(first.lemma.contains("drive [pel_f_operand_code_def, pel_f_operand_size_def]"));
        assert!(first.proof.starts_with(BODY.lines().next().unwrap()));
        assert!(first.proof.ends_with(BODY.split_once("qed").unwrap().1));
        assert!(first.proof.contains("pel_f_code = pel_f_operand_code 3"));
        let both = instance(&Slots::between(&base, &code("65535").replace("7 1)", "7 0)")).unwrap());
        assert!(both.lemma.contains("pelimm1 < 65536 ==> pelimm2 < 65536 ==>"));
        assert!(both.proof.contains("use pel_f_operand_tri \"65535\" \"0\""));
        for bad in ["", "pelimm1", "pel_f_operand_code", "drive [pel_g"] {
            assert!(a.generate("f", &BODY.replace("drive [pel_f", bad), Arc::default()).is_none());
        }
    }

    #[test]
    fn identical_transitions_use_one_parameter_with_the_smallest_bound() {
        let sample = |x, y, z| format!(
            "Cons (Movz 1 {x}) (Cons (Addi 2 1 {y}) (Cons (Subi 3 2 {z}) (Nil)))"
        );
        let paired = Slots::between(&sample(9, 9, 4), &sample(10, 10, 10)).unwrap();
        assert_eq!(paired.positions, [(1, 1), (2, 1), (3, 3)]);
        let inst = paired.generate("f", BODY, Arc::default()).unwrap();
        assert!(inst.lemma.contains("Movz 1 pelimm1) (Cons (Addi 2 1 pelimm1) (Cons (Subi 3 2 pelimm3)"));
        assert!(inst.lemma.contains("pelimm1 < 4096 ==> pelimm3 < 4096 ==>"));
        assert!(inst.proof.contains("use pel_f_operand_tri \"10\" \"10\""));
        let later = Slots::between(&sample(10, 10, 10), &sample(1, 1, 2)).unwrap();
        assert_eq!(later.generate("f", BODY, Arc::default()).unwrap().lemma, inst.lemma);
        let separate = Slots::between(&sample(1, 1, 2), &sample(2, 3, 4)).unwrap();
        assert_eq!(separate.positions, [(1, 1), (2, 2), (3, 3)]);
        for invalid in ["(Addi 0 1 4096)", "(Subi 8 -1 1)", "(Subi 2 3 4 5)", "(Addi 1 1)", "(Subi 2 32 2)"] {
            assert!(operand(invalid).is_none());
        }
        for invalid in [sample(0, 4096, 1), sample(0, 1, 2).replace("2 1", "2 0"), sample(0, 1, 2).replace("Addi", "Subi")] {
            assert!(Slots::between(&sample(1, 2, 3), &invalid).is_none());
        }
    }

    #[test]
    fn independent_changes_need_a_repeated_shape_before_generalization() {
        let dir = std::env::temp_dir().join(format!("pel-independent-operands-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let mut previous = None;
        let mut step = |a, b, c| {
            let program = format!("Cons (Movz 0 {a}) (Cons (Movz 2 {b}) (Cons (Addi 1 0 {c}) Nil))");
            fs::write(dir.join("f_code.out"), format!("print pel_f_code = {program}\n")).unwrap();
            prepare(&mut previous, "f", &dir, BODY, None)
        };
        assert!(step(1, 2, 3).is_none());
        assert!(step(2, 1, 3).is_none());
        assert!(step(2, 1, 3).is_none());
        let paired = step(4, 5, 3).unwrap();
        assert!(paired.proof.contains("use pel_f_operand_tri \"4\" \"5\""));
        paired.reject();
        assert!(step(6, 7, 3).is_none());
        assert!(step(6, 8, 9).is_none());
        assert!(step(6, 10, 11).is_some());
        assert!(step(12, 10, 11).is_some());
        assert!(step(13, 13, 13).is_none());
        assert!(step(14, 14, 14).is_some());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn rejection_is_scoped_to_the_unit_script_and_positions() {
        let dir = std::env::temp_dir().join(format!("pel-operands-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let mut prior = None;
        let mut step = |unit, body: &str, code| {
            fs::write(dir.join(format!("{unit}_code.out")), format!("print pel_{unit}_code = {code}\n")).unwrap();
            prepare(&mut prior, unit, &dir, body, None)
        };
        assert!(step("f", BODY, code("1")).is_none());
        step("f", BODY, code("2")).unwrap().reject();
        assert!(step("f", BODY, code("2")).is_none());
        assert!(step("f", BODY, code("3")).is_none());
        assert!(step("f", BODY, code("3").replace("7 1)", "7 4)")).is_some());
        let updated = BODY.replace(" T ", " F ");
        assert!(step("f", &updated, code("5")).is_none());
        assert!(step("f", &updated, code("6")).is_some());
        let supplied = dir.join("f_operand.given");
        fs::write(&supplied, "external input").unwrap();
        assert!(step("f", &updated, code("7")).is_none());
        fs::remove_file(supplied).unwrap();
        assert!(step("f", &updated, code("8")).is_some());
        assert!(step("g", &BODY.replace("pel_f", "pel_g"), code("7")).is_none());
        fs::remove_dir_all(dir).unwrap();
    }
}
