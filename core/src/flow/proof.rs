use super::emit::{Code, Segment};
use super::solve::{Known, Solver};
use super::spec::{Proved, FORMAL};
use super::{plain, Claim, End, Fact, Flow, Item, Names, Node, Part, Slot, Term, Unit};
use crate::arm::Insn;
use crate::contract::address;
use crate::model::{Declaration, Size};
use crate::module::rename;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const TRY: &str = "{ assumption | arith | { diffs; arith } | { simp >> { arith | { diffs; arith } | { ifs >> { arith | simp } } } } | close }";

const BITS: &str = r#"
theorem shift_right: !x y. x < WORD ==> y < 64 ==> MOD (atwo 1 9 (MOD x WORD) (MOD y WORD)) WORD = DIV x (pow2 y)
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  have low "MOD y WORD = y" { apply within_word; unfold [WORD_def]; arith }
  have six "MOD y 64 = y" { apply arith_mod "y" "64" "0" "y" >> arith }
  rewrite [small, low]; simp [atwo_def, ashift_def, abits_def, six]
  apply within_word
  have pos "0 < pow2 y" { apply pow2_pos }
  note d div_mod "x" "pow2 y"
  have le "DIV x (pow2 y) <= x" { apply div_le; assumption }
  arith
qed
theorem word_quotient: !a b. 0 < b ==> WDIV a b = DIV a b
proof intro; unfold [WDIV_def]; apply take_no { arith } { rewrite [reflexive] } qed
theorem quotient_bounds: !a b. 0 < b ==> DIV a b <= a /\ b * DIV a b <= a /\ a < b * DIV a b + b
proof intro; note d div_mod "a" "b"; conjs { apply div_le; assumption } { arith } { arith } qed
theorem or_step: !x y. x < 2 ==> y < 2 ==> x <= or_bit x y /\ or_bit x y <= x + y
proof
  intro; unfold [or_bit_def]
  have cx "x = 0 \/ x = 1" { arith }
  have cy "y = 0 \/ y = 1" { arith }
  cases cx { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } } { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } }
qed
theorem xor_step: !x y. x < 2 ==> y < 2 ==> xor_bit x y <= x + y
proof
  intro; unfold [xor_bit_def]
  have cx "x = 0 \/ x = 1" { arith }
  have cy "y = 0 \/ y = 1" { arith }
  cases cx { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } } { cases cy { rewrite [h3, h4]; simp } { rewrite [h3, h4]; simp } }
qed
theorem or_wide: !n a b. a < pow2 n ==> a <= bitw or_bit n a b /\ bitw or_bit n a b <= a + b
proof
  apply num_induct
  { intro; rewrite [bitw_def]; unfold_at h1 [pow2_zero]; conjs >> arith }
  { intro; rewrite [bitw_def]; have two "0 < 2" { arith }
    note da div_mod "a" "2"
    note db div_mod "b" "2"
    have ma "MOD a 2 < 2" { arith }; have mb "MOD b 2 < 2" { arith }
    note s or_step "MOD a 2" "MOD b 2"
    have rest "DIV a 2 <= bitw or_bit n (DIV a 2) (DIV b 2) /\ bitw or_bit n (DIV a 2) (DIV b 2) <= DIV a 2 + DIV b 2"
    { apply h1; unfold_at h2 [pow2_suc]; arith }
    conjs { arith } { arith } }
qed
theorem or_bounds: !a b. a < WORD ==> a <= BOR a b /\ BOR a b <= a + b
proof intro; unfold [BOR_def]; apply or_wide; rewrite [pow2_64]; unfold_at h1 [WORD_def]; assumption qed
theorem xor_wide: !n a b. bitw xor_bit n a b <= a + b
proof
  apply num_induct
  { intro; rewrite [bitw_def]; arith }
  { intro; rewrite [bitw_def]; have two "0 < 2" { arith }
    note da div_mod "a" "2"
    note db div_mod "b" "2"
    have ma "MOD a 2 < 2" { arith }; have mb "MOD b 2 < 2" { arith }
    note s xor_step "MOD a 2" "MOD b 2"
    note rest h1 "DIV a 2" "DIV b 2"
    arith }
qed
theorem xor_bounds: !a b. BXOR a b <= a + b
proof intro; unfold [BXOR_def]; apply xor_wide qed
theorem shift_left: !x y. x < WORD ==> y < 64 ==> MOD (atwo 1 8 (MOD x WORD) (MOD y WORD)) WORD = MOD (x * pow2 y) 18446744073709551616
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  have low "MOD y WORD = y" { apply within_word; unfold [WORD_def]; arith }
  have six "MOD y 64 = y" { apply arith_mod "y" "64" "0" "y" >> arith }
  rewrite [small, low]; simp [atwo_def, ashift_def, abits_def, six, alim_def]
  have inner "MOD (MOD (x * pow2 y) WORD) WORD = MOD (x * pow2 y) WORD" { apply within_word; unfold [WORD_def]; arith }
  rewrite [inner]; rewrite [WORD_def]
qed
theorem power_bounds: !b. b <= 63 ==> pow2 b <= 9223372036854775808
proof intro; note m pow2_mono "b" "63"; have top "pow2 63 = 9223372036854775808" { simp [pow2_num] }; arith qed
"#;

const GAP: &str = r#"
define gap a b = if b <= a then DIFF a b else 0;
theorem gap_less: !a b c d. b < a ==> c + b < a + d ==> gap c d < gap a b
proof
  intro; unfold [gap_def]
  have low "b <= a" { arith }
  have top "(if b <= a then DIFF a b else 0) = DIFF a b" { apply take_yes >> { assumption | simp } }
  rewrite [top]
  have whole "a = b + DIFF a b" { apply diff_spec; assumption }
  cases "d <= c"
  { have less "(if d <= c then DIFF c d else 0) = DIFF c d" { apply take_yes >> { assumption | simp } }
    rewrite [less]
    have part "c = d + DIFF c d" { apply diff_spec; assumption }
    arith }
  { have none "(if d <= c then DIFF c d else 0) = 0" { apply take_no >> { assumption | simp } }
    rewrite [none]; arith }
qed
"#;

fn field_value(a: &str, r: u8, last: u8) -> String {
    if last == 63 {
        format!("(DIV {a} {})", 1u64 << r)
    } else if r == 0 {
        format!("(MOD {a} {})", 1u64 << (last + 1))
    } else {
        format!("(MOD ({a} * {}) 18446744073709551616)", 1u64 << (64 - r))
    }
}

fn place(offset: usize) -> String {
    if offset == 0 {
        "p".into()
    } else {
        format!("(p + {offset})")
    }
}

struct Writer<'a> {
    flow: &'a mut Flow,
    law: &'a Declaration,
    code: &'a Code,
    scope: BTreeMap<usize, Vec<usize>>,
    out: String,
    lemmas: String,
    origins: String,
    count: usize,
    fields: BTreeSet<(u8, u8)>,
    solve: bool,
    jobs: Vec<(Known, Vec<Fact>, Claim)>,
    callees: &'a [Part],
    private: Option<usize>,
}

impl Flow {
    fn rank(&self, h: usize, names: Names) -> String {
        let (high, low) = self.blocks[h].rank.unwrap();
        format!("(gap {} {})", self.show(high, names), self.show(low, names))
    }

    fn scopes(&self, code: &Code) -> BTreeMap<usize, Vec<usize>> {
        if self.rich {
            return self
                .order
                .iter()
                .map(|&k| {
                    let mut used = BTreeSet::new();
                    let mut at = Some(k);
                    while let Some(j) = at {
                        used.extend(self.blocks[j].owned());
                        at = self.blocks[j].above;
                    }
                    (k, used.into_iter().collect())
                })
                .collect();
        }
        let mut out = BTreeMap::<usize, BTreeSet<usize>>::new();
        for (&k, segment) in &code.segments {
            let block = &self.blocks[k];
            let mut used = BTreeSet::new();
            for &x in segment.entry.keys() {
                self.mentions(x, &mut used);
            }
            for claim in block.items.iter().filter_map(Item::claim) {
                used.extend(self.claim_scope(&claim));
            }
            for memory in block.memory.iter().chain(&block.left) {
                self.mentions(*memory, &mut used);
            }
            match &block.end {
                End::Open => {}
                End::Return(_, x) => self.mentions(*x, &mut used),
                End::Branch(fact, _, _) => used.extend(self.scope(*fact)),
                End::Jump(_, args) | End::Call(_, args, _) => {
                    args.iter().for_each(|&x| self.mentions(x, &mut used))
                }
            }
            for &h in &block.loops {
                used.extend(self.blocks[h].owned());
                if let Some((high, low)) = self.blocks[h].rank {
                    self.mentions(high, &mut used);
                    self.mentions(low, &mut used);
                }
            }
            out.insert(k, used);
        }
        loop {
            let mut changed = false;
            for &k in self.order.iter().rev() {
                let mut used = out[&k].clone();
                for to in self.blocks[k].targets().iter().chain(&self.blocks[k].loops) {
                    used.extend(
                        out[to]
                            .iter()
                            .filter(|&&p| *to == k || !self.blocks[*to].owned().any(|q| q == p)),
                    );
                }
                if used != out[&k] {
                    out.insert(k, used);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        out.into_iter()
            .map(|(k, v)| (k, v.into_iter().collect()))
            .collect()
    }

    fn known(&self, k: usize, scope: &[usize]) -> Known {
        let mut out = Known::default();
        let mut push = |claim: Claim| {
            let used = self.claim_scope(&claim);
            let fresh = !used.is_empty() || !self.globals.contains(&claim.goal);
            let visible = used.iter().all(|p| scope.contains(p));
            if fresh && visible && !out.claims.contains(&claim) {
                out.claims.push(claim);
            }
        };
        for fact in self.facts_before(k) {
            push(fact.into());
        }
        let mut chain = Vec::new();
        let mut at = Some(k);
        while let Some(j) = at {
            chain.push(j);
            at = self.blocks[j].above;
        }
        for &j in chain.iter().rev() {
            let block = &self.blocks[j];
            for (_, claim) in block.stated.iter().filter(|c| !c.1.is_plain()) {
                push(claim.clone());
            }
            if j != k {
                for item in block.items.iter().filter(|i| i.fact().is_none()) {
                    item.claim().into_iter().for_each(&mut push);
                }
            }
        }
        if self.rich {
            out.cases = chain
                .iter()
                .rev()
                .map(|&j| self.blocks[j].cases.clone())
                .filter(|c| !c.is_empty())
                .collect();
        }
        out
    }
}

pub(super) fn unit(parts: &mut [Part], solve: bool) -> Result<Unit, String> {
    let mut out = String::new();
    image(&mut out, parts);
    if parts.iter().any(|p| p.flow.bitwise()) {
        out.push_str(BITS);
    }
    let ranked = |p: &Part| p.flow.blocks.iter().any(|b| b.rank.is_some());
    if parts.iter().any(ranked) {
        out.push_str(GAP);
    }
    let last = parts.len() - 1;
    if parts[last].law.library.definitions.is_empty() {
        out.push_str(&parts[last].flow.library());
    }
    out.push_str(&parts[last].flow.rules());
    let mut origins = String::new();
    let mut count = 0;
    let mut fields = BTreeSet::new();
    for turn in 0..=parts.len() {
        let index = turn.checked_sub(1).unwrap_or(last);
        let (before, rest) = parts.split_at_mut(index);
        let Part { flow, law, code } = &mut rest[0];
        let scope = flow.scopes(code);
        let mut w = Writer {
            flow,
            law,
            code,
            solve,
            jobs: Vec::new(),
            scope,
            out: String::new(),
            lemmas: String::new(),
            origins: std::mem::take(&mut origins),
            count,
            fields: std::mem::take(&mut fields),
            callees: before,
            private: (index < last).then_some(index + 1),
        };
        if turn == 0 {
            w.lemmas();
        } else {
            if let Some(tag) = w.private {
                w.contract(tag);
            }
            w.states();
            for k in w.sequence() {
                w.block(k)?;
                if w.flow.blocks[k].rank.is_some() {
                    w.repeat(k);
                }
            }
            w.close();
        }
        w.expand();
        out.push_str(&match w.private {
            Some(tag) => w.tagged(tag),
            None => std::mem::take(&mut w.out),
        });
        origins = w.origins;
        count = w.count;
        fields = w.fields;
    }
    let law = &parts[last].law;
    let list = parts.iter().rev().flat_map(Part::list).collect::<Vec<_>>();
    Ok(Unit {
        image: crate::arm::bytes(&list),
        listing: list.iter().map(|i| i.term() + "\n").collect(),
        reference: format!(
            "{}define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};\n\ndefine agreed (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};\ndefine expected (r:num -> num) (h:num -> num) t = promises 16 agreed r h t;\ndefine request image = conforms admitted expected image;\n",
            law.library.definitions,
            law.admitted(),
            law.clauses().join(" /\\ ")
        ),
        demands: format!(
            "define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};\ndefine possible = ?r h. admitted (\\i. T) (\\i. T) r h;\ndefine guaranteed image = certified 16 admitted expected laws image;\ndefine offered = !image. request image ==> guaranteed image;\ndefine safe_steps = possible;\ndefine definition_ok = safe_steps /\\ offered;\n",
            law.clauses().join(" /\\ ")
        ),
        source: law.witness("inhabited", "possible", "admitted")?
            + r#"
theorem same: !r h answer after. laws r h answer after = agreed r h answer after
proof intro; rewrite [laws_def, agreed_def, reflexive] qed

theorem public_valid: offered
proof
  unfold [offered_def, guaranteed_def, request_def]; intro
  apply certify { intro; unfold [entails_def, expected_def, promises_def]; intro; exists "v"; exists "m"; split { assumption } { rewrite [same]; assumption } } { assumption }
qed

theorem source_valid: definition_ok
proof simp [definition_ok_def, safe_steps_def, inhabited, public_valid] qed
"#,
        candidate: out,
        origins,
    })
}

impl Part {
    fn list(&self) -> impl Iterator<Item = Insn> + '_ {
        let segments = self.flow.order.iter().map(|k| &self.code.segments[k]);
        segments.flat_map(|segment| segment.code.iter().copied())
    }

    fn kept(&self) -> impl Iterator<Item = u8> + '_ {
        (0..16).filter(|r| !self.code.touched.contains(r))
    }
}

fn image(out: &mut String, parts: &[Part]) {
    let list = parts.iter().rev().flat_map(Part::list).collect::<Vec<_>>();
    let n = parts[0].code.size;
    let mut term = "Nil".to_string();
    for i in list.iter().rev() {
        let op = i.term();
        term = if matches!(i, Insn::Ret) {
            format!("Cons {op} ({term})")
        } else {
            format!("Cons ({op}) ({term})")
        };
    }
    writeln!(
            out,
            r#"define code_image = {term};
compute body = assemble code_image [code_image_def, split_word_def];

theorem decode_image: !mem p.
  aligned p /\ loaded body mem p ==> installed code_image (fetch mem) p
proof
  unfold [body_def, code_image_def]
  repeat {{ apply load_word {{ compute [decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem install_image: !mem p.
  aligned p ==> loaded body mem p ==> p + {n} < WORD ==>
  installed code_image (within p (p + {n}) (fetch mem)) p
proof
  intro
  have len "size code_image = {n}" {{ simp [code_image_def, size_def] }}
  apply installed_within {{ apply decode_image >> assumption }} {{ arith }} {{ rewrite [len]; arith }}
qed
"#
        )
        .unwrap();
    let mut names = Vec::new();
    let mut pieces = Vec::new();
    for (index, part) in parts.iter().enumerate().rev() {
        for &k in &part.flow.order {
            let name = match index + 1 == parts.len() {
                true => k.to_string(),
                false => format!("{}_{k}", index + 1),
            };
            pieces.push((name, &part.code.segments[&k]));
        }
    }
    for (k, segment) in pieces {
        let mut parts = segment
            .code
            .iter()
            .enumerate()
            .map(|(i, op)| format!("f {} = {}", place(segment.offset + 4 * i), op.term()))
            .collect::<Vec<_>>();
        if parts.is_empty() {
            parts.push("T".into());
        }
        writeln!(
            out,
            "define part{k} (f:num -> instr) p = {};",
            parts.join(" /\\ ")
        )
        .unwrap();
        names.push(k);
    }
    let whole = names
        .iter()
        .map(|k| format!("part{k} f p"))
        .collect::<Vec<_>>()
        .join(" /\\ ");
    let defs = names
        .iter()
        .map(|k| format!("part{k}_def"))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        out,
        r#"define whole (f:num -> instr) p = {whole};

theorem separate_parts: !f p. installed code_image f p ==> whole f p
proof
  intro; unfold_at h1 [code_image_def, installed_def, add_assoc]
  unfold [whole_def, {defs}]; conjs >> {{ assumption | simp }}
qed
"#
    )
    .unwrap();
    for k in names {
        writeln!(
                out,
                "theorem pick{k}: !f p. whole f p ==> part{k} f p\nproof intro; unfold_at h1 [whole_def]; assumption qed"
            )
            .unwrap();
    }
}

impl Writer<'_> {
    fn line(&mut self, text: impl AsRef<str>) {
        self.out.push_str("  ");
        self.out.push_str(text.as_ref());
        self.out.push('\n');
    }

    fn states(&mut self) {
        for k in self.flow.order.clone() {
            let segment = &self.code.segments[&k];
            let vars = self.vars(k, &plain);
            let mut facts = Vec::new();
            for (&x, &r) in &segment.entry {
                facts.push(format!("u {r} = {}", self.flow.show(x, &plain)));
            }
            facts.extend(self.kept().iter().map(|r| format!("u {r} = r {r}")));
            facts.push(format!("({})", self.saved()));
            let at = place(segment.offset);
            let memory = self.memory(self.flow.blocks[k].memory, &plain);
            writeln!(
                self.out,
                r#"
define at{k} p (r:num -> num) (h:num -> num){vars} s =
  ?u z c nf vf. s = Mach u z c {at} {memory} nf vf /\ {};
theorem arrive{k}: !p r h{vars} u z c nf vf. {} ==> at{k} p r h{vars} (Mach u z c {at} {memory} nf vf)
proof
  intro; unfold [at{k}_def]; exists "u"; exists "z"; exists "c"; exists "nf"; exists "vf"
  conjs >> {{ assumption | simp }}
qed"#,
                facts.join(" /\\ "),
                facts.join(" ==> "),
            )
            .unwrap();
        }
    }

    fn tagged(&self, tag: usize) -> String {
        let mut names = HashMap::new();
        for k in 0..self.flow.blocks.len() {
            for stem in ["at", "arrive", "go", "step", "cross", "part", "pick"] {
                names.insert(format!("{stem}{k}"), format!("{stem}{tag}_{k}"));
            }
        }
        let names = names.iter().map(|(a, b)| (a.as_str(), b.clone())).collect();
        rename(&names, &self.out)
    }

    fn kept(&self) -> Vec<u8> {
        let private = self.private.is_some();
        let all = (0..16).filter(|r| private && !self.code.touched.contains(r));
        all.collect()
    }

    fn saved(&self) -> String {
        let link = if self.code.linked {
            "~(j = 30) ==> "
        } else {
            ""
        };
        format!("!j. 16 <= j ==> {link}u j = r j")
    }

    fn admitted(&self) -> String {
        match self.private {
            Some(tag) => format!("need{tag}"),
            None => "admitted".into(),
        }
    }

    fn goal(&self) -> String {
        match self.private {
            Some(tag) => format!("(done{tag} r h)"),
            None => "(expected r h)".into(),
        }
    }

    fn vars(&self, k: usize, names: Names) -> String {
        self.scope[&k]
            .iter()
            .map(|&p| format!(" {}", names(Slot::Param(p))))
            .collect()
    }

    fn sequence(&self) -> Vec<usize> {
        fn visit(flow: &Flow, k: usize, seen: &mut BTreeSet<usize>, out: &mut Vec<usize>) {
            if !seen.insert(k) {
                return;
            }
            for to in flow.blocks[k].targets() {
                visit(flow, to, seen, out);
            }
            out.push(k);
        }
        let mut out = Vec::new();
        visit(
            self.flow,
            self.flow.order[0],
            &mut BTreeSet::new(),
            &mut out,
        );
        out
    }

    fn memory(&self, x: Option<Term>, names: Names) -> String {
        x.map_or_else(|| "h".into(), |x| self.flow.show(x, names))
    }

    fn mask(&self) -> String {
        self.law.signature.write_set().unwrap_or_default()
    }

    fn known(&self, k: usize) -> Known {
        let mut known = self.flow.known(k, &self.scope[&k]);
        known.mask = self.mask();
        known.live = self.flow.blocks[k]
            .memory
            .into_iter()
            .filter(|&m| self.flow.node(m) != Node::Memory)
            .collect();
        known.fixed = self
            .law
            .signature
            .buffers
            .iter()
            .filter(|b| !self.law.signature.writes(b.region))
            .map(|b| (b.region, self.law.signature.excludes(b.region)))
            .collect();
        known
    }

    fn renaming<'b>(&'b self, h: usize, letter: char) -> impl Fn(Slot) -> String + 'b {
        move |slot| match slot {
            Slot::Param(p) if self.flow.blocks[h].owned().any(|q| q == p) => {
                format!("{letter}{p}")
            }
            slot => plain(slot),
        }
    }

    fn own(&self, h: usize, names: Names) -> String {
        self.flow.blocks[h]
            .owned()
            .map(|p| names(Slot::Param(p)) + " ")
            .collect()
    }

    fn again(&self, h: usize, letter: char, state: &str, limit: Option<&str>) -> String {
        let names = self.renaming(h, letter);
        let mut terms = Vec::new();
        match limit {
            Some(limit) => terms.push(format!("{} = {limit}", self.flow.rank(h, &names))),
            None => terms.push(format!(
                "{} < {}",
                self.flow.rank(h, &names),
                self.flow.rank(h, &plain)
            )),
        }
        terms.extend(self.known(h).texts(self.flow, &names));
        terms.push(format!("at{h} p r h{} {state}", self.vars(h, &names)));
        format!(
            "!{}{state}. {} ==> returns f R W {state} {}",
            self.own(h, &names),
            terms.join(" ==> "),
            self.goal()
        )
    }

    fn premises(&self, k: usize, inside: bool) -> Vec<String> {
        let mut out = vec![
            format!("{} R W r h", self.admitted()),
            "whole f p".into(),
            format!("p + {} < WORD", self.code.size),
        ];
        out.extend(self.known(k).texts(self.flow, &plain));
        out.push(format!("at{k} p r h{} s", self.vars(k, &plain)));
        for &h in &self.flow.blocks[k].loops {
            if h != k || inside {
                out.push(format!("({})", self.again(h, 'y', "q", None)));
            }
        }
        out
    }

    fn applied(&mut self, index: usize, list: usize, j: usize) -> String {
        let lemma = self.flow.lemmas[index].clone();
        let words = self.flow.words(list, &plain);
        let given = words
            .iter()
            .map(|w| format!(" \"{w}\""))
            .collect::<String>();
        let names = |slot: Slot| match slot {
            Slot::Arg(k) if k >= FORMAL => words[k - FORMAL].clone(),
            slot => plain(slot),
        };
        let raw = self.flow.announce(&lemma.ensures[j], &names);
        let close = format!(" {TRY}").repeat(lemma.requires.len());
        let rule = format!("apply {}_{j} \"h\"{given}{close}", lemma.name);
        format!("have raw \"{raw}\" {{ {rule} }}; {{ {TRY} | {{ simp [add_assoc] >> {TRY} }} }}")
    }

    fn lemmas(&mut self) {
        for index in 0..self.flow.lemmas.len() {
            let lemma = self.flow.lemmas[index].clone();
            for j in 0..lemma.ensures.len() {
                self.lemma(index, &lemma, j);
            }
        }
    }

    fn statement(&self, lemma: &Proved, j: usize) -> String {
        let mut parts = lemma
            .requires
            .iter()
            .map(|c| self.flow.announce(c, &plain))
            .collect::<Vec<_>>();
        parts.push(self.flow.announce(&lemma.ensures[j], &plain));
        parts.join(" ==> ")
    }

    fn lemma(&mut self, index: usize, lemma: &Proved, j: usize) {
        let n = self.count;
        self.count += 1;
        let Proved { name, words, .. } = lemma;
        let all = (0..*words).map(|w| format!(" a{w}")).collect::<String>();
        let text = self.statement(lemma, j);
        writeln!(
            self.origins,
            "{n}\t{}\tLemma\t{}",
            lemma.line,
            self.flow.announce(&lemma.ensures[j], &plain)
        )
        .unwrap();
        let quote = |w: usize| format!(" \"a{w}\"");
        let Some(word) = lemma.induction else {
            let given = (0..*words).map(quote).collect::<String>();
            let script = self.situation(index, lemma, j, None, false);
            writeln!(self.out, "theorem checked_{n}: !(h:num -> num){all}. {text}\nproof\n  intro\n{script}qed\ntheorem {name}_{j}: !(h:num -> num){all}. {text}\nproof intro; apply checked_{n} \"h\"{given} >> assumption qed").unwrap();
            return;
        };
        let others = (0..*words)
            .filter(|w| *w != word)
            .map(|w| format!(" a{w}"))
            .collect::<String>();
        let given = (0..*words)
            .filter(|w| *w != word)
            .map(quote)
            .collect::<String>();
        let zero = self.flow.constant(0);
        let one = self.flow.constant(1);
        let before = self.flow.term(Node::Arg(FORMAL + word));
        let next = self.flow.term(Node::Add(before, one));
        let first = self.situation(index, lemma, j, Some((word, zero)), false);
        let step = self.situation(index, lemma, j, Some((word, next)), true);
        let swap = |value: &str| {
            let bindings = HashMap::from([(format!("a{word}"), value.to_string())]);
            let bindings = bindings
                .iter()
                .map(|(k, v)| (k.as_str(), v.clone()))
                .collect();
            rename(&bindings, &text)
        };
        writeln!(
            self.out,
            "theorem checked_{n}: !(h:num -> num){others}. !a{word}. {text}\nproof\n  {}\n  have zero \"{}\"\n  {{ intro\n{first}  }}\n  have step \"!a{word}. ({text}) ==> ({})\"\n  {{ intro\n{step}  }}\n  apply count_up >> assumption\nqed\ntheorem {name}_{j}: !(h:num -> num){all}. {text}\nproof intro; apply checked_{n} \"h\"{given} \"a{word}\" >> assumption qed",
            "intro1; ".repeat(*words).trim_end(),
            swap("0"),
            swap(&format!("(a{word} + 1)")),
        )
        .unwrap();
    }

    fn situation(
        &mut self,
        index: usize,
        lemma: &Proved,
        j: usize,
        descent: Option<(usize, Term)>,
        step: bool,
    ) -> String {
        let _ = index;
        let same = self.flow.identity(&lemma.kinds);
        let mut known = Known::default();
        let mut out = String::new();
        for claim in &lemma.requires {
            let claim = self.flow.rebase_claim(claim, same, descent);
            let text = self.flow.announce(&claim, &plain);
            writeln!(out, "    have given \"{text}\" {TRY}").unwrap();
            known.claims.push(claim);
        }
        if step {
            let past = self.statement(lemma, j);
            writeln!(out, "    have past \"{past}\" {{ assumption }}").unwrap();
            let mut claim = lemma.ensures[j].clone();
            let mut guards = Vec::new();
            for need in &lemma.requires {
                if need.is_plain() {
                    guards.push(need.goal);
                    continue;
                }
                let text = self.flow.announce(need, &plain);
                let script = self
                    .search(&known, &[], need)
                    .unwrap_or_else(|| format!("  {TRY}\n"));
                writeln!(
                    out,
                    "    have prior \"{text}\"\n    {{ intro\n{script}    }}"
                )
                .unwrap();
            }
            guards.append(&mut claim.guards);
            claim.guards = guards;
            let text = self.flow.announce(&claim, &plain);
            writeln!(
                out,
                "    have before \"{text}\" {{ assumption | {{ intro; apply past >> {TRY} }} | {{ apply past >> {TRY} }} }}"
            )
            .unwrap();
            known.claims.push(claim);
        }
        for &(callee, list) in &lemma.calls {
            let list = self.flow.rebase_list(list, same, descent);
            let called = self.flow.lemmas[callee].clone();
            for claim in &called.requires {
                let claim = self.flow.rebase_claim(claim, list, None);
                let text = self.flow.announce(&claim, &plain);
                let script = self
                    .search(&known, &[], &claim)
                    .unwrap_or_else(|| format!("  {TRY}\n"));
                writeln!(out, "    have given \"{text}\"\n    {{\n{script}    }}").unwrap();
                known.claims.push(claim);
            }
            for (i, claim) in called.ensures.iter().enumerate() {
                let claim = self.flow.rebase_claim(claim, list, None);
                let text = self.flow.announce(&claim, &plain);
                let proof = self.applied(callee, list, i);
                writeln!(out, "    have learned \"{text}\" {{ {proof} }}").unwrap();
                known.claims.push(claim);
            }
        }
        let goal = self.flow.rebase_claim(&lemma.ensures[j], same, descent);
        let text = self.flow.announce(&goal, &plain);
        let script = self
            .search(&known, &[], &goal)
            .unwrap_or_else(|| format!("  {TRY}\n"));
        let open = if goal.is_plain() { "" } else { "  intro\n" };
        writeln!(
            out,
            "    have done \"{text}\"\n    {{\n{open}{script}    }}\n    {{ {TRY} | {{ simp [add_assoc] >> {TRY} }} }}"
        )
        .unwrap();
        out
    }

    fn search(&mut self, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        if !self.solve {
            return None;
        }
        self.jobs.push((known.clone(), base.to_vec(), goal.clone()));
        Some(format!("\0{}\n", self.jobs.len() - 1))
    }

    fn solved(&self) -> Vec<Option<String>> {
        let jobs = &self.jobs;
        let next = AtomicUsize::new(0);
        let answers = jobs.iter().map(|_| Mutex::new(None)).collect::<Vec<_>>();
        let workers = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(jobs.len().div_ceil(16))
            .min(6);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let flow = self.flow.clone();
                let (next, answers) = (&next, &answers);
                scope.spawn(move || loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    let Some((known, base, goal)) = jobs.get(at) else {
                        break;
                    };
                    let found = Solver::new(&mut flow.clone()).prove(known, base, goal);
                    *answers[at].lock().expect("solver") = found;
                });
            }
        });
        answers
            .into_iter()
            .map(|a| a.into_inner().expect("solver"))
            .collect()
    }

    fn expand(&mut self) {
        let answers = self.solved();
        let mut pieces = self.out.split('\0');
        let mut out = pieces.next().unwrap_or_default().to_string();
        for piece in pieces {
            let (at, rest) = piece.split_once('\n').expect("proof job");
            match &answers[at.parse::<usize>().expect("proof job")] {
                Some(script) => out.push_str(script),
                None => writeln!(out, "  {TRY}").unwrap(),
            }
            out.push_str(rest);
        }
        self.out = out;
    }

    fn check(
        &mut self,
        line: usize,
        why: String,
        known: &Known,
        goal: &str,
        claim: Option<&Claim>,
    ) -> (usize, String) {
        let n = self.count;
        self.count += 1;
        writeln!(self.origins, "{n}\t{line}\t{why}\t{goal}").unwrap();
        let mut premises = self.law.domain();
        premises.extend(self.law.requires.iter().map(|&t| self.law.predicate(t)));
        premises.extend(known.texts(self.flow, &plain));
        let mut seen = BTreeSet::new();
        premises.retain(|p| seen.insert(p.clone()));
        let vars = (0..self.flow.params)
            .map(|p| plain(Slot::Param(p)))
            .filter(|v| {
                let whole = |text: &str| {
                    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .any(|w| w == v)
                };
                whole(goal) || premises.iter().any(|p| whole(p))
            })
            .collect::<Vec<_>>();
        let given = vars.iter().map(|v| format!(" \"{v}\"")).collect::<String>();
        let heaps = self.heaps();
        let vars = vars
            .iter()
            .map(|v| match heaps.contains(v) {
                true => format!(" ({v}:num -> num)"),
                false => format!(" {v}"),
            })
            .collect::<String>();
        let mut script = format!("  {TRY}\n");
        if self.flow.rich || self.flow.bitwise() {
            if let Some(claim) = claim {
                let globals = self.flow.globals.clone();
                if let Some(found) = self.search(known, &globals, claim) {
                    script = found;
                }
            }
        }
        writeln!(
            self.lemmas,
            r#"
theorem checked_{n}: !(r:num -> num) (h:num -> num){vars}. {} ==> {goal}
proof
  intro
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
{script}qed"#,
            premises.join(" ==> ")
        )
        .unwrap();
        (
            n,
            format!("apply checked_{n} \"r\" \"h\"{given} >> assumption"),
        )
    }

    fn repeat(&mut self, h: usize) {
        let vars = self.vars(h, &plain);
        let premises = self.premises(h, false);
        let all = self.again(h, 'w', "t", Some("n"));
        let names = self.renaming(h, 'w');
        let fresh = self.renaming(h, 'y');
        let known = self.known(h).texts(self.flow, &plain).len();
        let recall = self.again(h, 'w', "t", Some("m"));
        let outer = self.flow.blocks[h].loops.len() - 1;
        let params = self.flow.blocks[h].owned().collect::<Vec<_>>();
        let quoted = |names: Names| {
            params
                .iter()
                .map(|&p| format!("\"{}\" ", names(Slot::Param(p))))
                .collect::<String>()
        };
        let every = self.scope[&h]
            .iter()
            .map(|&p| format!("\"{}\" ", names(Slot::Param(p))))
            .collect::<String>();
        let text = format!(
            r#"
theorem go{h}: !f R W r h p{vars} s. {} ==> returns f R W s {}
proof
  intro
  have every "!n. {all}"
  {{ apply wf_induct; intro
    apply step{h} "f" "R" "W" "r" "h" "p" {every}"t" {{ assumption }} {{ assumption }} {{ assumption }}{} {{ assumption }}{}
    {{ intro
      have smaller "!m. m < n ==> ({})" {{ assumption }}
      have less "{} < n" {{ arith }}
      note next smaller "{}"
      apply next {}"q" >> {{ arith | simp | assumption }} }} }}
  apply every "{}" {}"s" {{ simp }}{} {{ assumption }}
qed"#,
            premises.join(" ==> "),
            self.goal(),
            " { assumption }".repeat(known),
            " { assumption }".repeat(outer),
            recall,
            self.flow.rank(h, &fresh),
            self.flow.rank(h, &fresh),
            quoted(&fresh),
            self.flow.rank(h, &plain),
            quoted(&plain),
            " { assumption }".repeat(known),
        );
        drop(names);
        drop(fresh);
        self.out.push_str(&text);
        self.out.push('\n');
    }

    fn block(&mut self, k: usize) -> Result<(), String> {
        let vars = self.vars(k, &plain);
        let header = self.flow.blocks[k].rank.is_some();
        let name = if header { "step" } else { "go" };
        let premises = self.premises(k, true).join(" ==> ");
        let mut facts = self.known(k);
        let body = std::mem::take(&mut self.out);
        let mut start = Vec::new();
        if matches!(self.flow.blocks[k].end, End::Call(..)) {
            for b in &self.law.signature.buffers {
                let (base, len) = (b.region.0, b.region.length());
                start.push(format!("have room \"r {base} + r {len} < WORD\" {{ apply span_end \"r {base}\" \"r {len}\" \"h\"; assumption }}"));
            }
        }
        for item in self.flow.blocks[k].items.clone() {
            let Some(claim) = item.claim() else {
                if let Item::Write(x) = item {
                    start.extend(self.wrote(x)?);
                    facts.live.push(x);
                }
                continue;
            };
            let text = self.flow.announce(&claim, &plain);
            match item {
                Item::Need(line, why, _) => {
                    let (n, proof) =
                        self.check(line, format!("{why:?}"), &facts, &text, Some(&claim));
                    start.push(format!("have need{n} \"{text}\" {{ {proof} }}"));
                }
                Item::Learned(_, index, list, j) => {
                    let own = self.flow.lemmas[index].ensures[j].bound.is_none();
                    let mut proof = self.applied(index, list, j);
                    if own && claim.bound.is_some() {
                        proof = format!("intro; {proof}");
                    }
                    start.push(format!("have learned \"{text}\" {{ {proof} }}"));
                }
                Item::Typed(x, fact) if !matches!(self.flow.node(x), Node::Load(..)) => {
                    let found = self.flow.axioms(x).into_iter().find(|a| a.fact == fact);
                    let proof = match found {
                        Some(axiom) => axiom.proof,
                        None => {
                            let Node::Mod(a, b) = self.flow.node(x) else {
                                return Err("missing arithmetic fact".into());
                            };
                            let (a, b) = (self.flow.show(a, &plain), self.flow.show(b, &plain));
                            format!("have positive \"0 < {b}\" {{ assumption | arith }}; note parts div_mod \"{a}\" \"{b}\"; apply arith_diff; arith")
                        }
                    };
                    start.push(format!("have typed \"{text}\" {{ {proof} }}"));
                }
                Item::Typed(x, _) => {
                    let Node::Load(memory, region, index, size) = self.flow.node(x) else {
                        return Err("missing typed read".into());
                    };
                    let (base, len) = (region.0, region.length());
                    let index = self.flow.show(index, &plain);
                    let limit = size.limit();
                    let memory = self.flow.show(memory, &plain);
                    let mask = self.mask();
                    if memory != "h" {
                        start.push(format!("have span \"ordinary (r {base}) (r {len}) {memory}\" {{ apply live_span \"{mask}\" \"r {base}\" \"r {len}\" \"h\" >> assumption }}"));
                    }
                    if size == Size::Byte {
                        start.push(format!("have typed \"{memory} (r {base} + {index}) < 256\" {{ apply typed_at \"r {base}\" \"r {len}\" >> {TRY} }}"));
                    } else {
                        start.push(format!("have typed \"load {} {memory} (r {base} + {index}) < {limit}\" {{ apply read_bound \"r {base}\" \"r {len}\" >> {{ assumption | arith | {{ rewrite [read_limits]; simp }} }} }}", size.bytes()));
                    }
                    if index == "0" {
                        start.push("unfold_at typed [add_zero]".into());
                    }
                    start.push(format!("have typed \"{text}\" {{ arith }}"));
                }
                Item::Write(_) => {}
            }
            facts.claims.push(claim);
        }
        let segment = &self.code.segments[&k];
        let at = place(segment.offset);
        self.line("have maxword \"WORD = 18446744073709551616\" { simp [WORD_def] }\n  have allowed \"ADMITTED R W r h\" { assumption }\n  unfold_at allowed [ADMITTED_def]".replace("ADMITTED", &self.admitted()));
        for text in start {
            self.line(text);
        }
        if !segment.code.is_empty() {
            self.line(format!("have mine \"part{k} f p\" {{ apply pick{k}; assumption }}\n  unfold_at mine [part{k}_def]"));
        }
        let memory = self.memory(self.flow.blocks[k].memory, &plain);
        self.line(format!(
            "have here \"at{k} p r h{vars} s\" {{ assumption }}\n  unfold_at here [at{k}_def]\n  have shape \"s = Mach u z c {at} {memory} nf vf\" {{ assumption }}\n  have saved \"{}\" {{ assumption }}",
            self.saved()
        ));
        for r in self.kept() {
            self.line(format!("have k{r} \"u {r} = r {r}\" {{ assumption }}"));
        }
        let mut machine = Simulation::new(self.flow, segment, memory);
        for (r, text) in machine.regs.iter().enumerate() {
            if machine.entry[r] {
                let text = format!("have g{r} \"u {r} = {text}\" {{ assumption }}");
                self.out.push_str(&format!("  {text}\n"));
            }
        }
        self.line("rewrite [shape]");
        let to = self.flow.blocks[k].targets().first().copied().unwrap_or(k);
        self.run(k, &mut machine, 0, to, &facts)?;
        self.line("qed");
        let proof = std::mem::replace(&mut self.out, body);
        self.out.push_str(&std::mem::take(&mut self.lemmas));
        let goal = self.goal();
        writeln!(
            self.out,
            "\ntheorem {name}{k}: !f R W r h p{vars} s. {premises} ==> returns f R W s {goal}\nproof\n  intro\n{proof}"
        )
        .unwrap();
        Ok(())
    }

    fn run(
        &mut self,
        k: usize,
        m: &mut Simulation,
        mut i: usize,
        to: usize,
        facts: &Known,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let offset = segment.offset;
        let code = segment.code.clone();
        while let Some(&op) = code.get(i) {
            let at = offset + 4 * i;
            match op {
                Insn::Bhs(_) | Insn::Blo(_) | Insn::Bne(_) | Insn::Beq(_) => {
                    return self.fork(k, m, i, op, facts);
                }
                Insn::Jump(d) => {
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    self.advance(at, at + d as usize, "", m);
                    return self.arrive(k, m, to);
                }
                Insn::Back(d) => {
                    let start = at - d as usize;
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    let back = 0u64.wrapping_sub(u64::from(d));
                    self.line(format!(
                        "have back \"WADD {} {back} = {}\" {{ apply pc_back >> arith }}\n  rewrite [go_def, back]",
                        place(at),
                        place(start)
                    ));
                    return self.arrive(k, m, to);
                }
                Insn::Call(off) => {
                    let (far, near) = (at + off as usize, at + 4);
                    self.line(format!("apply enter \"{}\" {{ assumption }}\n  have pc{at} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  have far{at} \"WADD {} {off} = {}\" {{ apply wadd_small >> arith }}\n  rewrite [go_def, ago_def, pc{at}, far{at}]", op.term(), place(at), place(near), place(at), place(far)));
                    return self.cross(k, m, facts, far, near);
                }
                Insn::Ret => {
                    if !self.code.linked {
                        self.line("have link \"u 30 = r 30\" { apply saved; arith }");
                    }
                    self.line("apply enter \"Ret\" { assumption }");
                    let rules = m.rules();
                    let link = if self.code.linked { "" } else { ", link" };
                    self.line(format!("rewrite [go_def, select_yes, select_no, reflexive, UPDATE_def{link}{rules}]\n  apply leave"));
                    return self.finish(k, m, facts);
                }
                Insn::Cmp(n, r) => {
                    m.flags = Some((m.read(n), m.read(r)));
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    self.advance(at, at + 4, "", m);
                }
                _ => self.step(m, i, at, op)?,
            }
            i += 1;
        }
        self.arrive(k, m, to)
    }

    fn advance(&mut self, at: usize, to: usize, extra: &str, m: &Simulation) {
        let rules = m.rules();
        self.line(format!(
            "have pc{at} \"WADD {} {} = {}\" {{ apply wadd_small >> arith }}\n  rewrite [go_def, select_yes, select_no, reflexive, UPDATE_def, pc{at}{extra}{rules}]",
            place(at),
            to - at,
            place(to)
        ));
    }

    fn step(&mut self, m: &mut Simulation, i: usize, at: usize, op: Insn) -> Result<(), String> {
        let mut extra = String::new();
        let (d, value) = match op {
            Insn::Movz(d, n) => (d, n.to_string()),
            Insn::Mov(d, n) => (d, m.read(n)),
            Insn::Movk(d, lane, v) => {
                let x = m
                    .read(d)
                    .parse::<u64>()
                    .map_err(|_| "expected a constant before a wide move")?;
                let shift = 16 * lane;
                let y = (x & !(0xffffu64 << shift)) | (u64::from(v) << shift);
                self.line(format!("have literal{i} \"MOD (ains (MOD {x} WORD) {shift} 16 {v}) WORD = {y}\" {{ simp [ains_def, afield_def, WORD_def, pow2_num] }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, literal{i}");
                (d, y.to_string())
            }
            Insn::Add(d, n, _) | Insn::Addi(d, n, _) => {
                let a = m.read(n);
                let b = match op {
                    Insn::Add(_, _, r) => m.read(r),
                    Insn::Addi(_, _, c) => c.to_string(),
                    _ => unreachable!(),
                };
                let sum = format!("({a} + {b})");
                self.line(format!(
                    "have sum{i} \"WADD {a} {b} = {sum}\" {{ apply wadd_small >> {TRY} }}"
                ));
                extra = format!(", sum{i}");
                (d, sum)
            }
            Insn::Sub(d, n, _) | Insn::Subi(d, n, _) => {
                let a = m.read(n);
                let b = match op {
                    Insn::Sub(_, _, r) => m.read(r),
                    Insn::Subi(_, _, c) => c.to_string(),
                    _ => unreachable!(),
                };
                let rest = format!("(DIFF {a} {b})");
                self.line(format!(
                    "have rest{i} \"WSUB {a} {b} = {rest}\" {{ apply checked_sub >> {TRY} }}"
                ));
                extra = format!(", rest{i}");
                (d, rest)
            }
            Insn::Mul(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                let product = format!("({a} * {b})");
                self.line(format!(
                    "have product{i} \"WMUL {a} {b} = {product}\" {{ apply wmul_small >> {TRY} }}"
                ));
                extra = format!(", product{i}");
                (d, product)
            }
            Insn::Div(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                let value = format!("(DIV {a} {b})");
                self.line(format!(
                    "have quotient{i} \"WDIV {a} {b} = {value}\" {{ apply word_quotient >> {TRY} }}"
                ));
                extra = format!(", quotient{i}");
                (d, value)
            }
            Insn::And(d, n, r) => (d, format!("(BAND {} {})", m.read(n), m.read(r))),
            Insn::Or(d, n, r) => (d, format!("(BOR {} {})", m.read(n), m.read(r))),
            Insn::Xor(d, n, r) => (d, format!("(BXOR {} {})", m.read(n), m.read(r))),
            Insn::Lsrv(d, n, r) | Insn::Lslv(d, n, r) => {
                let (a, b) = (m.read(n), m.read(r));
                let right = matches!(op, Insn::Lsrv(..));
                let (value, rule, code) = if right {
                    (format!("(DIV {a} (pow2 {b}))"), "shift_right", 9)
                } else {
                    let value = format!("(MOD ({a} * (pow2 {b})) 18446744073709551616)");
                    (value, "shift_left", 8)
                };
                self.line(format!("have shift{i} \"MOD (atwo 1 {code} (MOD {a} WORD) (MOD {b} WORD)) WORD = {value}\" {{ apply {rule} >> {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, shift{i}");
                (d, value)
            }
            Insn::Field(d, n, r, last) => {
                let a = m.read(n);
                self.field(r, last);
                let value = field_value(&a, r, last);
                self.line(format!("have field{i} \"!y. MOD (abfm 1 2 {r} {last} y (MOD {a} WORD)) WORD = {value}\" {{ apply field_{r}_{last}; {TRY} }}"));
                extra = format!(", ago_def, aget_def, aput_def, alim_def, field{i}");
                (d, value)
            }
            Insn::Load(..) | Insn::Store(..) => return self.access(m, i, at, op),
            _ => return Err("unsupported instruction in a control graph".into()),
        };
        self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
        self.advance(at, at + 4, &extra, m);
        m.write(d, value);
        Ok(())
    }

    fn field(&mut self, r: u8, last: u8) {
        if !self.fields.insert((r, last)) {
            return;
        }
        let value = field_value("x", r, last);
        let close = if last == 63 {
            let limit = 1u128 << (64 - r);
            format!("have cut \"MOD {value} {limit} = {value}\" {{ apply arith_mod \"{value}\" \"{limit}\" \"0\" \"{value}\" >> arith }}; rewrite [cut]; arith")
        } else if r == 0 {
            "arith".into()
        } else {
            let power = 1u64 << (64 - r);
            let high = 1u64 << r;
            let part = format!("(MOD x {high} * {power})");
            format!("have parts \"{value} = {part}\" {{ apply arith_mod \"x * {power}\" \"18446744073709551616\" \"DIV x {high}\" \"{part}\" >> arith }}; have whole \"DIV x 1 = x\" {{ arith }}; rewrite [parts, whole]; apply arith_mod \"{part}\" \"18446744073709551616\" \"0\" \"{part}\" >> arith")
        };
        writeln!(self.lemmas, "\ntheorem field_{r}_{last}: !x. x < WORD ==> !y. MOD (abfm 1 2 {r} {last} y (MOD x WORD)) WORD = {value}\nproof\n  intro\n  have small \"MOD x WORD = x\" {{ apply within_word; assumption }}\n  rewrite [small]; simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, abits_def, pow2_num, pow2_def]\n  unfold_at h1 [WORD_def]; unfold [WORD_def]\n  {close}\nqed").unwrap();
    }

    fn wrote(&self, x: Term) -> Result<Vec<String>, String> {
        let Node::Store(before, region, _, _, size) = self.flow.node(x) else {
            return Err("missing memory update".into());
        };
        let mut out = Vec::new();
        let member = self.law.signature.allows(region)?;
        let (mask, after) = (self.mask(), self.flow.show(x, &plain));
        if self.flow.node(before) == Node::Memory {
            out.push(format!(
                "have living \"live {mask} h h\" {{ apply live_entry }}"
            ));
        }
        out.push(if size == Size::Byte {
            format!("have living \"live {mask} h {after}\" {{ apply live_put {{ assumption }} {{ {member} }} {{ arith }} }}")
        } else {
            format!("have living \"live {mask} h {after}\" {{ apply live_packed {{ assumption }} {{ intro; {member} }} }}")
        });
        Ok(out)
    }

    fn access(&mut self, m: &mut Simulation, i: usize, at: usize, op: Insn) -> Result<(), String> {
        let (d, n, r, size, read) = match op {
            Insn::Load(d, n, r, size) => (d, n, r, size, true),
            Insn::Store(d, n, r, size) => (d, n, r, size, false),
            _ => return Err("expected a memory access".into()),
        };
        let permit = if read { "R" } else { "W" };
        let from = m.read(n);
        let buffer = self
            .law
            .signature
            .buffers
            .iter()
            .find(|b| from == format!("(r {})", b.region.0))
            .ok_or("expected a slice base for a memory access")?;
        let (base, len) = (buffer.region.0, buffer.region.length());
        let k = m.read(r);
        let spot = address(base, &k);
        let width = size.bytes();
        let memory = m.memory.clone();
        let mask = self.mask();
        let fixed = !self.law.signature.writes(buffer.region);
        let outside = self.law.signature.excludes(buffer.region);
        let mut extra = String::new();
        let mut current = memory.clone();
        self.line(if size == Size::Byte {
            format!("have fits{i} \"{k} < r {len}\" {TRY}")
        } else {
            format!("have fits{i} \"{k} + {width} <= r {len}\" {TRY}")
        });
        self.line(format!("have addr{i} \"WADD (r {base}) {k} = r {base} + {k}\" {{ apply at_offset \"r {base}\" \"r {len}\" \"h\" >> {{ assumption | arith }} }}"));
        if read && memory != "h" {
            if fixed {
                current = "h".into();
                self.line(if size == Size::Byte {
                    format!("have same{i} \"{memory} {spot} = h {spot}\" {{ apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }}")
                } else {
                    format!("have same{i} \"load {width} {memory} {spot} = load {width} h {spot}\" {{ apply live_packed_read \"{width}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({mask} x)\" {{ {outside} }}; absurd }} }}")
                });
                extra = format!(", same{i}");
            } else {
                self.line(format!("have ordinary{i} \"ordinary (r {base}) (r {len}) {memory}\" {{ apply live_span \"{mask}\" \"r {base}\" \"r {len}\" \"h\" >> assumption }}"));
            }
        }
        if size == Size::Byte {
            self.line(format!("have allow{i} \"{permit} (r {base} + {k})\" {{ apply may_access \"{permit}\" \"r {base}\" \"r {len}\" >> {{ assumption | arith }} }}"));
            if k == "0" {
                self.line(format!("unfold_at allow{i} [add_zero]; have allow{i} \"{permit} (r {base})\" {{ assumption }}"));
            }
            let zero = if k == "0" { ", add_zero" } else { "" };
            let value = m.read(d);
            if !read {
                self.line(format!(
                    "have byte{i} \"MOD {value} 256 = {value}\" {{ apply byte_value; arith }}"
                ));
                extra = format!(", store_form, byte{i}");
            }
            self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
            if read {
                self.advance(at, at + 4, &format!(", addr{i}, allow{i}{zero}{extra}"), m);
                m.write(d, format!("({current} {spot})"));
            } else {
                let rules = m.rules();
                self.line(format!("have pc{at} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  rewrite [store_form, select_yes, select_no, reflexive, UPDATE_def, pc{at}, addr{i}, allow{i}{zero}, byte{i}{rules}]", place(at), place(at + 4)));
                m.memory = format!("(put {memory} {spot} {value})");
            }
            return Ok(());
        }
        let limit = size.limit();
        self.line(format!("have allow{i} \"permits {permit} (r {base} + {k}) {width}\" {{ apply access_window \"{permit}\" \"r {base}\" \"r {len}\" >> assumption }}\n  have end{i} \"r {base} + r {len} < WORD\" {{ apply span_end \"r {base}\" \"r {len}\" \"h\"; assumption }}\n  have room{i} \"r {base} + {k} + {width} <= WORD\" {{ arith }}\n  have idx{i} \"{k} < WORD\" {{ arith [arith_zero_le] }}"));
        if k == "0" {
            self.line(format!(
                "unfold_at allow{i} [add_zero]; unfold_at room{i} [add_zero]"
            ));
        }
        let value = if read {
            self.line(format!("have bound{i} \"load {width} {current} (r {base} + {k}) < {limit}\" {{ apply read_bound \"r {base}\" \"r {len}\" >> {{ assumption | {{ rewrite [read_limits]; simp }} }} }}\n  have loaded{i} \"load {width} {current} (r {base} + {k}) < WORD\" {{ unfold [WORD_def]; arith }}"));
            if k == "0" {
                self.line(format!(
                    "unfold_at loaded{i} [add_zero]; unfold_at bound{i} [add_zero]"
                ));
            }
            format!("(load {width} {current} {spot})")
        } else {
            m.read(d)
        };
        let rules = m.rules();
        self.line(format!("have readable{i} \"!j. j < {width} ==> {permit} ({spot} + j)\" {{ have ok \"permits {permit} {spot} {width}\" {{ assumption }}; unfold_at ok [permits_def]; assumption }}\n  have extent{i} \"{spot} + {width} <= WORD\" {{ assumption }}\n  have index{i} \"MOD {k} WORD = {k}\" {{ apply within_word; assumption }}\n  have value{i} \"MOD {value} WORD = {value}\" {{ apply within_word; {{ assumption | arith | {{ unfold [WORD_def]; arith }} }} }}\n  apply enter \"{}\" {{ assumption }}\n  have pc{at} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  rewrite [go_def, select_yes, select_no, add_zero, reflexive, wide_access, amem_def, aok_def, aget_def, aldv_def, aput_def, alim_def, UPDATE_def, pc{at}{rules}, addr{i}, readable{i}, extent{i}, index{i}{extra}, value{i}, pow2_1, pow2_2, pow2_three]; simp", op.term(), place(at), place(at + 4)));
        if read {
            m.write(d, value);
        } else {
            m.memory = format!("(store {width} {memory} {spot} {value})");
        }
        Ok(())
    }

    fn fork(
        &mut self,
        k: usize,
        m: &mut Simulation,
        i: usize,
        op: Insn,
        facts: &Known,
    ) -> Result<(), String> {
        let at = self.code.segments[&k].offset + 4 * i;
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let (taken, jump, equal) = match op {
            Insn::Bhs(d) => (true, d, false),
            Insn::Blo(d) => (false, d, false),
            Insn::Beq(d) => (true, d, true),
            Insn::Bne(d) => (false, d, true),
            _ => unreachable!(),
        };
        let cond = if equal {
            format!("{a} = {b}")
        } else {
            format!("{b} <= {a}")
        };
        let End::Branch(_, yes, no) = self.flow.blocks[k].end else {
            return Err("unexpected branch".into());
        };
        let order = &self.flow.order;
        let place_of = order.iter().position(|&b| b == k).ok_or("missing block")?;
        let (jumped, other) = if order.get(place_of + 1) == Some(&yes) {
            (no, yes)
        } else {
            (yes, no)
        };
        let far = at + jump as usize;
        let near = at + 4;
        let (yes, no) = if taken { (jump, 4) } else { (4, jump) };
        self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
        if equal && a == b {
            let (step, to) = if taken { (yes, far) } else { (4, near) };
            self.line(format!("have pc{at} \"WADD {} {step} = {}\" {{ apply wadd_small >> arith }}\n  rewrite [go_def, ago_def, aholds_def, select_yes, reflexive, pc{at}]", place(at), place(to)));
            return if taken {
                self.arrive(k, m, jumped)
            } else {
                self.run(k, m, i + 1, other, facts)
            };
        }
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let to = if positive == taken { far } else { near };
            let guard = if positive {
                cond.clone()
            } else {
                format!("~({cond})")
            };
            let choose = if positive { "take_yes" } else { "take_no" };
            let extra = if matches!(op, Insn::Beq(_)) {
                ", ago_def, aholds_def, select_yes, reflexive"
            } else {
                ""
            };
            let here = place(at);
            self.line(format!("{{ have guard{i} \"{guard}\" {{ assumption }}\n  have pc{at} \"(if {cond} then WADD {here} {yes} else WADD {here} {no}) = {}\" {{ apply {choose} {{ assumption }} {{ apply wadd_small >> arith }} }}\n  rewrite [go_def{extra}, pc{at}]", place(to)));
            let mut side = m.clone();
            if positive == taken {
                self.arrive(k, &side, jumped)?;
            } else {
                self.run(k, &mut side, i + 1, other, facts)?;
            }
            self.line("}");
        }
        Ok(())
    }

    fn arrive(&mut self, k: usize, m: &Simulation, to: usize) -> Result<(), String> {
        let block = &self.flow.blocks[k];
        let map = self
            .flow
            .edges(to)
            .into_iter()
            .find(|e| e.0 == k)
            .map(|e| e.1)
            .unwrap_or_default();
        let looping = self.flow.blocks[to].rank.is_some() && block.loops.contains(&to);
        let known = self.known(to);
        let scope = self.scope[&to].clone();
        let flow = &*self.flow;
        let value = |p: usize| match map.get(&p) {
            Some(&x) => flow.show(x, &plain),
            None => plain(Slot::Param(p)),
        };
        let named = |slot: Slot| match slot {
            Slot::Param(p) => value(p),
            slot => plain(slot),
        };
        let raw = known
            .claims
            .iter()
            .map(|c| (!c.is_plain()).then(|| flow.announce(c, &named)))
            .collect::<Vec<_>>();
        let mut raised = String::new();
        for (claim, raw) in known.claims.iter().zip(raw) {
            let Some(raw) = raw else {
                continue;
            };
            let real = self.flow.replace_claim(claim, &map);
            let text = self.flow.announce(&real, &plain);
            if text == raw {
                continue;
            }
            let given = real
                .bound
                .map(|(p, ..)| format!(" \"{}\"", plain(Slot::Param(p))))
                .unwrap_or_default();
            let goal = self.flow.state(real.goal, &plain);
            writeln!(raised, "  have folded \"{text}\" {{ assumption }}\n  have raised \"{raw}\" {{ intro; have part \"{goal}\" {{ {{ apply folded{given} >> {TRY} }} | simp }}; {TRY} }}").unwrap();
        }
        self.out.push_str(&raised);
        let flow = &*self.flow;
        let value = |p: usize| match map.get(&p) {
            Some(&x) => flow.show(x, &plain),
            None => plain(Slot::Param(p)),
        };
        let own = self.flow.blocks[to].cases.len();
        let entry = self.flow.blocks[to].entries.iter().position(|&b| b == k);
        let mut text = String::new();
        let mut premises = String::new();
        if looping {
            let given = flow.blocks[to]
                .owned()
                .map(|p| format!("\"{}\" ", value(p)))
                .collect::<String>();
            writeln!(
                text,
                "  have next \"{}\" {{ assumption }}\n  apply next {given}",
                self.again(to, 'y', "q", None)
            )
            .unwrap();
            premises.push_str(" { apply gap_less >> { assumption | arith | { simp >> arith } } }");
        } else {
            let given = scope
                .iter()
                .map(|&p| format!("\"{}\" ", value(p)))
                .collect::<String>();
            writeln!(
                text,
                "  apply go{to} \"f\" \"R\" \"W\" \"r\" \"h\" \"p\" {given}"
            )
            .unwrap();
            premises.push_str(" { assumption } { assumption } { assumption }");
        }
        premises.push_str(&format!(" {TRY}").repeat(known.claims.len()));
        let cases = known.cases.len();
        for at in 0..cases {
            match entry.filter(|_| own > 0 && at + 1 == cases) {
                None => premises.push_str(" { assumption }"),
                Some(i) => {
                    let turn = if i + 1 == own { "" } else { "left; " };
                    let skip = "right; ".repeat(i);
                    write!(premises, " {{ {skip}{turn}conjs >> {TRY} }}").unwrap();
                }
            }
        }
        premises.push_str(&" { assumption | apply live_entry }".repeat(known.live.len()));
        let rules = m.rules();
        let g = m.names();
        let count = self.code.segments[&to].entry.len();
        let count = count + self.kept().len();
        premises.push_str(&format!(
            " {{ apply arrive{to}{} {{ intro; {{ assumption | {{ apply saved >> assumption }} | {{ apply saved; assumption }} | {{ ifs >> {{ arith | {{ apply saved; assumption }} }} }} | {{ simp [UPDATE_def]; ifs >> {{ arith | {{ apply saved; assumption }} }} }} }} }} }}",
            format!(" {{ {g}{{ rewrite [select_yes, select_no, reflexive{rules}]; {{ arith | simp | assumption }} }} | assumption | arith | simp | {{ simp [UPDATE_def{rules}] >> arith }} | {{ diffs; arith }} }}").repeat(count)
        ));
        if !looping {
            let outer = self.flow.blocks[to]
                .loops
                .iter()
                .filter(|&&h| h != to)
                .count();
            premises.push_str(&" { assumption }".repeat(outer));
        }
        self.out.push_str(&text);
        self.line(premises);
        Ok(())
    }

    fn cross(
        &mut self,
        k: usize,
        m: &Simulation,
        facts: &Known,
        far: usize,
        near: usize,
    ) -> Result<(), String> {
        let End::Call(index, args, next) = self.flow.blocks[k].end.clone() else {
            return Err("unexpected call".into());
        };
        let callee = &self.callees[index];
        let tag = index + 1;
        let words = args
            .iter()
            .map(|&x| self.flow.show(x, &plain))
            .collect::<Vec<_>>();
        let before = self.memory(self.flow.blocks[k].left, &plain);
        let mut regs = BTreeMap::<u8, String>::new();
        for (j, word) in words.iter().enumerate() {
            regs.insert(j as u8, word.clone());
        }
        let result = self.flow.blocks[next].params.clone();
        let own = |x: Term| matches!(self.flow.node(x), Node::Param(p) if result.contains(&p));
        let landing = self.code.segments[&next].entry.clone();
        for (&x, &r) in landing.iter().filter(|e| !own(*e.0)) {
            regs.insert(r, self.flow.show(x, &plain));
        }
        let mut states = regs
            .iter()
            .map(|(r, text)| format!("q {r} = {text}"))
            .collect::<Vec<_>>();
        states.extend(self.kept().iter().map(|r| format!("q {r} = r {r}")));
        let saved = self.saved().replace("u j", "q j");
        states.push(format!("({saved})"));
        let back = place(near);
        states.push(format!("q 30 = {back}"));
        let vars = self.vars(k, &plain);
        let (admitted, goal) = (self.admitted(), self.goal());
        let mut premises = vec![
            format!("{admitted} R W r h"),
            "whole f p".into(),
            format!("p + {} < WORD", self.code.size),
        ];
        let known = facts.texts(self.flow, &plain);
        premises.extend(known.iter().cloned());
        let loops = self.flow.blocks[k].loops.clone();
        for &h in &loops {
            premises.push(format!("({})", self.again(h, 'y', "q", None)));
        }
        premises.extend(states.iter().cloned());
        let heaps = self.heaps();
        let typed = self.scope[&k]
            .iter()
            .map(|&p| plain(Slot::Param(p)))
            .map(|v| match heaps.contains(&v) {
                true => format!(" ({v}:num -> num)"),
                false => format!(" {v}"),
            })
            .collect::<String>();
        let mut text = format!(
            "\ntheorem cross{k}: !f R W (r:num -> num) (h:num -> num) p{typed} (q:num -> num) z c nf vf. {} ==> returns f R W (Mach q z c {} {before} nf vf) {goal}\nproof\n  intro\n  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}\n  have allowed \"{admitted} R W r h\" {{ assumption }}\n  unfold_at allowed [{admitted}_def]\n",
            premises.join(" ==> "),
            place(far),
        );
        let mut line = |t: String| {
            text.push_str("  ");
            text.push_str(&t);
            text.push('\n');
        };
        for (r, word) in &regs {
            line(format!("have a{r} \"q {r} = {word}\" {{ assumption }}"));
        }
        for r in self.kept() {
            line(format!("have b{r} \"q {r} = r {r}\" {{ assumption }}"));
        }
        line(format!("have calm \"{saved}\" {{ assumption }}"));
        line(format!("have link \"q 30 = {back}\" {{ assumption }}"));
        let mask = self.mask();
        let mut views = Vec::new();
        for buffer in &callee.law.signature.buffers {
            let (at, size) = (buffer.region.0, buffer.region.length());
            let base = match self.flow.node(args[at]) {
                Node::Add(a, _) => a,
                _ => args[at],
            };
            let Node::Arg(from) = self.flow.node(base) else {
                return Err("expected a slice argument".into());
            };
            let len = from + 1;
            let (start, count) = (&words[at], &words[size]);
            line(format!("have span \"ordinary (r {from}) (r {len}) {before}\" {{ assumption | {{ apply live_span \"{mask}\" \"r {from}\" \"r {len}\" \"h\" >> assumption }} }}"));
            line(format!("have view \"ordinary {start} {count} {before}\" {{ assumption | {{ apply ordinary_view \"r {from}\" \"r {len}\" >> {TRY} }} }}"));
            let permits = if callee.law.signature.writes(buffer.region) {
                vec!["R", "W"]
            } else {
                vec!["R"]
            };
            for permit in permits {
                line(format!("have view \"permits {permit} {start} {count}\" {{ assumption | {{ apply access_window \"{permit}\" \"r {from}\" \"r {len}\" >> {TRY} }} }}"));
            }
            for (other, space, first, extent, write) in &views {
                let mine = callee.law.signature.writes(buffer.region);
                if !(mine || *write) {
                    continue;
                }
                line(format!("have gap \"separate (r {other}) (r {space}) (r {from}) (r {len})\" {{ assumption | {{ apply separate_reverse; assumption }} }}"));
                line(format!("have gap \"separate {first} {extent} {start} {count}\" {{ assumption | {{ apply separate_views \"r {other}\" \"r {space}\" \"r {from}\" \"r {len}\" >> {TRY} }} }}"));
            }
            let write = callee.law.signature.writes(buffer.region);
            views.push((from, len, start.clone(), count.clone(), write));
        }
        let rules = (0..words.len())
            .map(|j| format!("a{j}"))
            .collect::<Vec<_>>()
            .join(", ");
        let open = if rules.is_empty() {
            String::new()
        } else {
            format!("rewrite [{rules}]; ")
        };
        line(format!("have ready \"need{tag} R W q {before}\" {{ unfold [need{tag}_def]; {open}conjs >> {TRY} }}"));
        line(format!("have ran \"returns f R W (Mach q z c {} {before} nf vf) (done{tag} q {before})\" {{ apply run{tag} >> assumption }}", place(far)));
        line(format!(
            "apply follow \"done{tag} q {before}\" {{ assumption }}"
        ));
        line("intro".into());
        line(format!(
            "have over \"done{tag} q {before} t\" {{ assumption }}"
        ));
        line(format!("unfold_at over [done{tag}_def]"));
        let mut ends = vec!["u 0 = v".to_string()];
        ends.extend(callee.kept().map(|r| format!("u {r} = q {r}")));
        ends.push("(!j. 16 <= j ==> u j = q j)".into());
        let ends = ends.join(" /\\ ");
        line(format!("have down \"?u x1 x2 x3 x4. t = Mach u x1 x2 (q 30) m x3 x4 /\\ {ends}\" {{ apply landed \"t\" \"\\u. {ends}\" \"m\" \"q 30\"; assumption }}"));
        line("cases down".into());
        line(format!(
            "have shape \"t = Mach u x1 x2 {back} m x3 x4\" {{ have flat \"t = Mach u x1 x2 (q 30) m x3 x4\" {{ assumption }}; unfold_at flat [link]; assumption }}"
        ));
        line("have after \"!j. 16 <= j ==> u j = q j\" { assumption }".into());
        let rules = if rules.is_empty() {
            String::new()
        } else {
            format!(", {rules}")
        };
        line(format!(
            "have gave \"give{tag} q {before} v m\" {{ assumption }}"
        ));
        line(format!("unfold_at gave [give{tag}_def{rules}]"));
        let writes = callee.law.signature.has_writes();
        let ended = if writes {
            "m".to_string()
        } else {
            before.clone()
        };
        let there = |slot: Slot| match slot {
            Slot::Arg(j) if j < words.len() => words[j].clone(),
            Slot::Memory => before.clone(),
            Slot::After => ended.clone(),
            Slot::Answer => "v".into(),
            slot => plain(slot),
        };
        let fresh = self.flow.blocks[next].fresh;
        let here = |slot: Slot| match slot {
            Slot::Param(p) if result.contains(&p) => "v".into(),
            Slot::Param(p) if fresh == Some(p) => "m".into(),
            slot => plain(slot),
        };
        let stated = self.flow.blocks[next].stated.clone();
        let raws = &callee.flow.ensures;
        for (i, (_, claim)) in stated.iter().enumerate() {
            let text = self.flow.announce(claim, &here);
            let Some(raw) = raws.get(i) else {
                break;
            };
            let from = callee.flow.announce(raw, &there);
            line(format!("have raw{i} \"{from}\" {{ {TRY} }}"));
            if from == text {
                continue;
            }
            let bound = claim.bound.map(|b| b.0);
            let first = raw.bound.map(|b| b.0);
            let there = |slot: Slot| match (slot, bound) {
                (Slot::Param(p), Some(b)) if first == Some(p) => plain(Slot::Param(b)),
                (slot, _) => there(slot),
            };
            let given = bound.map_or(String::new(), |b| format!(" \"{}\"", plain(Slot::Param(b))));
            let part = callee.flow.state(raw.goal, &there);
            let flat = format!("{{ {TRY} | {{ simp [add_assoc] >> {TRY} }} }}");
            line(if claim.is_plain() {
                format!("have stated{i} \"{text}\" {{ {flat} }}")
            } else {
                format!("have stated{i} \"{text}\" {{ intro; have part \"{part}\" {{ apply raw{i}{given} >> {flat} }}; {flat} }}")
            });
        }
        if writes {
            let spans = views.iter().filter(|v| v.4).collect::<Vec<_>>();
            let part = spans
                .iter()
                .map(|v| format!("byte_in {} {}", v.2, v.3))
                .collect::<Vec<_>>();
            let (own, inside) = match part.as_slice() {
                [one] => (format!("({one})"), format!("{one} x")),
                [a, b] => {
                    let both = format!("{a} x \\/ {b} x");
                    (format!("(\\x. {both})"), both)
                }
                _ => return Err("a call can update at most two slices".into()),
            };
            line(format!(
                "have moved \"live {own} {before} m\" {{ assumption }}"
            ));
            let mut arms = Vec::new();
            for v in &spans {
                let region = crate::model::Region(v.0);
                let member = self.law.signature.allows(region)?;
                arms.push(format!("have inner \"byte_in {} {} x\" {{ assumption }}; unfold_at inner [byte_in_def]; {member}", v.2, v.3));
            }
            let inner = match arms.as_slice() {
                [one] => one.clone(),
                arms => format!("cases within {{ {} }}", arms.join(" } { ")),
            };
            line(format!("have living \"live {mask} h m\" {{ apply live_extend \"{own}\" \"{mask}\" \"h\" \"{before}\" {{ assumption | apply live_entry }} {{ assumption }} {{ intro; have within \"{inside}\" {{ assumption }}; {inner} }} }}"));
            for (i, (_, claim)) in stated.iter().enumerate().skip(raws.len()) {
                let text = self.flow.announce(claim, &here);
                let (Some((p, ..)), Node::Load(_, region, ..)) =
                    (claim.bound, self.flow.node(claim.goal.0))
                else {
                    return Err("unexpected frame claim".into());
                };
                let spot = format!("(r {} + {})", region.0, plain(Slot::Param(p)));
                let mut steps = String::new();
                for v in &spans {
                    let gone = format!("have gone \"~byte_in {} {} {spot}\"", v.2, v.3);
                    if v.0 == region.0 {
                        write!(steps, "{gone} {{ intro; have inner \"byte_in {} {} {spot}\" {{ assumption }}; unfold_at inner [byte_in_def]; arith }}; ", v.2, v.3).unwrap();
                        continue;
                    }
                    let (p, n) = (region.0, region.length());
                    write!(steps, "have near \"byte_in (r {p}) (r {n}) {spot}\" {{ unfold [byte_in_def]; split >> arith [arith_zero_le] }}; have gap \"separate (r {p}) (r {n}) (r {}) (r {})\" {{ assumption | {{ apply separate_reverse; assumption }} }}; have away \"~byte_in (r {}) (r {}) {spot}\" {{ apply apart_from \"r {p}\" \"r {n}\" >> assumption }}; {gone} {{ assumption | {{ intro; have inner \"byte_in {} {} {spot}\" {{ assumption }}; have wide \"byte_in (r {}) (r {}) {spot}\" {{ unfold_at inner [byte_in_def]; unfold [byte_in_def]; split >> arith }}; absurd }} }}; ", v.0, v.1, v.0, v.1, v.2, v.3, v.0, v.1).unwrap();
                }
                let outside = if spans.len() == 1 {
                    "assumption"
                } else {
                    "apply neither >> assumption"
                };
                line(format!("have still{i} \"{text}\" {{ intro; {steps}apply live_read \"{own}\" \"{before}\" {{ assumption }} {{ {outside} }} }}"));
            }
        } else {
            line(format!("have quiet \"m = {before}\" {{ assumption }}"));
        }
        for &r in regs.keys().filter(|r| !callee.code.touched.contains(r)) {
            line(format!("have c{r} \"u {r} = {}\" {{ have near \"u {r} = q {r}\" {{ assumption }}; arith }}", regs[&r]));
        }
        for r in self.kept() {
            line(format!("have d{r} \"u {r} = r {r}\" {{ have near \"u {r} = q {r}\" {{ assumption }}; arith }}"));
        }
        let quiet = if writes { "" } else { "; rewrite [quiet]" };
        line(format!("rewrite [shape]{quiet}"));
        let given = self.scope[&next]
            .iter()
            .map(|&p| format!("\"{}\" ", here(Slot::Param(p))))
            .collect::<String>();
        line(format!(
            "apply go{next} \"f\" \"R\" \"W\" \"r\" \"h\" \"p\" {given}"
        ));
        let state = self.known(next);
        let mut close = " { assumption }".repeat(3);
        close.push_str(&format!(" {TRY}").repeat(state.claims.len()));
        close.push_str(&" { assumption }".repeat(state.cases.len() + state.live.len()));
        let count = self.code.segments[&next].entry.len() + self.kept().len();
        write!(close, " {{ apply arrive{next}{} {{ intro; have near \"u j = q j\" {{ apply after; assumption }}; have old \"q j = r j\" {{ apply calm >> assumption }}; arith }} }}", " { assumption | arith | simp }".repeat(count)).unwrap();
        close.push_str(&" { assumption }".repeat(self.flow.blocks[next].loops.len()));
        line(close);
        text.push_str("qed\n");
        self.lemmas.push_str(&text);
        self.line(format!(
            "apply cross{k} \"f\" \"R\" \"W\" \"r\" \"h\" \"p\"{}",
            self.scope[&k]
                .iter()
                .map(|&p| format!(" \"{}\"", plain(Slot::Param(p))))
                .collect::<String>()
        ));
        let mut close = " { assumption }".repeat(3 + known.len() + loops.len());
        let rules = m.rules();
        close.push_str(&format!(" {{ {{ rewrite [select_yes, select_no, reflexive{rules}]; {{ arith | simp | assumption }} }} | assumption | arith | simp | {{ simp [UPDATE_def{rules}] >> arith }} | {{ diffs; arith }} }}").repeat(states.len() - 2));
        close.push_str(" { intro; { { apply saved >> assumption } | { ifs >> { arith | { apply saved >> assumption } } } | { simp [UPDATE_def]; ifs >> { arith | { apply saved >> assumption } } } } } { simp [UPDATE_def] }");
        self.line(close);
        let _ = vars;
        Ok(())
    }

    fn heaps(&self) -> BTreeSet<String> {
        self.flow
            .blocks
            .iter()
            .filter_map(|b| b.fresh.map(|p| plain(Slot::Param(p))))
            .collect()
    }

    fn finish(&mut self, k: usize, m: &Simulation, facts: &Known) -> Result<(), String> {
        let End::Return(line, x) = self.flow.blocks[k].end else {
            return Err("unexpected return".into());
        };
        let value = self.flow.show(x, &plain);
        let left = self.flow.blocks[k].left;
        let memory = self.memory(left, &plain);
        let left = left.ok_or("missing final memory")?;
        let bindings = HashMap::from([("answer", value.clone()), ("after", memory.clone())]);
        let clauses = match self.private {
            Some(_) => self.promised(),
            None => self.law.clauses(),
        };
        let mut proofs = String::new();
        let special = self.flow.ensures.clone();
        let last = clauses.len() - 1;
        for (i, clause) in clauses[..last].iter().enumerate() {
            let goal = rename(&bindings, clause);
            let claim = match (i + special.len()).checked_sub(last) {
                Some(j) => Some(special[j].clone()),
                None => self
                    .law
                    .laws
                    .get(i)
                    .and_then(|o| self.flow.adopt(self.law, o)),
            };
            let claim = claim.map(|c| self.flow.finished(&c, x, left));
            let (_, proof) = self.check(line, "Postcondition".into(), facts, &goal, claim.as_ref());
            write!(proofs, "{{ {proof} }} | ").unwrap();
        }
        let frame = match (self.law.signature.has_writes(), memory.as_str()) {
            (false, _) => "",
            (true, "h") => "{ apply frame_empty } | { apply live_entry } | ",
            _ => "{ apply live_frame; assumption } | ",
        };
        let rules = m.rules();
        let calm = "{ intro; { ifs >> { arith | { apply saved >> { assumption | arith } } } | { apply saved >> { assumption | arith } } | { cases \"j = 30\" { have same \"j = 30\" { assumption }; rewrite [same, reflexive, select_yes]; simp } { have away \"~(j = 30)\" { assumption }; rewrite [away, select_no]; apply saved >> assumption } } | { cases \"j = 30\" { have same \"j = 30\" { assumption }; rewrite [same, reflexive, select_yes] } { have away \"~(j = 30)\" { assumption }; rewrite [away, select_no]; apply saved >> assumption } } } }";
        if let Some(tag) = self.private {
            self.line(format!("unfold [done{tag}_def]; exists \"{value}\"; exists \"{memory}\"; split\n  {{ simp [settles_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp | {calm} }} }} }}\n  {{ unfold [give{tag}_def]; conjs >> {{ {proofs}assumption | {frame}simp }} }}"));
            return Ok(());
        }
        let calm = calm.replace("j = 30", "i = 30");
        self.line(format!("unfold [expected_def, promises_def]; exists \"{value}\"; exists \"{memory}\"; split\n  {{ simp [observed_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp | {calm} }} }} }}\n  {{ unfold [agreed_def]; conjs >> {{ {proofs}assumption | {frame}simp }} }}"));
        Ok(())
    }

    fn promised(&self) -> Vec<String> {
        let mut out = self
            .flow
            .ensures
            .iter()
            .map(|c| self.flow.announce(c, &plain))
            .collect::<Vec<_>>();
        out.push(match self.law.signature.write_set() {
            Some(mask) => format!("live {mask} h after"),
            None => "(after = h)".into(),
        });
        out
    }

    fn contract(&mut self, tag: usize) {
        let mut ends = vec!["u 0 = v".to_string()];
        ends.extend(self.kept().iter().map(|r| format!("u {r} = r {r}")));
        ends.push("(!j. 16 <= j ==> u j = r j)".into());
        writeln!(
            self.out,
            r#"
define need{tag} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};
define give{tag} (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};
define done{tag} (r:num -> num) (h:num -> num) s = ?v m. settles s (\u. {}) m (r 30) /\ give{tag} r h v m;"#,
            self.law.admitted(),
            self.promised().join(" /\\ "),
            ends.join(" /\\ "),
        )
        .unwrap();
    }

    fn close(&mut self) {
        if let Some(tag) = self.private {
            let first = self.flow.order[0];
            let known = self.known(first).texts(self.flow, &plain).len();
            let count = self.code.segments[&first].entry.len() + self.kept().len();
            writeln!(
                self.out,
                r#"
theorem run{tag}: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  whole f p ==> p + {} < WORD ==> need{tag} R W r h ==>
  returns f R W (Mach r z c {} h nf vf) (done{tag} r h)
proof
  intro
  apply go{first} "f" "R" "W" "r" "h" "p" {{ assumption }} {{ assumption }} {{ assumption }}{} {{ apply arrive{first}{} {{ intro; simp }} }}
qed"#,
                self.code.size,
                place(self.code.base),
                " { arith }".repeat(known),
                " { simp }".repeat(count)
            )
            .unwrap();
            return;
        }
        let first = self.flow.order[0];
        let n = self.code.size;
        let known = self.known(first).texts(self.flow, &plain).len();
        let count = self.code.segments[&first].entry.len();
        writeln!(
            self.out,
            r#"
theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> admitted R W r h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  apply go{first} "f" "R" "W" "r" "h" "p" {{ assumption }} {{ apply separate_parts; assumption }} {{ assumption }}{} {{ apply arrive{first}{} {{ intro; simp }} }}
qed

theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def, conforms_def]; rewrite [len]; intro
  apply from_returns
  {{ assumption }}
  {{ apply implements >> {{ assumption | {{ apply install_image >> assumption }} }} }}
qed"#,
            " { arith }".repeat(known),
            " { simp }".repeat(count)
        )
        .unwrap();
    }
}

#[derive(Clone)]
struct Simulation {
    regs: Vec<String>,
    entry: Vec<bool>,
    memory: String,
    flags: Option<(String, String)>,
}

impl Simulation {
    fn new(flow: &Flow, segment: &Segment, memory: String) -> Self {
        let mut regs = (0..31).map(|r| format!("(u {r})")).collect::<Vec<_>>();
        let mut entry = vec![false; 31];
        for (&x, &r) in &segment.entry {
            regs[r as usize] = flow.show(x, &plain);
            entry[r as usize] = true;
        }
        Self {
            regs,
            entry,
            memory,
            flags: None,
        }
    }

    fn read(&self, r: u8) -> String {
        self.regs[r as usize].clone()
    }

    fn write(&mut self, r: u8, value: String) {
        self.regs[r as usize] = value;
    }

    fn rules(&self) -> String {
        self.entry
            .iter()
            .enumerate()
            .filter(|(_, &live)| live)
            .map(|(r, _)| format!(", g{r}"))
            .collect()
    }

    fn names(&self) -> String {
        String::new()
    }
}
