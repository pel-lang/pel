mod interval;
mod memory;
pub(crate) mod pattern;
mod traverse;
use crate::arm::{Insn, Reg};
use crate::contract::{address, call_law, Abi, Contract};
use crate::model::{Access, Phase, Signature};
use std::fmt::Write;

#[derive(Clone)]
struct State {
    regs: [String; 31],
    flags: Option<(String, String)>,
    equal: std::collections::BTreeSet<String>,
    routes: String,
    offsets: std::collections::BTreeMap<String, (String, u64)>,
    reads: std::collections::BTreeMap<String, pattern::Read>,
    patterns: String,
    heap: memory::Memory,
}

impl State {
    fn initial() -> Self {
        State {
            regs: std::array::from_fn(|i| format!("(r {i})")),
            flags: None,
            routes: String::new(),
            offsets: Default::default(),
            reads: Default::default(),
            equal: Default::default(),
            patterns: String::new(),
            heap: "h".into(),
        }
    }
    fn get(&self, r: Reg) -> String {
        self.regs[r as usize].clone()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Target {
    pub abi: Abi,
    pub keep: Abi,
    pub slots: usize,
}

struct Proof<'a> {
    asm: &'a [Insn],
    target: Option<Target>,
    signature: &'a Signature,
    text: String,
    phase: Phase,
    steps: usize,
    header: usize,
    loop_setup: Option<(usize, String)>,
    arm: Option<interval::Arm>,
}

const VALUE_RULES: &str = "select_yes, select_no, reflexive, add_zero";

fn pc(i: usize) -> String {
    if i == 0 {
        "p".into()
    } else {
        format!("(p + {})", 4 * i)
    }
}

impl Proof<'_> {
    fn extents(&mut self) {
        if self.target.is_none() {
            return;
        }
        for buf in &self.signature.buffers {
            let (base, len) = (buf.region.0, buf.region.length());
            self.line(format!(r#"have end{base} "r {base} + r {len} < WORD" {{ apply span_end "r {base}" "r {len}" "h"; assumption }}"#));
        }
    }
    fn line(&mut self, s: impl AsRef<str>) {
        writeln!(self.text, "  {}", s.as_ref()).unwrap();
    }
    fn callee(&self) -> String {
        let Some(target) = self.target else {
            return String::new();
        };
        let n = 4 * self.asm.len();
        let saved = target.abi.preserved();
        format!(" callee {saved} import_input import_law f R W (p + {n}) h (r 30) ==>")
    }
    fn aliases(&self) -> &'static str {
        if self.phase == Phase::Resume {
            ", reply_word, link_word, kept_word"
        } else if self.phase == Phase::Entry {
            ""
        } else {
            ", idx, v0, v1, v2, v3, v4, v5, v6, v7, v30"
        }
    }
    fn advance(&mut self, i: usize, j: usize, extra: &str) {
        self.line(format!(
            "have pc{i} \"WADD {} {} = {}\" {{ apply wadd_small >> arith }}",
            pc(i),
            4 * (j - i),
            pc(j)
        ));
        let aliases = self.aliases();
        self.line(format!(
            "rewrite [go_def, {VALUE_RULES}, UPDATE_def, pc{i}{extra}{aliases}]"
        ));
    }
    fn span_rules(&self) -> String {
        let mut spans = String::new();
        for (index, buf) in self.signature.buffers.iter().enumerate() {
            let base = buf.region.0;
            let len = buf.region.length();
            for left in &self.signature.buffers[..index] {
                if left.access == Access::Write || buf.access == Access::Write {
                    let a = left.region.0;
                    let n = left.region.length();
                    write!(spans, r#" | {{ apply separate_views "r {a}" "r {n}" "r {base}" "r {len}" >> {{ assumption | arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }} }}"#).unwrap();
                }
            }
            for rule in [
                "ordinary_view",
                "permits_view",
                "ordinary_prefix",
                "permits_prefix",
            ] {
                write!(spans,r#" | {{ apply {rule} "r {base}" "r {len}" >> {{ assumption | arith | {{ diffs; arith }} }} }}"#).unwrap();
            }
        }
        spans
    }
    fn invoke(&mut self, i: usize, off: u32, mut s: State, depth: usize) -> Result<(), String> {
        if !self.target.is_some_and(|t| t.abi == Abi::Leaf)
            || self.phase != Phase::Entry
            || self.signature.has_writes()
            || i + 1 >= self.asm.len()
            || off as usize != 4 * (self.asm.len() - i)
            || s.get(16) != "(r 30)"
        {
            return Err(
                "expected a returning call with a saved link register to a read-only leaf".into(),
            );
        }
        let saved = s.get(17);
        let spans = self.span_rules();
        let slots = self.target.unwrap().slots;
        let projected = call_law(s.regs.iter().take(slots).cloned());
        let target = pc(self.asm.len());
        let call = pc(i);
        let next = pc(i + 1);
        self.line(format!(
            r#"apply enter "Ext (Bl {off})" {{ assumption }}
  have pc{i} "WADD {call} 4 = {next}" {{ apply wadd_small >> arith }}
  have taken{i} "WADD {call} {off} = {target}" {{ apply wadd_small >> arith }}
  rewrite [go_def, ago_def, pc{i}, taken{i}]
  apply restored_call "import_input" "import_law" "r" "{saved}" "{projected}"
  {{ assumption }}
  {{ simp [UPDATE_def]; arith }}
  {{ unfold [import_input_def]; rewrite [UPDATE_def, select_yes, select_no, reflexive]; conjs >> {{ assumption | arith{spans} | close }} }}
  {{ simp [UPDATE_def] }}
  {{ simp [UPDATE_def] }}
  {{ intro; simp [UPDATE_def]; ifs >> {{ arith | simp }} }}
  {{ unfold [import_law_def, rebind_def]; simp [UPDATE_def]; intro; conjs >> {{ assumption | simp | arith }} }}
  intro
  have imported "{projected} r h reply h" {{ assumption }}
  unfold_at imported [rebind_def, import_law_def, UPDATE_def, select_yes, select_no, reflexive]
  have reply_word "u 0 = reply" {{ assumption }}
  have link_word "u 16 = r 30" {{ assumption }}
  have kept_word "u 17 = {saved}" {{ assumption }}
  have protected "!j. 18 <= j ==> ~scratch j ==> ~(j = 30) ==> u j = r j" {{ assumption }}
  rewrite [UPDATE_def, select_yes, select_no, reflexive]"#
        ));
        for k in 0..16 {
            s.regs[k] = format!("(u {k})");
        }
        s.regs[0] = "reply".into();
        s.regs[30] = next;
        s.flags = None;
        self.phase = Phase::Resume;
        let proof = self.walk(i + 1, s, depth + 1);
        self.phase = Phase::Entry;
        proof
    }
    fn path(&mut self, i: usize, s: State) -> Result<(), String> {
        self.walk(i, s, 0)
    }
    fn walk(&mut self, mut i: usize, mut s: State, depth: usize) -> Result<(), String> {
        use Insn::*;
        loop {
            if self.phase == Phase::Entry {
                if let Some((start, proof)) = &self.loop_setup {
                    if i == *start {
                        self.line(proof.clone());
                        return Ok(());
                    }
                }
            }
            if self.phase == Phase::Step && i == self.header {
                return self.resume(i, 0, &s.regs[8], &s.patterns);
            }
            self.steps += 1;
            if depth > 96
                || self.steps > 4096
                || self.text.len() > 4_194_304
                || s.regs.iter().any(|r| r.len() > 16384)
                || s.heap.len() > 128
            {
                return Err("proof expansion exceeds the instruction budget".into());
            }
            if let Some(Target { abi, keep, slots }) = self.target.filter(|_| i == self.asm.len()) {
                let saved = abi.preserved();
                let keep = keep.preserved();
                let projected = call_law(s.regs.iter().take(slots).cloned());
                let spans = self.span_rules();
                let aliases = self.aliases();
                let preserved = if self.phase == Phase::Entry {
                    ""
                } else {
                    " | { ifs; apply preserve >> { assumption | arith } } | { apply preserve >> { assumption | arith } }"
                };
                self.line(format!(r#"apply forward_call "import_input" "import_law" "r" "{saved}" "{keep}" "{projected}"
  {{ assumption }}
  {{ simp [UPDATE_def{aliases}] }}
  {{ unfold [import_input_def]; conjs >> {{ assumption | arith | {{ simp [UPDATE_def{aliases}] >> {{ assumption | arith{spans} | close }} }} }} }}
  {{ intro; {{ arith | {{ ifs >> {{ arith | simp }} }} | simp{preserved} }} }}
  {{ unfold [import_law_def, rebind_def]; {{ {{ simp [UPDATE_def, cond_false{aliases}] >> {{ intro; conjs >> {{ assumption | arith | simp }} }} }} | {{ intro; conjs >> assumption }} }} }}
  {{ intro"#));
                if self.phase == Phase::Entry {
                    self.line("unfold [expected_def]");
                } else {
                    self.exit_path(&s.patterns);
                }
                self.line("repeat { ifs }; assumption }\n  { arith }\n  { arith }");
                return Ok(());
            }
            let op = *self.asm.get(i).ok_or("path falls off the end")?;
            let mut facts = String::new();
            match op {
                _ if self
                    .arm
                    .as_ref()
                    .is_some_and(|arm| arm.skipped.contains(&i)) =>
                {
                    if matches!(op, Along(..)) {
                        facts = ", ago_def, aadd_def, aput_def".into();
                    }
                }
                Along(d, n, m, k) if self.arm.is_some() => {
                    self.shifted(i, &mut s, [d, n, m], k);
                    i += 1;
                    continue;
                }
                Select(0, n, m, 3, false) if self.arm.is_some() => {
                    self.pick(i, &mut s, n, m)?;
                    i += 1;
                    continue;
                }
                Call(off) => return self.invoke(i, off, s, depth),
                Adr(..) | Div(..) | And(..) | Or(..) | Xor(..) | Lslv(..) | Lsrv(..)
                | Field(..) | Fetch(..) | Place(..) | Stash(..) | Recall(..) | Cmpi(..)
                | Movn(..) | Mirror(..) | Reverse(..) | Zeros(..) | Lanes(_) | Vector(_)
                | Along(..) | Lower(_) | Raise(_) | Near(..) | Spot(..) | StoreTwo(..)
                | Take(..) | Give(..) | Blend(..) | LoadTwo(..) | Again(_) | Trap(_) | Stop
                | Word(_) | Cmni(..) | Choose(..) | Fill(..) | Empty(..) | Filled(..)
                | Masked(..) | Pick(..) | Select(..) | Table(..) | High(..) | Spin(..)
                | Not(..) | Spread(..) | Slide(..) | Share(..) | Bge(_) | Blt(_) | Cmn(..)
                | Carry(..) | Orelse(..) | OrelseSame(..) | Base(..) | Hop(..) | Leap(_) | Hole
                | Raw(_) | Plain(_) | Outer(_) => return Err("unsupported instruction".into()),
                Load(..) | Store(..) => {
                    self.access(i, &mut s)?;
                    i += 1;
                    continue;
                }
                Movz(d, v) => s.regs[d as usize] = v.to_string(),
                Movk(d, lane, v) => {
                    let x = s
                        .get(d)
                        .parse::<u64>()
                        .map_err(|_| "expected a constant before a wide move")?;
                    let shift = 16 * lane;
                    let y = (x & !(0xffffu64 << shift)) | (u64::from(v) << shift);
                    self.line(format!(r#"have literal{i} "MOD (ains (MOD {x} WORD) {shift} 16 {v}) WORD = {y}" {{ simp [ains_def, afield_def, WORD_def, pow2_num] }}"#));
                    facts = format!(", ago_def, aget_def, aput_def, alim_def, literal{i}");
                    s.regs[d as usize] = y.to_string();
                }
                Mov(d, n) => s.regs[d as usize] = s.get(n),
                Sub(d, n, _) | Subi(d, n, _) => {
                    let a = s.get(n);
                    let b = match op {
                        Sub(_, _, m) => s.get(m),
                        Subi(_, _, i) => i.to_string(),
                        _ => unreachable!(),
                    };
                    self.line(format!("have diff{i} \"WSUB {a} {b} = DIFF {a} {b}\" {{ apply checked_sub >> {{ arith | close }} }}"));
                    self.line(format!(
                        "have exact{i} \"{a} = {b} + DIFF {a} {b}\" {{ apply diff_spec; {{ arith | close }} }}"
                    ));
                    facts = format!(", diff{i}");
                    s.regs[d as usize] = format!("(DIFF {a} {b})");
                }
                Mul(d, n, m) => {
                    let (a, b) = (s.get(n), s.get(m));
                    let product = format!("({a} * {b})");
                    self.line(format!(
                        "have product{i} \"WMUL {a} {b} = {product}\" {{ apply wmul_small >> {{ simp | arith | close }} }}"
                    ));
                    facts = format!(", product{i}");
                    s.regs[d as usize] = product;
                }
                Add(d, n, _) | Addi(d, n, _) => {
                    let a = s.get(n);
                    let b = match op {
                        Add(_, _, m) => s.get(m),
                        Addi(_, _, k) => k.to_string(),
                        _ => unreachable!(),
                    };
                    self.line(format!(
                        "have sum{i} \"WADD {a} {b} = {a} + {b}\" {{ apply wadd_small >> {{ arith | {{ diffs; arith }} | close }} }}"
                    ));
                    facts = format!(", sum{i}");
                    let sum = format!("({a} + {b})");
                    if let Ok(n) = b.parse::<u64>() {
                        s.offsets.insert(sum.clone(), (a, n));
                    }
                    s.regs[d as usize] = sum;
                }
                Cmp(a, b) => {
                    let (left, right) = (s.get(a), s.get(b));
                    if let (Some(read), Ok(value)) = (s.reads.get(&left), right.parse::<u64>()) {
                        self.literal(i, read, value, &mut s.patterns);
                    }
                    s.flags = Some((left, right));
                }
                Bhs(off) | Blo(off) | Bne(off) | Beq(off) => {
                    let (a, b) = s.flags.as_ref().ok_or("missing compare")?;
                    let cond = if matches!(op, Bne(_) | Beq(_)) {
                        format!("{a} = {b}")
                    } else {
                        format!("{b} <= {a}")
                    };
                    let target = i + (off / 4) as usize;
                    if target <= i
                        || target >= self.asm.len() + usize::from(self.target.is_some())
                        || off % 4 != 0
                    {
                        return Err("invalid branch target".into());
                    }
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    self.line(format!("cases \"{cond}\""));
                    let equality = matches!(op, Bne(_) | Beq(_));
                    let repeated = s.equal.contains(a) || s.equal.contains(b);
                    let split = repeated || (depth > 0 && self.phase == Phase::Step && !equality);
                    for positive in [true, false] {
                        let test = if positive {
                            cond.clone()
                        } else {
                            format!("~({cond})")
                        };
                        let j = if positive == matches!(op, Bhs(_) | Beq(_)) {
                            target
                        } else {
                            i + 1
                        };
                        self.line(format!("{{ have guard{i} \"{test}\" {{ assumption }}"));
                        if split {
                            self.line("{ { have impossible \"F\" { diffs; arith }; absurd } | {");
                        }
                        let (t, f) = if matches!(op, Bhs(_) | Beq(_)) {
                            (off, 4)
                        } else {
                            (4, off)
                        };
                        let choose = if positive { "take_yes" } else { "take_no" };
                        self.line(format!("have pc{i} \"(if {cond} then WADD {} {t} else WADD {} {f}) = {}\" {{ apply {choose} {{ assumption }} {{ apply wadd_small >> arith }} }}",pc(i),pc(i),pc(j)));
                        let extra = if matches!(op, Beq(_)) {
                            ", ago_def, aholds_def"
                        } else {
                            ""
                        };
                        self.line(format!("unfold_last [{VALUE_RULES}]\n  rewrite [go_def{extra}, {VALUE_RULES}, pc{i}]"));
                        if s.heap.len() != 0 {
                            self.line(format!("repeat {{ simp_at guard{i} }}"));
                        }
                        if repeated {
                            self.line(format!(r#"once {{ rewrite [select_yes, select_no]; have step{i} "WADD {} {} = {}" {{ apply wadd_small >> arith }}; rewrite [step{i}] }}"#,pc(i),4*(j-i),pc(j)));
                        }
                        let mut branch = s.clone();
                        if positive && equality {
                            branch.equal.extend(
                                [a, b]
                                    .into_iter()
                                    .filter(|term| term.parse::<u64>().is_err())
                                    .cloned(),
                            );
                        }
                        if self.target.is_some() && self.phase == Phase::Entry {
                            let choice = if positive { "yes" } else { "no" };
                            self.line(format!(r#"have route{i} "!(yes:bool) no. (if {cond} then yes else no) = {choice}" {{ intro; simp }}"#));
                            write!(branch.routes, ", route{i}").unwrap();
                        }
                        self.walk(j, branch, depth + 1)?;
                        if split {
                            self.line("} }");
                        }
                        self.line("}");
                    }
                    return Ok(());
                }
                Repeat(_) => return Err("loop test reached outside its header".into()),
                Jump(off) => {
                    let j = i + (off / 4) as usize;
                    if off % 4 != 0
                        || j <= i
                        || j >= self.asm.len() + usize::from(self.target.is_some())
                    {
                        return Err("invalid jump".into());
                    }
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    self.advance(i, j, "");
                    i = j;
                    continue;
                }
                LoadPair(..) | StorePair(..) | RepeatHs(_) | RepeatNe(_) => {
                    return Err("unexpected instruction outside a block transfer".into())
                }
                Back(off) => return self.resume(i, off, &s.regs[8], &s.patterns),
                Ret => {
                    self.line("apply enter \"Ret\" { assumption }");
                    let aliases = self.aliases();
                    self.line(format!(
                        "rewrite [go_def, {VALUE_RULES}, UPDATE_def{aliases}]"
                    ));
                    self.line("apply leave");
                    if self.phase == Phase::Resume {
                        self.line(format!(
                            "rewrite [expected_def{}]; repeat {{ ifs }}",
                            s.routes
                        ));
                        self.line(r#"unfold [through_def]; exists "reply"; split { assumption }
  repeat { ifs }; simp [observed_def, UPDATE_def, reply_word, link_word, kept_word]; repeat { ifs }
  conjs >> { assumption | arith | { intro; cases "i = 30" >> { { ifs >> { arith | simp | { apply protected >> assumption } } } | { simp; apply protected >> assumption } } } }"#);
                        return Ok(());
                    }
                    if self.phase != Phase::Entry {
                        self.stop(&s.patterns);
                        return Ok(());
                    }
                    self.line(format!("rewrite [expected_def{}]; repeat {{ ifs }}; simp [observed_def, UPDATE_def]; repeat {{ ifs }}", s.patterns));
                    let mut remaining = Vec::new();
                    let mut frame = String::new();
                    for (k, a) in s.heap.addresses().rev().enumerate() {
                        write!(frame,"cases \"x = {a}\" {{ have here \"x = {a}\" {{ assumption }}; simp [here] >> {{ ifs >> {{ arith | simp }} }} }} {{ have away{k} \"~(x = {a})\" {{ assumption }}; ").unwrap();
                        remaining.push(format!("away{k}"));
                    }
                    write!(
                        frame,
                        "simp [{}]{}",
                        remaining.join(", "),
                        " }".repeat(remaining.len())
                    )
                    .unwrap();
                    self.line(format!("conjs >> {{ {{ intro; ifs >> {{ arith | simp }} }} | arith | {{ apply ext_eq; intro; {frame} }} }}"));
                    return Ok(());
                }
            }
            self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
            self.advance(i, i + 1, &facts);
            i += 1;
        }
    }
}

pub fn for_graph(contract: Contract, candidate: &str) -> String {
    let script = contract.reference + &contract.demands + &contract.proof + candidate;
    let names = crate::module::declared(&script)
        .filter(|&name| name != "body" && !name.starts_with("checked_"))
        .map(|name| (name, format!("tree_{name}")))
        .collect();
    crate::module::rename(&names, &script) + include_str!("../proof/tree.thy")
}

pub fn evidence(code: &[Insn], signature: &Signature) -> Result<String, String> {
    generate(code, signature, None)
}
pub(crate) fn generate(
    code: &[Insn],
    signature: &Signature,
    target: Option<Target>,
) -> Result<String, String> {
    let n = 4 * code.len();
    let mut list = "Nil".to_string();
    for i in code.iter().rev() {
        let op = i.term();
        list = format!(
            "Cons {} ({list})",
            if matches!(i, Insn::Ret) {
                op
            } else {
                format!("({op})")
            }
        );
    }
    let mut p = Proof {
        asm: code,
        target,
        signature,
        phase: Phase::Entry,
        steps: 0,
        header: 0,
        loop_setup: None,
        arm: None,
        text: format!(
            r#"define code_image = {list};
compute body = assemble code_image [code_image_def, split_word_def];

theorem decode_image: !mem p.
  aligned p /\ loaded body mem p ==> installed code_image (fetch mem) p
proof
  unfold [body_def, code_image_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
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
        ),
    };
    if code
        .iter()
        .any(|op| matches!(op, Insn::Repeat(_) | Insn::Back(_)))
    {
        p.traverse()?;
    } else {
        let plan = crate::arm::interval::Schedule::read(code);
        if plan.is_some() && code.iter().any(|op| matches!(op, Insn::Along(..))) {
            p.line(include_str!("../proof/addresses.thy"));
        }
        let import = p.callee();
        p.line(format!(
            r#"theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> admitted R W r h ==>{import}
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  unfold_at h1 [code_image_def, installed_def, add_assoc]
  unfold_at h3 [admitted_def]
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
"#
        ));
        p.extents();
        if let Some(plan) = plan {
            p.interval(plan)?;
        } else {
            p.path(0, State::initial())?;
        }
    }
    if let Some(target) = target {
        let saved = target.abi.preserved();
        writeln!(
            p.text,
            r#"qed

theorem dispatch: !target. import_policy target ==> request (join body target)
proof
  intro; unfold_at h1 [import_policy_def]; unfold [request_def]
  apply link_call "admitted" "expected" "code_image" "{n}" "body" "import_input" "import_law" "target" "{saved}"
  {{ assumption }}
  {{ simp [body_def, extent_def] }}
  {{ simp [code_image_def, size_def] }}
  {{ intro; unfold_at h3 [aligned_def]; unfold [aligned_def]; exists "k + {}"; arith }}
  {{ apply decode_image }}
  {{ apply implements }}
qed"#,
            code.len()
        )
        .unwrap();
        return Ok(p.text);
    }
    writeln!(
        p.text,
        r#"qed

theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def, conforms_def]; rewrite [len]; intro
  apply from_returns
  {{ assumption }}
  {{ apply implements >> {{ assumption | {{ apply install_image >> assumption }} }} }}
qed"#
    )
    .unwrap();
    Ok(p.text)
}
