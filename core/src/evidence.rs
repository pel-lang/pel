mod pattern;
mod traverse;
use crate::arm::{Insn, Reg};
use crate::contract::{address, call_law, Abi};
use crate::model::{Access, Phase, Signature, Size};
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
    stores: Vec<String>,
    heap: String,
}

impl State {
    fn get(&self, r: Reg) -> String {
        self.regs[r as usize].clone()
    }
}

struct Proof<'a> {
    asm: &'a [Insn],
    target: Option<(Abi, usize)>,
    signature: &'a Signature,
    text: String,
    phase: Phase,
    steps: usize,
    header: usize,
}

fn pc(i: usize) -> String {
    if i == 0 {
        "p".into()
    } else {
        format!("(p + {})", 4 * i)
    }
}

impl Proof<'_> {
    fn line(&mut self, s: impl AsRef<str>) {
        writeln!(self.text, "  {}", s.as_ref()).unwrap();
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
        self.line(format!("rewrite [go_def, select_yes, select_no, reflexive, add_zero, UPDATE_def, pc{i}{extra}{aliases}]"));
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
        if !matches!(self.target, Some((Abi::Leaf, _)))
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
        let slots = self.target.unwrap().1;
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
  have protected "!j. 18 <= j ==> ~(j = 30) ==> u j = r j" {{ assumption }}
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
            if self.phase == Phase::Step && i == self.header {
                return self.resume(i, 0, &s.regs[8], &s.patterns);
            }
            self.steps += 1;
            if depth > 96
                || self.steps > 4096
                || self.text.len() > 4_194_304
                || s.regs.iter().any(|r| r.len() > 16384)
                || s.stores.len() > 128
            {
                return Err("proof expansion exceeds the instruction budget".into());
            }
            if let Some((target, slots)) = self.target.filter(|_| i == self.asm.len()) {
                let saved = target.preserved();
                let projected = call_law(s.regs.iter().take(slots).cloned());
                let spans = self.span_rules();
                self.line(format!(r#"apply forward_call "import_input" "import_law" "r" "{saved}" "{projected}"
  {{ assumption }}
  {{ simp [UPDATE_def] }}
  {{ unfold [import_input_def]; conjs >> {{ assumption | arith | {{ simp [UPDATE_def] >> {{ assumption | arith{spans} | close }} }} }} }}
  {{ intro; {{ arith | {{ ifs >> {{ arith | simp }} }} | simp }} }}
  {{ unfold [import_law_def, rebind_def]; {{ {{ simp [UPDATE_def, cond_false] >> {{ intro; conjs >> {{ assumption | arith | simp }} }} }} | {{ intro; conjs >> assumption }} }} }}
  {{ intro; unfold [expected_def]; repeat {{ ifs }}; assumption }}
  {{ arith }}"#));
                return Ok(());
            }
            let op = *self.asm.get(i).ok_or("path falls off the end")?;
            let mut facts = String::new();
            match op {
                Call(off) => return self.invoke(i, off, s, depth),
                Load(d, n, m, size) if size != Size::Byte => {
                    let buf = self
                        .signature
                        .buffers
                        .iter()
                        .find(|b| s.get(n) == format!("(r {})", b.region.0))
                        .ok_or("expected a slice base for a wide read")?;
                    if !s.stores.is_empty() {
                        return Err("a load after a store needs a memory version proof".into());
                    }
                    let base = buf.region.0;
                    let len = buf.region.length();
                    let k = s.get(m);
                    let width = size.bytes();
                    let limit = size.limit();
                    self.line(format!(r#"have fits{i} "{k} + {width} <= r {len}" {{ arith | {{ diffs; arith }} }}
  have addr{i} "WADD (r {base}) {k} = r {base} + {k}" {{ apply at_offset "r {base}" "r {len}" "h" >> {{ assumption | arith }} }}
  have allow{i} "permits R (r {base} + {k}) {width}" {{ apply access_window "R" "r {base}" "r {len}" >> assumption }}
  have end{i} "r {base} + r {len} < WORD" {{ apply span_end "r {base}" "r {len}" "h"; assumption }}
  have room{i} "r {base} + {k} + {width} <= WORD" {{ arith }}
  have idx{i} "{k} < WORD" {{ arith [arith_zero_le] }}
  have bound{i} "load {width} h (r {base} + {k}) < {limit}" {{ apply read_bound "r {base}" "r {len}" >> {{ assumption | {{ rewrite [read_limits]; simp }} }} }}
  have loaded{i} "load {width} h (r {base} + {k}) < WORD" {{ unfold [WORD_def]; arith }}"#));
                    if k == "0" {
                        self.line(format!("unfold_at allow{i} [add_zero]; unfold_at room{i} [add_zero]; unfold_at loaded{i} [add_zero]; unfold_at bound{i} [add_zero]"));
                    }
                    let at = address(base, &k);
                    self.line(format!(r#"have readable{i} "!j. j < {width} ==> R ({at} + j)" {{ have ok "permits R {at} {width}" {{ assumption }}; unfold_at ok [permits_def]; assumption }}
  have extent{i} "{at} + {width} <= WORD" {{ assumption }}"#));
                    let previous = pc(i);
                    let next = pc(i + 1);
                    let step = op.term();
                    let aliases = self.aliases();
                    self.line(format!(r#"have index{i} "MOD {k} WORD = {k}" {{ apply within_word; assumption }}
  have value{i} "MOD (load {width} h {at}) WORD = load {width} h {at}" {{ apply within_word; assumption }}
  apply enter "{step}" {{ assumption }}
  have pc{i} "WADD {previous} 4 = {next}" {{ apply wadd_small >> arith }}
  rewrite [go_def, select_yes, select_no, add_zero, reflexive, wide_read, amem_def, aok_def, aldv_def, aput_def, alim_def, UPDATE_def, pc{i}, addr{i}, readable{i}, extent{i}, index{i}, value{i}, pow2_1, pow2_2, pow2_three{aliases}]; simp"#));
                    let value = format!("(load {width} h {at})");
                    let origin = s.offsets.get(&k).cloned();
                    s.reads.insert(
                        value.clone(),
                        pattern::Read {
                            base,
                            len,
                            offset: k,
                            width,
                            origin,
                        },
                    );
                    s.regs[d as usize] = value;
                    i += 1;
                    continue;
                }
                Load(d, n, m, _) | Strb(d, n, m) => {
                    let buffer = self
                        .signature
                        .buffers
                        .iter()
                        .find(|b| s.get(n) == format!("(r {})", b.region.0))
                        .ok_or("expected an input base for a byte access")?;
                    let base = buffer.region.0;
                    let len = buffer.region.length();
                    let active = self
                        .signature
                        .write_set()
                        .filter(|_| self.phase != Phase::Entry);
                    let k = s.get(m);
                    let read = matches!(op, Load(..));
                    let access = if read { "R" } else { "W" };
                    self.line(format!("have addr{i} \"WADD (r {base}) {k} = r {base} + {k}\" {{ apply at_offset \"r {base}\" \"r {len}\" \"h\" >> {{ assumption | arith }} }}"));
                    self.line(format!("have allow{i} \"{access} (r {base} + {k})\" {{ apply may_access \"{access}\" \"r {base}\" \"r {len}\" >> {{ assumption | arith }} }}"));
                    if k == "0" {
                        self.line(format!("unfold_at allow{i} [add_zero]; have allow{i} \"{access} (r {base})\" {{ assumption }}"));
                    }
                    facts = format!(", addr{i}, allow{i}");
                    if read {
                        if !s.stores.is_empty() {
                            return Err("a load after a store needs a memory version proof".into());
                        }
                        self.line(format!("have byte{i} \"h (r {base} + {k}) < 256\" {{ apply typed_at \"r {base}\" \"r {len}\" >> {{ assumption | arith }} }}"));
                        if k == "0" {
                            self.line(format!("unfold_at byte{i} [add_zero]"));
                        }
                        let at = address(base, &k);
                        let mut heap = "h";
                        if let Some(mask) = active {
                            if buffer.access == Access::Read {
                                let outside = self.signature.excludes(buffer.region);
                                self.line(format!("have same{i} \"m {at} = h {at}\" {{ apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }}"));
                                write!(facts, ", same{i}").unwrap();
                            } else {
                                self.line(format!("have current{i} \"m {at} < 256\" {{ apply live_byte \"{mask}\" \"h\" >> assumption }}"));
                                heap = "m";
                            }
                        }
                        s.regs[d as usize] = format!("({heap} {at})");
                    } else {
                        let v = s.get(d);
                        self.line(format!(
                            "have byte{i} \"MOD {v} 256 = {v}\" {{ apply byte_value; arith }}"
                        ));
                        facts.push_str(&format!(", byte{i}"));
                        let at = address(base, &k);
                        if let Some(mask) = active {
                            let member = self.signature.allows(buffer.region)?;
                            s.heap = format!("(UPDATE {} {at} {v})", s.heap);
                            self.line(format!("have step{i} \"live {mask} h {}\" {{ apply live_store {{ assumption }} {{ {member} }} {{ arith }} }}",s.heap));
                            self.line(format!("have updated{i} \"live {mask} h {}\" {{ assumption }}\n  unfold_at updated{i} [UPDATE_def]",s.heap));
                        }
                        s.stores.push(at);
                    }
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
                            ", ago_def, aholds_def, select_yes, reflexive"
                        } else {
                            ""
                        };
                        self.line(format!("rewrite [go_def{extra}, pc{i}]"));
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
                LoadPair(..) | StorePair(..) | RepeatHs(_) => {
                    return Err("unexpected instruction outside a block transfer".into())
                }
                Back(off) => return self.resume(i, off, &s.regs[8], &s.patterns),
                Ret => {
                    self.line("apply enter \"Ret\" { assumption }");
                    let aliases = self.aliases();
                    self.line(format!("rewrite [go_def, select_yes, select_no, reflexive, add_zero, UPDATE_def{aliases}]"));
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
                    for (k, a) in s.stores.iter().rev().enumerate() {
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

pub fn evidence(code: &[Insn], signature: &Signature) -> Result<String, String> {
    generate(code, signature, None)
}
pub(crate) fn generate(
    code: &[Insn],
    signature: &Signature,
    target: Option<(Abi, usize)>,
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
        text: format!(
            r#"define code_image = {list};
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
        ),
    };
    if code
        .iter()
        .any(|op| matches!(op, Insn::Repeat(_) | Insn::Back(_)))
    {
        p.traverse()?;
    } else {
        let import = if let Some((target, _)) = target {
            let saved = target.preserved();
            format!("callee {saved} import_input import_law f R W (p + {n}) h (r 30) ==>")
        } else {
            String::new()
        };
        p.line(format!(
            r#"theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> admitted R W r h ==> {import}
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  unfold_at h1 [code_image_def, installed_def, add_assoc]
  unfold_at h3 [admitted_def]
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
"#
        ));
        if target.is_some() {
            for buf in &signature.buffers {
                let base = buf.region.0;
                let len = buf.region.length();
                p.line(format!(r#"have end{base} "r {base} + r {len} < WORD" {{ apply span_end "r {base}" "r {len}" "h"; assumption }}"#));
            }
        }
        p.path(
            0,
            State {
                regs: std::array::from_fn(|i| format!("(r {i})")),
                flags: None,
                routes: String::new(),
                offsets: Default::default(),
                reads: Default::default(),
                equal: Default::default(),
                patterns: String::new(),
                stores: Vec::new(),
                heap: "h".into(),
            },
        )?;
    }
    if let Some((target, _)) = target {
        let saved = target.preserved();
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
