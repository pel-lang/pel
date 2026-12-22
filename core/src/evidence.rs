mod traverse;
use crate::arm::{Insn, Reg};
use crate::contract::address;
use crate::model::{Access, Phase, Signature};
use std::fmt::Write;

#[derive(Clone)]
struct State {
    regs: [String; 16],
    flags: Option<(String, String)>,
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
        if self.phase == Phase::Entry {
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
    fn path(&mut self, i: usize, s: State) -> Result<(), String> {
        self.walk(i, s, 0)
    }
    fn walk(&mut self, mut i: usize, mut s: State, depth: usize) -> Result<(), String> {
        use Insn::*;
        loop {
            if self.phase == Phase::Step && i == self.header {
                return self.resume(i, 0, &s.regs[8]);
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
            let op = *self.asm.get(i).ok_or("path falls off the end")?;
            let mut facts = String::new();
            match op {
                Ldrb(d, n, m) | Strb(d, n, m) => {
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
                    let read = matches!(op, Ldrb(..));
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
                Mov(d, n) => s.regs[d as usize] = s.get(n),
                Sub(d, n, _) | Subi(d, n, _) => {
                    let a = s.get(n);
                    let b = match op {
                        Sub(_, _, m) => s.get(m),
                        Subi(_, _, i) => i.to_string(),
                        _ => unreachable!(),
                    };
                    self.line(format!("have diff{i} \"WSUB {a} {b} = DIFF {a} {b}\" {{ apply checked_sub >> arith }}"));
                    self.line(format!(
                        "have exact{i} \"{a} = {b} + DIFF {a} {b}\" {{ apply diff_spec; arith }}"
                    ));
                    facts = format!(", diff{i}");
                    s.regs[d as usize] = format!("(DIFF {a} {b})");
                }
                Add(d, n, _) | Addi(d, n, _) => {
                    let a = s.get(n);
                    let b = match op {
                        Add(_, _, m) => s.get(m),
                        Addi(_, _, k) => k.to_string(),
                        _ => unreachable!(),
                    };
                    self.line(format!(
                        "have sum{i} \"WADD {a} {b} = {a} + {b}\" {{ apply wadd_small >> {{ arith | {{ diffs; arith }} }} }}"
                    ));
                    facts = format!(", sum{i}");
                    s.regs[d as usize] = format!("({a} + {b})");
                }
                Cmp(a, b) => s.flags = Some((s.get(a), s.get(b))),
                Bhs(off) | Blo(off) | Bne(off) | Beq(off) => {
                    let (a, b) = s.flags.as_ref().ok_or("missing compare")?;
                    let cond = if matches!(op, Bne(_) | Beq(_)) {
                        format!("{a} = {b}")
                    } else {
                        format!("{b} <= {a}")
                    };
                    let target = i + (off / 4) as usize;
                    if target <= i || target >= self.asm.len() || off % 4 != 0 {
                        return Err("invalid branch target".into());
                    }
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    self.line(format!("cases \"{cond}\""));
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
                        self.walk(j, s.clone(), depth + 1)?;
                        self.line("}");
                    }
                    return Ok(());
                }
                Repeat(_) => return Err("loop test reached outside its header".into()),
                Jump(off) => {
                    let j = i + (off / 4) as usize;
                    if off % 4 != 0 || j <= i || j >= self.asm.len() {
                        return Err("invalid jump".into());
                    }
                    self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                    self.advance(i, j, "");
                    i = j;
                    continue;
                }
                Back(off) => return self.resume(i, off, &s.regs[8]),
                Ret => {
                    self.line("apply enter \"Ret\" { assumption }");
                    let aliases = self.aliases();
                    self.line(format!("rewrite [go_def, select_yes, select_no, reflexive, add_zero, UPDATE_def{aliases}]"));
                    self.line("apply leave");
                    if self.phase != Phase::Entry {
                        self.stop();
                        return Ok(());
                    }
                    self.line("unfold [expected_def]; repeat { ifs }; simp [observed_def, UPDATE_def]; repeat { ifs }");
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
        p.line(format!(
            r#"theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> admitted R W r h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  unfold_at h1 [code_image_def, installed_def, add_assoc]
  unfold_at h3 [admitted_def]
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
"#
        ));
        p.path(
            0,
            State {
                regs: std::array::from_fn(|i| format!("(r {i})")),
                flags: None,
                stores: Vec::new(),
                heap: "h".into(),
            },
        )?;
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
