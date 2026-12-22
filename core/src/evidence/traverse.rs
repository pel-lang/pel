use super::{Insn, Phase, Proof, State};
use crate::arm::Transfer;
use crate::model::{Region, Signature};

impl Proof<'_> {
    pub(super) fn traverse(&mut self) -> Result<(), String> {
        let n = self.asm.len() * 4;
        let init = self.asm[0].term();
        let grouped = Transfer::inspect(self.asm);
        let count = grouped.map_or_else(
            || {
                self.asm
                    .iter()
                    .take_while(|op| matches!(op, Insn::Mov(..) | Insn::Movz(..)))
                    .count()
            },
            |(_, count)| count,
        );
        let prefix = count * 4;
        let start = match self.asm.get(count) {
            Some(Insn::Jump(k)) => prefix + *k as usize,
            _ => prefix,
        };
        let branch = start + 4;
        let header = start / 4;
        let Some([Insn::Cmp(8, len), test, ..]) = self.asm.get(header..) else {
            return Err("unsupported traversal header".into());
        };
        if !(1..8).contains(len) {
            return Err("expected a slice length in an input register".into());
        }
        let body_pc = prefix + 4;
        let (yes, no, body, forward) = match *test {
            Insn::Repeat(k) if k as usize + body_pc == branch && start > body_pc => {
                (4, 0u64.wrapping_sub(u64::from(k)), body_pc, "pc_back")
            }
            Insn::Bhs(k) if header == 1 => (k, 4, 12, "wadd_small"),
            _ => return Err("invalid loop condition".into()),
        };
        let end = branch + yes as usize;
        let test = test.term();
        self.header = header;
        if end <= 12 || end >= n || !end.is_multiple_of(4) {
            return Err("invalid loop exit".into());
        }
        let setup = if let Some((block, count)) = grouped {
            let Some(Insn::Jump(skip)) = self.asm.get(count) else {
                return Err("missing transfer tail".into());
            };
            block.setup(self.signature, *skip, start)?
        } else {
            let mut redirect = String::new();
            for j in 1..count + usize::from(matches!(self.asm.get(count), Some(Insn::Jump(_)))) {
                let offset = j * 4;
                let term = self.asm[j].term();
                let distance = match self.asm[j] {
                    Insn::Jump(d) => d as usize,
                    _ => 4,
                };
                let dest = offset + distance;
                redirect.push_str(&format!(r#"have next{j} "f (p + {offset}) = {term}" {{ unfold_at h1 [code_image_def, installed_def, add_assoc]; assumption }}
  apply enter "{term}" {{ assumption }}
  have init{j} "WADD (p + {offset}) {distance} = p + {dest}" {{ apply wadd_small >> arith }}
  rewrite [go_def, init{j}]
  "#));
            }
            format!(
                r#"have first "f p = {init}" {{ unfold_at h1 [code_image_def, installed_def]; assumption }}
  apply enter "{init}" {{ assumption }}
  have pc0 "WADD p 4 = p + 4" {{ apply wadd_small >> arith }}
  rewrite [go_def, pc0]
  {redirect}
  apply resume_at "tracked (initial r h) (stride r h) (limits r h)" "origin r h" "f" "R" "W" "r"
  {{ apply iteration >> assumption }}
  {{ unfold [kept_def]; split >> {{ intro; simp [UPDATE_def]; ifs; simp }} }}
  {{ simp [UPDATE_def, origin_def] }}
  {{ unfold_at h3 [admitted_def]; apply first_visit >> {{ simp [initial_def, limits_def, origin_def, locals_def, UPDATE_def, live_entry] >> arith }} }}"#
            )
        };
        self.line(format!(
            r#"theorem iteration: !f R W (r:num -> num) p (h:num -> num).
  installed code_image f p ==> p + {n} < WORD ==> admitted R W r h ==>
  !i. ready f R W r (p + {start}) (tracked (initial r h) (stride r h) (limits r h)) (expected r h) i
proof
  intro; gen "i"; apply forward_induct "r {len}"; intro
  unfold [ready_def]; intro
  have saved "kept r v" {{ assumption }}
  have idx "v 8 = i" {{ assumption }}
  have bounds "limits r h i (locals v) m" {{ apply at_visit "initial r h" "stride r h" "limits r h" "i" "locals v" "m"; assumption }}
  unfold_at bounds [limits_def, origin_def, locals_def]"#
        ));
        if !self.signature.has_writes() {
            self.line("have unchanged \"m = h\" { assumption }\n  rewrite [unchanged]");
        }
        for k in 0..8 {
            self.line(format!(
                "have v{k} \"v {k} = r {k}\" {{ apply preserved_arg >> {{ assumption | arith }} }}"
            ));
        }
        self.line(format!(r#"have v30 "v 30 = r 30" {{ apply preserve >> {{ assumption | arith }} }}
  unfold_at h1 [code_image_def, installed_def, add_assoc]
  unfold_at h3 [admitted_def]
  have bound "r {len} < WORD" {{ assumption }}
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
  apply enter "Cmp 8 {len}" {{ assumption }}
  have cmp_pc "WADD (p + {start}) 4 = p + {branch}" {{ apply wadd_small >> arith }}
  rewrite [go_def, idx, v{len}, cmp_pc]
  apply enter "{test}" {{ assumption }}
  cases "r {len} <= i"
  {{ have select_pc "(if r {len} <= i then WADD (p + {branch}) {yes} else WADD (p + {branch}) {no}) = p + {end}" {{ apply take_yes {{ assumption }} {{ apply wadd_small >> arith }} }}
    rewrite [go_def, select_pc]"#));
        let state = State {
            regs: std::array::from_fn(|k| match k {
                0..=7 => format!("(r {k})"),
                8 => "i".into(),
                _ => format!("(v {k})"),
            }),
            flags: None,
            routes: String::new(),
            offsets: Default::default(),
            reads: Default::default(),
            equal: Default::default(),
            patterns: String::new(),
            heap: "m".into(),
        };
        self.phase = Phase::Finish;
        self.path(end / 4, state.clone())?;
        self.line("}");
        self.line(format!(r#"{{ have select_pc "(if r {len} <= i then WADD (p + {branch}) {yes} else WADD (p + {branch}) {no}) = p + {body}" {{ apply take_no {{ assumption }} {{ apply {forward} >> arith }} }}
    rewrite [go_def, select_pc]
    have inrange "i < r {len}" {{ arith }}"#));
        self.phase = Phase::Step;
        self.path(body / 4, state)?;
        self.line("}");
        self.line("qed");
        self.line("");
        self.line(format!(
            r#"theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> admitted R W r h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
  {setup}"#
        ));
        Ok(())
    }
    pub(super) fn resume(
        &mut self,
        i: usize,
        off: u32,
        cursor: &str,
        patterns: &str,
    ) -> Result<(), String> {
        if self.phase != Phase::Step || off as usize + self.header * 4 != i * 4 {
            return Err("unsupported backward edge".into());
        }
        if off != 0 {
            let dest = self.header * 4;
            let pc = i * 4;
            let disp = 0u64.wrapping_sub(u64::from(off));
            self.line(format!(
                r#"apply enter "Branch {disp}" {{ assumption }}
      have back "WADD (p + {pc}) {disp} = p + {dest}" {{ apply pc_back >> arith }}
      rewrite [go_def, back]"#
            ));
        }
        let same = if self.signature.has_writes() {
            ""
        } else {
            ", unchanged"
        };
        self.line(format!(
            r#"apply resume_at "tracked (initial r h) (stride r h) (limits r h)" "{cursor}" "f" "R" "W" "r"
      {{ apply h4 "{cursor}" >> arith }}
      {{ unfold [kept_def]; split
        {{ intro; ifs; apply preserved_arg >> assumption }}
        {{ intro; ifs; apply preserve >> assumption }} }}
      {{ simp [UPDATE_def] }}
      {{ apply next_visit "i" "locals v" "m"
        {{ assumption }}
        {{ simp [stride_def, locals_def, UPDATE_def{same}{patterns}]; repeat {{ ifs }}; conjs >> {{ arith | simp }} }}
        {{ simp [limits_def, origin_def, locals_def, UPDATE_def] >> {{ conjs >> {{ assumption | arith | simp }} }} }} }}"#
        ));
        Ok(())
    }
    pub(super) fn stop(&mut self, patterns: &str) {
        self.line(
            r#"unfold [expected_def]; exists "i"; exists "locals v"; exists "m"
      split { assumption }
      ifs; unfold [early_def, final_state_def, locals_def]"#,
        );
        if !patterns.is_empty() {
            self.line(format!("rewrite [locals_def{patterns}] | repeat {{ ifs }}"));
        }
        self.line("repeat { ifs }; simp [observed_def, UPDATE_def]; repeat { ifs }; conjs >> { { intro; ifs; apply preserve >> assumption } | arith }");
    }
}

impl Transfer {
    fn setup(self, signature: &Signature, skip: u32, start: usize) -> Result<String, String> {
        let Self {
            dst,
            src,
            len,
            to: target,
            from: origin,
        } = self;
        let span = src + 1;
        let cap = dst + 1;
        let mask = signature
            .write_set()
            .ok_or("no writable transfer destination")?;
        let to = signature.allows(Region(dst as usize))?;
        let from = signature.excludes(Region(src as usize));
        Ok(format!(
            r#"have loop_code "pair_block f p {dst} {src} {len} {target} {origin}"
  {{ unfold_at h1 [code_image_def, installed_def, add_assoc]
    unfold [pair_block_def, pair_body_def, pair_test_def]; conjs >> assumption }}
  have tail "f (p + 44) = Branch {skip}"
  {{ unfold_at h1 [code_image_def, installed_def, add_assoc]; assumption }}
  have dest "{target} + r {len} <= r {cap}"
  {{ unfold_at h3 [admitted_def]; {{ arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }} }}
  have source "{origin} + r {len} <= r {span}"
  {{ unfold_at h3 [admitted_def]; {{ arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }} }}
  apply checked_transfer "{mask}" "initial r h" "stride r h" "limits r h" "{dst}" "r {cap}" "{src}" "r {span}" "{len}" "{target}" "{origin}" "{skip}" "{start}"
  {{ arith }} {{ arith }} {{ arith }} {{ assumption }} {{ assumption }} {{ arith }} {{ arith }}
  {{ unfold_at h3 [admitted_def]; assumption }}
  {{ unfold_at h3 [admitted_def]; assumption }}
  {{ assumption }} {{ assumption }}
  {{ unfold_at h3 [admitted_def]; intro; {to} }}
  {{ unfold_at h3 [admitted_def]; intro1; intro1; {from} }}
  {{ unfold_at h3 [admitted_def]; assumption }}
  {{ unfold_at h3 [admitted_def]; assumption }}
  {{ intro; simp [initial_def, origin_def] }}
  {{ unfold [limits_def]; intro; assumption }}
  {{ unfold_at h3 [admitted_def]; intro; unfold [limits_def, origin_def]; conjs >> {{ assumption | arith [arith_zero_le] }} }}
  {{ intro; have dst_at "r {dst} + {target} + i = r {dst} + (i + {target})" {{ arith }}
    have src_at "r {src} + {origin} + i = r {src} + (i + {origin})" {{ arith }}
    rewrite [dst_at, src_at]; simp [stride_def] }}
  {{ intro; apply iteration >> assumption }}"#
        ))
    }
}
