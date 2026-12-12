use super::*;
use crate::lower::Place;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Branch {
    at: usize,
    line: u32,
    jump: &'static str,
    pub flip: bool,
    saved: usize,
    ranges: usize,
}

#[derive(Clone)]
pub(super) struct Back {
    head: usize,
    depth: usize,
    homes: Vec<(String, u8)>,
    line: u32,
}

fn changes(body: &[Stmt], vars: &mut BTreeSet<String>) {
    for stmt in body {
        match &stmt.kind {
            StmtKind::Assign(x, _) => {
                vars.insert(x.clone());
            }
            StmtKind::If(_, a, b) => {
                changes(a, vars);
                changes(b, vars);
            }
            StmtKind::While(_, _, _, inner) => changes(inner, vars),
            _ => {}
        }
    }
}

impl Generator<'_> {
    pub(super) fn branch(&mut self, scope: &mut Scope, test: &Expr) -> Res<Branch> {
        let ExprKind::Bin(op, a, b) = &test.kind else {
            return Err(format!("line {}: x86_64 needs a comparison", test.line));
        };
        let (a, b, same, flip) = match *op {
            "<" => (a, b, false, false),
            ">" => (b, a, false, false),
            ">=" => (a, b, false, true),
            "<=" => (b, a, false, true),
            "==" => (a, b, true, false),
            "!=" => (a, b, true, true),
            _ => {
                return Err(format!(
                    "line {}: x86_64 needs one comparison per branch",
                    test.line
                ))
            }
        };
        let left = self.expr(scope, a, &[])?;
        let right = self.expr(scope, b, &[left.reg])?;
        self.binary(57, "XCmp", left.reg, right.reg, "");
        let (jump, opcode, rel) = if same {
            ("XJne", 117, "=")
        } else {
            ("XJae", 115, "<")
        };
        let at = self.code.len();
        self.code.extend_from_slice(&[opcode, 0]);
        let split = if self.depth > 0 {
            "cases_simp"
        } else {
            "cases"
        };
        self.proof += &format!(
            "  apply xreach_go; rewrite [{}]; unfold [xgo_def]\n  \
             {split} \"{} {rel} {}\"\n  {{ simp [w{at}_2]\n",
            self.fetch(at),
            left.term,
            right.term
        );
        Ok(Branch {
            at,
            line: test.line,
            jump,
            flip,
            saved: self.updates.len(),
            ranges: self.ranges.len(),
        })
    }

    pub(super) fn otherwise(&mut self, branch: Branch) -> Res<()> {
        let Branch {
            at,
            line,
            jump,
            saved,
            ranges,
            ..
        } = branch;
        self.updates.truncate(saved);
        self.ranges.truncate(ranges);
        let target = self.code.len() - at;
        if target > 129 {
            return Err(format!(
                "line {line}: x86_64 short branch exceeds 127 bytes"
            ));
        }
        self.code[at + 1] = (target - 2) as u8;
        self.decode(at, &format!("{jump} {target}"));
        self.advance(at, 2);
        self.advance(at, target);
        self.proof += &format!("  }}\n  {{ simp [w{at}_{target}]\n");
        Ok(())
    }

    fn carry(&mut self, scope: &Scope, back: &Back) -> Res<()> {
        let mut moves = Vec::new();
        for (key, dst) in &back.homes {
            let src = scope
                .values
                .get(key)
                .ok_or_else(|| format!("line {}: missing loop variable {key}", back.line))?
                .reg;
            if src != *dst {
                moves.push((*dst, src));
            }
        }
        while !moves.is_empty() {
            if let Some(i) = moves
                .iter()
                .position(|(dst, _)| moves.iter().all(|(_, src)| src != dst))
            {
                let (dst, src) = moves.remove(i);
                self.mov(dst, src);
            } else {
                let temp = VOLATILE
                    .into_iter()
                    .find(|reg| {
                        scope.free(*reg, &[])
                            && !back.homes.iter().any(|(_, dst)| dst == reg)
                            && !moves.iter().any(|(_, src)| src == reg)
                    })
                    .ok_or_else(|| {
                        format!(
                            "line {}: x86_64 needs a free register for a loop swap",
                            back.line
                        )
                    })?;
                let value = moves[0].1;
                self.mov(temp, value);
                for (_, src) in &mut moves {
                    if *src == value {
                        *src = temp;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn again(&mut self, scope: &Scope) -> Res<()> {
        let Some(back) = self.back.take() else {
            return Err("x86_64 needs a return on every path".into());
        };
        self.carry(scope, &back)?;
        let at = self.code.len();
        let distance = at + 2 - back.head;
        if distance > 128 {
            return Err(format!(
                "line {}: x86_64 short loop branch exceeds 128 bytes",
                back.line
            ));
        }
        let offset = (back.head as u64).wrapping_sub(at as u64);
        self.code.extend_from_slice(&[235, (256 - distance) as u8]);
        self.decode(at, &format!("XJmp {offset}"));
        let start = pc(back.head);
        self.decoder += &format!(
            "  have back{at} \"WADD (p + {at}) {offset} = {start}\" {{ unfold [WADD_def]; apply arith_mod \"p + {at} + {offset}\" \"WORD\" \"1\" \"{start}\" {{ arith [WORD_def] }} {{ arith }} }}\n"
        );
        let advance = if self.outputs.len() == 2 {
            let views: String = self
                .updates
                .iter()
                .map(|(k, _)| format!(", keep{k}, put{k}"))
                .collect();
            format!("unfold [xloop_progress_def, xpair_bytes_def, xpair_words_def, regs_def, mpc_def, memory_def{views}]; simp [sq_put_def, UPDATE_def, view_def]")
        } else {
            "simp [xloop_progress_def, regs_def, mpc_def, memory_def, UPDATE_def, view_def]".into()
        };
        let mut indices = Vec::new();
        for (_, position) in &self.updates {
            if !indices.contains(&position) {
                indices.push(position);
            }
        }
        let mut progress = String::from(
            "{ apply all_next0 >> { assumption | arith | { simp [] } | \
             { ifs; { assumption | simp [] | arith | close } } | { each h; intro; close } } } | \
             { each h; intro; close }",
        );
        if indices.len() > 1 {
            progress += " | { each h; intro; ";
            for position in indices {
                progress += &format!("each_at \"{position}\" h; ");
            }
            progress += "close deep }";
        }
        self.proof += &format!(
            "  apply xreach_go; rewrite [{}]; simp [xgo_def, back{at}]\n  \
             apply xreach_here; {}right; {advance}\n  \
             conjs >> {{ assumption | arith | {{ apply diff_down; arith }} | {{ diffs; arith }} | {progress} | auto }}\n",
            self.fetch(at),
            "left; ".repeat(self.depth - back.depth)
        );
        self.back = Some(back);
        Ok(())
    }

    pub(super) fn iteration(
        &mut self,
        mut scope: Scope,
        test: &Expr,
        invariant: &[Expr],
        measure: &Expr,
        body: &[Stmt],
        tail: &[&Stmt],
    ) -> Res<()> {
        let depth = self.depth + 1;
        let mut changed = BTreeSet::new();
        changes(body, &mut changed);
        let mut homes = vec![];
        for key in changed {
            let Some(value) = scope.values.get(&key) else {
                continue;
            };
            let src = value.reg;
            let mut reg = src;
            if !scope.exclusive(&key, src) {
                reg = scope.reg(test, &[])?;
                self.mov(reg, src);
            }
            scope.values.insert(
                key.clone(),
                Value {
                    reg,
                    term: format!("(xr{depth} {reg})"),
                },
            );
            homes.push((key, reg));
        }
        let head = self.code.len();
        let mut facts = vec![format!("mpc t = {}", pc(head))];
        if !self.outputs.is_empty() {
            facts.extend([
                "loaded xprogram_machine (memory t) p".into(),
                "load 8 (memory t) (r 4) = load 8 h (r 4)".into(),
                "(!j. memory t j < 256)".into(),
                super::frame(&self.outputs, "memory t", "h"),
            ]);
        } else {
            facts.push("memory t = h".into());
        }
        let mut fixed = BTreeMap::new();
        for reg in [3u8, 4, 5, 12, 13, 14, 15] {
            fixed.insert(reg, format!("(r {reg})"));
        }
        let mut vars = HashMap::new();
        for (name, s) in &scope.slices {
            fixed.insert(s.base, format!("(r {})", s.base));
            fixed.insert(s.len, format!("(r {})", s.len));
            let actual = s.actual();
            let current = if s.writable && self.outputs.len() == 2 {
                let view = if s.wide { "xpair_words" } else { "xpair_bytes" };
                format!("({view} r (memory t) {} {})", s.base, s.len)
            } else if s.writable {
                s.at("(memory t)")
            } else {
                actual.clone()
            };
            vars.insert(name.clone(), Place::Value(current));
            vars.insert(format!("#old:{name}"), Place::Value(actual));
        }
        for (name, value) in &scope.values {
            let reg = value.reg;
            let term = if homes.iter().any(|(k, _)| k == name) {
                format!("(regs t {reg})")
            } else {
                fixed.insert(reg, value.term.clone());
                value.term.clone()
            };
            vars.insert(name.clone(), Place::Value(term));
        }
        let render = |expr| {
            let bound = crate::lower::rebuild(expr, &|e| match &e.kind {
                ExprKind::Old(x) => Some(Expr {
                    line: e.line,
                    kind: ExprKind::Var(format!("#old:{x}")),
                }),
                _ => None,
            });
            crate::lower::spec(&bound, &vars, false)
        };
        for e in invariant {
            facts.push(render(e)?);
        }
        facts.extend(
            fixed
                .into_iter()
                .map(|(reg, term)| format!("regs t {reg} = {term}")),
        );
        let variant = render(measure)?;
        let paired = self.outputs.len() == 2;
        let base = if paired {
            format!("take \"xinv{depth}\"; simp_at xinv{depth} [xpair_bytes_def, xpair_words_def, regs_def, mpc_def, memory_def, view_def]; simp [regs_def, mpc_def, memory_def]")
        } else {
            "simp [regs_def, mpc_def, memory_def, view_def]; intro".into()
        };
        self.proof += &format!(
            "  apply xfunction_loop \"\\t. {variant}\" \"\\t. {}\"\n  \
             {{ apply mach_induct; intro_as xr{depth} xz{depth} xc{depth} xp{depth} xm{depth} xn{depth} xv{depth}; {base}\n",
            facts.join(" /\\ ")
        );
        let prior = std::mem::take(&mut self.updates);
        let outer = self.back.take();
        self.depth = depth;
        if !self.outputs.is_empty() {
            let mem = self.memory();
            self.proof += &format!("  note exec_{mem} decode \"{mem}\"\n  have bytes_{mem} \"!j. {mem} j < 256\" {{ assumption }}\n  note mask_{mem} xstore_mask \"{mem}\"\n");
            if depth == 1 {
                self.proof += "  note mask_h xstore_mask \"h\"\n";
            }
        }
        self.has_loop = true;
        let branch = self.branch(&mut scope, test)?;
        let flip = branch.flip;
        let inner: Vec<_> = body.iter().collect();
        let back = Some(Back {
            head,
            depth,
            homes,
            line: test.line,
        });
        self.back = if flip { outer.clone() } else { back.clone() };
        self.block(scope.clone(), if flip { tail } else { &inner })?;
        self.otherwise(branch)?;
        self.back = if flip { back } else { outer.clone() };
        self.block(scope, if flip { &inner } else { tail })?;
        self.back = outer;
        self.depth -= 1;
        self.updates = prior;
        let views = if paired {
            "xpair_bytes_def, xpair_words_def, "
        } else {
            ""
        };
        self.proof += &format!("  }}\n  }}\n  {{ simp [xloop_entry_def, {views}regs_def, mpc_def, memory_def, UPDATE_def, view_def]; conjs >> {{ assumption | arith | {{ intro; arith }} | auto }} }}\n");
        Ok(())
    }
}
