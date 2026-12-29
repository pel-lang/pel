use super::{place, plain, Code, Fact, Goal, Insn, Node, Part, Writer};
use crate::flow::solve::{choice, conjunction};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Default)]
pub(super) struct Positions {
    sites: BTreeMap<usize, Site>,
    definitions: BTreeMap<String, usize>,
}

struct Site {
    block: usize,
    index: usize,
    branch: Option<String>,
}

impl Positions {
    pub(super) fn for_root(parts: &[Part], goal: Goal, named: bool) -> Self {
        let [part] = parts else {
            return Self::default();
        };
        let code = &part.code;
        if named
            || !matches!(goal, Goal::Proof | Goal::Apart)
            || part.system.is_some()
            || part.inner.is_some()
            || code.base != 0
            || !code.flat.is_empty()
            || !code.raw.is_empty()
            || code.placed.len() < 3
            || part.flow.order.iter().any(|&k| part.flow.repeats(k))
        {
            return Self::default();
        }
        Self::placed_sites(code).unwrap_or_default()
    }

    fn placed_sites(code: &Code) -> Option<Self> {
        let mut out = Self::default();
        out.definitions.insert("finish_offset".into(), code.own);
        let mut jumps = 0;
        for &k in &code.placed {
            let segment = &code.segments[&k];
            if segment.offset != 4 * out.sites.len()
                || !segment.passed.is_empty()
                || !segment.hops.is_empty()
                || segment.chain.is_some()
                || segment.table.is_some()
                || segment.code.is_empty()
            {
                return None;
            }
            if segment.offset != 0 {
                out.definitions.insert(format!("loc{k}"), segment.offset);
            }
            let mut order = 0;
            for (index, &op) in segment.code.iter().enumerate() {
                let at = segment.offset + index * 4;
                let distance = match op {
                    Insn::Bhs(d)
                    | Insn::Blo(d)
                    | Insn::Bne(d)
                    | Insn::Beq(d)
                    | Insn::Jump(d)
                    | Insn::Empty(_, d)
                    | Insn::Filled(_, d) => d as usize,
                    Insn::Movz(..)
                    | Insn::Movk(..)
                    | Insn::Movn(..)
                    | Insn::Mov(..)
                    | Insn::Cmp(..)
                    | Insn::Cmpi(..)
                    | Insn::Ret
                    | Insn::Add(..)
                    | Insn::Addi(..)
                    | Insn::Sub(..)
                    | Insn::Subi(..)
                    | Insn::Mul(..)
                    | Insn::High(..)
                    | Insn::Div(..)
                    | Insn::And(..)
                    | Insn::Or(..)
                    | Insn::Xor(..)
                    | Insn::Not(..)
                    | Insn::Masked(..)
                    | Insn::Fill(..)
                    | Insn::Field(..)
                    | Insn::Lslv(..)
                    | Insn::Lsrv(..)
                    | Insn::Reverse(..)
                    | Insn::Zeros(..)
                    | Insn::Spin(..)
                    | Insn::Spread(..)
                    | Insn::Slide(..)
                    | Insn::Share(..)
                    | Insn::Blend(..) => 4,
                    Insn::Select(_, _, _, n, _) if !matches!(n, 10 | 11) => 4,
                    _ => return None,
                };
                if distance == 0
                    || distance % 4 != 0
                    || !matches!(op, Insn::Ret) && at.checked_add(distance)? >= code.own
                {
                    return None;
                }
                let branch = (distance != 4).then(|| {
                    let name = format!("dst{k}_{order}");
                    order += 1;
                    jumps += 1;
                    out.definitions.insert(name.clone(), distance);
                    name
                });
                out.sites.insert(
                    at,
                    Site {
                        block: k,
                        index,
                        branch,
                    },
                );
            }
        }
        (jumps >= 2 && 4 * out.sites.len() == code.own).then_some(out)
    }

    fn origin_label(&self, at: usize) -> Option<String> {
        let site = self.sites.get(&at)?;
        (at > 4 * site.index).then(|| format!("loc{}", site.block))
    }

    pub(super) fn address(&self, at: usize) -> String {
        match self.origin_label(at) {
            None => place(at),
            Some(loc) => match 4 * self.sites[&at].index {
                0 => format!("(p + {loc})"),
                n => format!("(p + ({loc} + {n}))"),
            },
        }
    }

    pub(super) fn label(&self, at: usize) -> String {
        match self.sites.get(&at) {
            None => at.to_string(),
            Some(s) => format!("{}_{}", s.block, s.index),
        }
    }

    fn branch(&self, at: usize) -> Option<&str> {
        self.sites.get(&at)?.branch.as_deref()
    }

    pub(super) fn instruction(&self, at: usize, op: Insn) -> String {
        let Some(d) = self.branch(at) else {
            return op.term();
        };
        match op {
            Insn::Bhs(_) => format!("Bhs {d}"),
            Insn::Blo(_) => format!("Blo {d}"),
            Insn::Bne(_) => format!("Bne {d}"),
            Insn::Jump(_) => format!("Branch {d}"),
            Insn::Beq(_) => format!("Ext (Bcond 0 {d})"),
            Insn::Empty(n, _) => format!("Cbz {n} {d}"),
            Insn::Filled(n, _) => format!("Ext (Cbr 1 1 {n} {d})"),
            _ => op.term(),
        }
    }

    pub(super) fn distance(&self, at: usize, delta: u64) -> String {
        if delta != 4 {
            if let Some(name) = self.branch(at) {
                return name.into();
            }
        }
        delta.to_string()
    }

    fn lemma(&self, at: usize, to: usize) -> String {
        let prefix = if to == at + 4 { "ahead" } else { "jump" };
        format!("{prefix}{}", self.label(at))
    }

    pub(super) fn travel(&self, at: usize, to: usize) -> String {
        if self.sites.is_empty() {
            "apply wadd_small >> arith".into()
        } else {
            format!("apply {}; assumption", self.lemma(at, to))
        }
    }

    pub(super) fn limit(&self, n: usize) -> String {
        match self.sites.is_empty() {
            true => format!("p + {n} < WORD"),
            false => "p + finish_offset < WORD".into(),
        }
    }

    pub(super) fn space(&self) -> &'static str {
        match self.sites.is_empty() {
            true => "",
            false => "\n  have space \"p + finish_offset < WORD\" { unfold [finish_offset_def]; assumption }",
        }
    }

    pub(super) fn unfold(&self) -> impl Iterator<Item = String> + '_ {
        self.definitions.keys().map(|x| format!("{x}_def"))
    }

    pub(super) fn declarations(&self, code: &Code, out: &mut String) {
        for (name, value) in &self.definitions {
            writeln!(out, "define {name} = {value};").unwrap();
        }
        for (&at, site) in &self.sites {
            let op = code.segments[&site.block].code[site.index];
            let next =
                (!matches!(op, Insn::Ret | Insn::Jump(_)) || op == Insn::Jump(4)).then_some(4);
            let far = site.branch.as_ref().map(|name| self.definitions[name]);
            for delta in next.into_iter().chain(far) {
                let to = at + delta;
                let mut aliases = BTreeSet::new();
                aliases.extend(self.origin_label(at));
                aliases.extend(self.origin_label(to));
                if delta != 4 {
                    aliases.extend(site.branch.clone());
                }
                let rules = aliases
                    .iter()
                    .map(|a| format!("{a}_def"))
                    .collect::<Vec<_>>();
                let extra = if rules.is_empty() {
                    String::new()
                } else {
                    format!("unfold [{}]; ", rules.join(", "))
                };
                writeln!(out,"theorem {}: !p. p + finish_offset < WORD ==> WADD {} {} = {}\nproof intro; unfold_at h1 [finish_offset_def]; {extra}apply wadd_small >> arith qed",
                    self.lemma(at,to),self.address(at),self.distance(at,delta as u64),self.address(to)).unwrap();
            }
        }
    }
}

impl Writer<'_> {
    pub(super) fn merged(&self, k: usize) -> bool {
        let block = &self.flow.blocks[k];
        let simple = |t| match self.flow.node(t) {
            Node::Num(_) => true,
            Node::Arg(n) => n < crate::model::DIRECT,
            _ => false,
        };
        self.flow.rich
            && !self.positions.sites.is_empty()
            && block.cases.len() >= 2
            && block.cases.len() == block.entries.len()
            && block.cases.iter().all(|path| {
                path.claims.is_empty()
                    && path.inner.is_empty()
                    && !path.facts.is_empty()
                    && path
                        .facts
                        .iter()
                        .all(|&Fact(a, _, b)| simple(a) && simple(b))
            })
    }

    pub(super) fn merge_rules(&mut self, k: usize) {
        if !self.merged(k) {
            return;
        }
        let paths = &self.flow.blocks[k].cases;
        let predicate = choice(self.flow, paths, &plain);
        writeln!(self.out, "define merge{k} (r:num -> num) = {predicate};").unwrap();
        for (i, path) in paths.iter().enumerate() {
            let arm = conjunction(self.flow, path, &plain);
            let skip = "right; ".repeat(i);
            let turn = if i + 1 == paths.len() { "" } else { "left; " };
            writeln!(self.out,"theorem join{k}_{i}: !r. {arm} ==> merge{k} r\nproof intro; unfold [merge{k}_def]; {skip}{turn}conjs >> assumption qed").unwrap();
        }
    }
}
