use super::array::Wrapper;
use super::{address, answer, cell, place, plain, Part, Simulation, Writer, TRY};
use crate::arm::{input, seat, word, Insn, Reg, FRAME, FUEL, HALVES};
use crate::flow::{Claim, End, Fact, Node, Slot, Term};
use crate::model::{Cmp, Size};
use std::fmt::Write;

fn cellspot(low: &str, r: Reg) -> String {
    format!("({low} + {})", seat(r).unwrap_or_default().0)
}

impl Writer<'_> {
    pub(super) fn frame(&self) -> u64 {
        u64::from(self.code.frame)
    }

    pub(super) fn cells(&self) -> u64 {
        match self.arrays {
            true => u64::from(self.code.cells),
            false => self.frame(),
        }
    }

    pub(super) fn entries(&self, k: usize) -> Vec<(Term, Reg)> {
        let first = k == self.flow.order[0];
        let hidden = |x: Term| match self.flow.node(x) {
            Node::Arg(j) => first && self.flow.arrays().any(|a| a.0 == j),
            _ => false,
        };
        let segment = &self.code.segments[&k];
        let seats = segment.seats.iter().map(|(&r, &x)| (x, r));
        let entry = segment.entry.iter().map(|(&x, &r)| (x, r));
        let entry = entry.filter(|_| segment.seats.is_empty());
        seats.chain(entry).filter(|e| !hidden(e.0)).collect()
    }

    pub(super) fn lowered(&self, k: usize) -> bool {
        self.tall && self.code.frame > 0 && (self.sunk() || k != self.flow.order[0])
    }

    pub(super) fn base(&self) -> String {
        match self.code.frame {
            0 => "(r 31)".into(),
            n => format!("(DIFF (r 31) {n})"),
        }
    }

    pub(super) fn low(&self, k: usize) -> String {
        match self.lowered(k) {
            true => self.base(),
            false => "(r 31)".into(),
        }
    }

    pub(super) fn slot(&self, r: Reg) -> String {
        cellspot(&self.base(), r)
    }

    pub(super) fn kept_at(&self, r: Reg, state: &str, under: &str) -> String {
        match r {
            FRAME..FUEL => format!("load 8 {under} {}", self.slot(r)),
            HALVES.. => format!("load 4 {under} {}", self.slot(r)),
            _ => cell(state, r),
        }
    }

    pub(super) fn held(&self, r: Reg) -> String {
        match r {
            FRAME..FUEL => format!("load 8 deep {}", self.slot(r)),
            HALVES.. => format!("load 4 deep {}", self.slot(r)),
            _ => cell("u", r),
        }
    }

    pub(super) fn tables(&self) -> Vec<usize> {
        super::local::tables(self.outer)
    }

    fn parameters(&self) -> impl Iterator<Item = String> {
        let byte = self.positions.byte.map(|_| plain(Slot::Arg(super::FORMAL)));
        let tables = self.tables().into_iter().map(|k| format!("table{k}"));
        byte.into_iter().chain(tables)
    }

    pub(super) fn addresses(&self) -> String {
        self.parameters().map(|x| format!(" {x}")).collect()
    }

    pub(super) fn spots(&self) -> String {
        self.parameters().map(|x| format!(" ({x}:num)")).collect()
    }

    pub(super) fn ghosts(&self) -> String {
        let first = match self.tall {
            true => " (H:num -> bool) (G:num -> num)",
            false => "",
        };
        first.to_string() + &self.spots()
    }

    pub(super) fn frames(&self) -> &'static str {
        match self.tall {
            true => " H G",
            false => "",
        }
    }

    pub(super) fn ghost(&self) -> String {
        self.frames().to_string() + &self.addresses()
    }

    pub(super) fn given(&self) -> String {
        let first = match self.tall {
            true => " \"H\" \"G\"",
            false => "",
        };
        let args = self.parameters().map(|x| format!(" \"{x}\""));
        first.to_string() + &args.collect::<String>()
    }

    pub(super) fn more(&self) -> &'static str {
        if self.tall {
            " (deep:num -> num)"
        } else {
            ""
        }
    }

    pub(super) fn veiled(&self, under: &str, memory: &str) -> String {
        match self.tall {
            true => format!("(veil H {under} {memory})"),
            false => memory.into(),
        }
    }

    pub(super) fn accepted(&self) -> String {
        match self.data.blocks.is_empty() {
            true => "admitted".into(),
            false => format!("granted{}", self.addresses()),
        }
    }

    pub(super) fn unlocked(&self) -> &'static str {
        match self.data.blocks.is_empty() {
            true => "admitted_def",
            false => "granted_def",
        }
    }

    pub(super) fn opened(&self) -> String {
        match self.private {
            Some(tag) if self.arrays => format!("hold{tag}_def"),
            Some(tag) if self.sunk() => format!("hold{tag}_def, need{tag}_def"),
            Some(tag) => format!("need{tag}_def"),
            None => self.unlocked().into(),
        }
    }

    pub(super) fn measured(&self, regs: &str) -> Option<String> {
        let measure = self.flow.measure?;
        Some(self.flow.show(measure, &|slot| match slot {
            Slot::Arg(j) => format!("({})", cell(regs, input(j))),
            slot => plain(slot),
        }))
    }

    pub(super) fn depth(&self) -> String {
        let depth = self.code.depth;
        match self.measured("r").filter(|_| depth.unit > 0) {
            Some(m) => format!("({} * {m} + {})", depth.unit, depth.base),
            None => depth.base.to_string(),
        }
    }

    pub(super) fn rest(&self) -> String {
        let (depth, frame) = (self.code.depth, self.frame());
        match self.measured("r").filter(|_| depth.unit > 0) {
            Some(m) => format!("({} * {m} + {})", depth.unit, depth.base - frame),
            None => (depth.base - frame).to_string(),
        }
    }

    pub(super) fn past(&self) -> Option<String> {
        let (own, next) = (self.measured("r")?, self.measured("n")?);
        let tag = self.private?;
        Some(format!("(!(I:num -> bool) (n:num -> num) z c (g:num -> num) (m:num -> num) nf vf. {next} < {own} ==> need{tag} I g{} R W n m ==> returns f R W (Mach n z c p (veil I g m) nf vf) (done{tag} I g n m))", self.addresses()))
    }

    pub(super) fn basics(&self) -> String {
        let more = usize::from(self.flow.measure.is_some()) + usize::from(self.woven());
        " { assumption }".repeat(3 + more + usize::from(self.positions.byte.is_some()))
    }

    pub(super) fn grounds(&self) -> Vec<String> {
        if !self.arrays {
            return self.raw_grounds();
        }
        let (rest, base, frame, cells) = (self.rest(), self.base(), self.frame(), self.cells());
        let own = self.guarded_room();
        vec![
            format!("have beneath \"roomy {own} {base} {rest}\" {{ assumption }}"),
            format!("have nested \"roomy {own} {base} {rest}\" {{ assumption }}; unfold_at nested [roomy_def]"),
            format!("have even \"MOD {base} 16 = 0\" {{ assumption }}"),
            format!("have cellar \"usable H R W {base} {cells}\" {{ assumption }}"),
            format!("have joint \"{base} + {frame} = r 31\" {{ assumption }}"),
            "have peak \"r 31 < WORD\" { assumption }".into(),
        ]
    }

    pub(super) fn near(&mut self, m: &mut Simulation, i: usize, at: usize, (d, n): (Reg, u16)) {
        let (base, value) = (self.base(), format!("(r {d})"));
        let spot = match n {
            0 => base.clone(),
            n => format!("({base} + {n})"),
        };
        self.line(format!("have near{i} \"WADD {base} {n} = {value}\" {{ have seat \"placed {value} {spot}\" {{ assumption }}; unfold_at seat [placed_def]; have flat \"WADD {base} {n} = {base} + {n}\" {{ apply wadd_small >> arith }}; arith }}"));
        self.line(format!(
            "apply enter \"{}\" {{ assumption }}",
            Insn::Near(d, n).term()
        ));
        self.advance(at, at + 4, &format!(", near{i}"), m);
        m.write(d, value);
        m.entry[d as usize] = false;
    }

    pub(super) fn raw_grounds(&self) -> Vec<String> {
        let (depth, rest, base, frame) = (self.depth(), self.rest(), self.base(), self.frame());
        let own = self.guarded_room();
        let quoted = own
            .split(' ')
            .map(|x| format!("\"{x}\" "))
            .collect::<String>();
        let mut out = vec![format!(
            "have tract \"roomy {own} (r 31) {depth}\" {{ assumption }}"
        )];
        if frame > 0 {
            out.push(format!("have halves \"roomy {own} {base} {rest} /\\ usable {own} {base} {frame} /\\ {base} + {frame} = r 31\" {{ apply roomy_part {quoted}\"r 31\" \"{depth}\" \"{frame}\" >> {{ assumption | arith | simp }} }}"));
            out.push("cases halves".into());
            out.push(format!(
                "have beneath \"roomy {own} {base} {rest}\" {{ assumption }}"
            ));
            out.push(
                "have nested \"roomy OWN BASE REST\" { assumption }; unfold_at nested [roomy_def]"
                    .replace("OWN", own)
                    .replace("BASE", &base)
                    .replace("REST", &rest),
            );
            out.push(format!("have even \"MOD {base} 16 = 0\" {{ assumption }}"));
        }
        out.push(
            "have reach \"roomy OWN (r 31) DEPTH\" { assumption }; unfold_at reach [roomy_def]"
                .replace("OWN", own)
                .replace("DEPTH", &depth),
        );
        out.push("have peak \"r 31 < WORD\" { assumption }".into());
        out
    }

    pub(super) fn leave(
        &mut self,
        tag: usize,
        m: &Simulation,
        value: &str,
        memory: &str,
        proofs: &str,
        frame: &str,
    ) {
        let rules = m.rules();
        let mut calm = "{ ifs >> { arith | { apply saved >> assumption } } } | { apply saved >> assumption } | { rewrite [AWAYselect_no]; apply saved >> assumption }".to_string();
        if self.manner.fueled() {
            calm.push_str(&m.soft());
        }
        let mut away = String::new();
        for (r, on) in [(30, self.code.linked), (31, self.code.frame > 0)] {
            if on {
                calm = format!("cases \"j = {r}\" {{ have same \"j = {r}\" {{ assumption }}; rewrite [same]; simp }} {{ have away{r} \"~(j = {r})\" {{ assumption }}; {{ {calm} }} }}");
                away.push_str(&format!("away{r}, "));
            }
        }
        let calm = calm.replace("AWAY", &away);
        let (done, give) = match self.arrays {
            true => (format!("over{tag}"), format!("yield{tag}")),
            false => (format!("done{tag}"), format!("give{tag}")),
        };
        self.line(format!("unfold [{done}_def]; exists \"{value}\"; exists \"{memory}\"; exists \"{}\"; split\n  {{ simp [settles_def, UPDATE_def{rules}] >> {{ conjs >> {{ assumption | arith | simp | {{ rewrite [UPDATE_def{rules}] }} | {{ intro; {{ {calm} }} }} }} }} }}\n  {{ split {{ assumption }} {{ unfold [{give}_def]; conjs >> {{ {proofs}assumption | {frame}{{ intro; arith }} | simp }} }} }}", m.deep));
    }

    pub(super) fn ground(&mut self, k: usize, m: &mut Simulation) {
        let low = self.low(k);
        for text in self.grounds() {
            self.line(text);
        }
        self.line("have upper \"still H (r 31) deep G\" { assumption }");
        self.line(format!("have g31 \"u 31 = {low}\" {{ assumption }}"));
        m.regs[31] = low;
        m.entry[31] = true;
        m.held[31] = !self.flow.glides.is_empty();
        m.deep = "deep".into();
        for (&x, &r) in &self.code.segments[&k].entry {
            if seat(r).is_some() {
                let text = self.flow.show(x, &plain);
                self.out.push_str(&format!(
                    "  have cell{r} \"{} = {text}\" {{ assumption }}\n",
                    self.held(r)
                ));
                m.cells.insert(r, text);
            }
        }
    }

    pub(super) fn shift(&mut self, m: &mut Simulation, i: usize, at: usize, op: Insn, n: u16) {
        if self.quiet() {
            return self.rise(m, i, at, n);
        }
        let (base, frame) = (self.base(), self.frame());
        let from = m.regs[31].clone();
        let above = |left: u64| match left {
            0 => base.clone(),
            left if left == frame => "(r 31)".into(),
            left => format!("({base} + {left})"),
        };
        let left = (0..=frame).find(|&k| above(k) == from).unwrap_or(0);
        let lower = matches!(op, Insn::Lower(_));
        let value = match lower {
            true => above(left - u64::from(n)),
            false => above(left + u64::from(n)),
        };
        let whole = u64::from(n) == frame;
        self.line(match (lower, whole) {
            (true, true) => format!("have rest{i} \"WSUB (r 31) {n} = {base}\" {{ apply checked_sub >> {{ assumption | arith }} }}"),
            (true, false) => format!("have rest{i} \"WSUB {from} {n} = {value}\" {{ have flat \"WSUB {from} {n} = DIFF {from} {n}\" {{ apply checked_sub >> arith }}; have part \"{from} = {n} + DIFF {from} {n}\" {{ apply diff_spec; arith }}; arith }}"),
            (false, _) => format!("have rest{i} \"WADD {from} {n} = {value}\" {{ have flat \"WADD {from} {n} = {from} + {n}\" {{ apply wadd_small >> arith }}; arith }}"),
        });
        self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
        self.advance(at, at + 4, &format!(", rest{i}"), m);
        m.regs[31] = value;
        if lower && !m.order.contains(&31) {
            m.order.push(31);
        }
    }

    fn reads(&self, m: &Simulation) -> String {
        format!("{{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{}] >> {{ assumption | arith }} }} | simp }}", m.rules())
    }

    pub(super) fn push(&mut self, m: &mut Simulation, i: usize, at: usize, (d, n): (Reg, Reg)) {
        let (base, frame, value) = (self.base(), self.cells(), m.read(n));
        let (off, reads, next) = (8 * (d - FRAME), self.reads(m), format!("deep{i}"));
        self.line(format!("apply push_cell \"{n}\" \"{off}\" \"{base}\" \"{frame}\" \"{value}\" \"{}\" {{ assumption }} {reads} {reads} {{ assumption }} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} {{ apply wadd_small >> arith }}", place(at + 4)));
        let old = std::mem::replace(&mut m.deep, next.clone());
        self.line(format!(
            "intro_as \"{next}\"; take \"cell{i}\"; take \"near{i}\"; take \"tame{i}\""
        ));
        for (&r, text) in m.cells.iter().filter(|(&r, _)| r != d) {
            let spot = cellspot(&base, r);
            self.out.push_str(&format!("  have cell{i} \"load 8 {next} {spot} = {text}\" {{ have moved \"load 8 {next} {spot} = load 8 {old} {spot}\" {{ apply cell_stays \"{old}\" \"{next}\" \"{base} + {off}\" {{ assumption }} {{ arith }} }}; have before \"load 8 {old} {spot} = {text}\" {{ assumption }}; rewrite [moved]; assumption }}\n"));
        }
        self.line(format!("have upper \"still H (r 31) {next} G\" {{ apply still_push \"{old}\" \"{next}\" \"G\" \"H\" \"r 31\" \"{base} + {off}\" {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} }}"));
        m.cells.insert(d, value.clone());
        m.write(d, value);
    }

    pub(super) fn pull(&mut self, m: &mut Simulation, at: usize, (d, n): (Reg, Reg)) {
        let (base, frame, value) = (self.base(), self.cells(), m.read(n));
        let (off, reads) = (8 * (n - FRAME), self.reads(m));
        self.line(format!("apply pull_cell \"{d}\" \"{off}\" \"{base}\" \"{frame}\" \"{value}\" \"{}\" {{ assumption }} {reads} {{ assumption }} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} {{ apply wadd_small >> arith }}", place(at + 4)));
        m.write(d, value);
    }

    pub(super) fn stored(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        (d, t): (Reg, Reg),
        (raw, value): (&str, &str),
    ) {
        let (base, frame) = (self.base(), self.cells());
        let (off, width) = seat(d).unwrap_or_default();
        let (reads, next, to) = (self.reads(m), format!("deep{i}"), place(at + 4));
        let pc = "{ apply wadd_small >> arith }";
        self.line(match width {
            8 => format!("apply push_cell \"{t}\" \"{off}\" \"{base}\" \"{frame}\" \"{value}\" \"{to}\" {{ assumption }} {reads} {reads} {{ {TRY} | {{ unfold [WORD_def]; {TRY} }} }} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} {pc}"),
            _ => {
                let read = self.fetched(m, true, t, raw);
                format!("apply push_half \"{t}\" \"{off}\" \"{base}\" \"{frame}\" \"{raw}\" \"{value}\" \"{to}\" {{ assumption }} {reads} {read} {TRY} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} {pc}")
            }
        });
        let old = std::mem::replace(&mut m.deep, next.clone());
        self.line(format!(
            "intro_as \"{next}\"; take \"cell{i}\"; take \"near{i}\"; take \"tame{i}\""
        ));
        m.cells.retain(|&r, _| {
            let (a, w) = seat(r).unwrap_or_default();
            a + w <= off || off + width <= a
        });
        for (&r, text) in &m.cells {
            let (spot, w) = (cellspot(&base, r), seat(r).unwrap_or_default().1);
            self.out.push_str(&format!("  have cell{i} \"load {w} {next} {spot} = {text}\" {{ have moved \"load {w} {next} {spot} = load {w} {old} {spot}\" {{ apply slot_stays \"{w}\" \"{width}\" \"{old}\" \"{next}\" \"{base} + {off}\" {{ assumption }} {{ arith }} }}; have before \"load {w} {old} {spot} = {text}\" {{ assumption }}; rewrite [moved]; assumption }}\n"));
        }
        self.line(format!("have upper \"still H (r 31) {next} G\" {{ apply still_slot \"{width}\" \"{old}\" \"{next}\" \"G\" \"H\" \"r 31\" \"{base} + {off}\" {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} }}"));
        m.cells.insert(d, value.to_string());
        if d < HALVES {
            m.write(d, value.to_string());
        }
    }

    pub(super) fn seated(
        &mut self,
        m: &mut Simulation,
        at: usize,
        (t, d, kind): (Reg, Reg, u8),
        (own, value): (&str, &str),
    ) {
        let (base, frame, to) = (self.base(), self.cells(), place(at + 4));
        let (off, width) = seat(d).unwrap_or_default();
        let (reads, pc) = (self.reads(m), "{ apply wadd_small >> arith }");
        self.line(match width {
            8 => format!("apply pull_cell \"{t}\" \"{off}\" \"{base}\" \"{frame}\" \"{value}\" \"{to}\" {{ assumption }} {reads} {{ assumption }} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} {pc}"),
            _ => format!("apply pull_half \"{kind}\" \"{t}\" \"{off}\" \"{base}\" \"{frame}\" \"{own}\" \"{value}\" \"{to}\" {{ assumption }} {reads} {{ assumption }} {{ simp }} {{ simp }} {{ simp [aldv_def, asx_def, WORD_def, pow2_num, pow2_def]; {{ {TRY} | ifs >> {TRY} }} }} {{ {TRY} | {{ unfold [WORD_def]; {TRY} }} }} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }} {pc}"),
        });
        m.write(t, value.to_string());
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn unveil(
        &mut self,
        m: &Simulation,
        i: impl std::fmt::Display,
        base: usize,
        len: &str,
        k: &str,
        size: Size,
        value: Option<String>,
    ) -> String {
        let (spot, width) = (address(base, k), size.bytes());
        let (deep, memory) = (&m.deep, &m.memory);
        let rbase = word(base);
        let far = format!("have far{i} \"clear H ({rbase}) ({len})\" {{ assumption }}");
        let near = match (k, size) {
            ("0", Size::Byte) => format!("have out{i} \"~H ({rbase})\" {{ have raw \"~H ({rbase} + 0)\" {{ apply clear_at \"H\" \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}; unfold_at raw [add_zero]; assumption }}"),
            (_, Size::Byte) => format!("have out{i} \"~H {spot}\" {{ apply clear_at \"H\" \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}"),
            ("0", _) => format!("have out{i} \"clear H {spot} {width}\" {{ apply clear_head \"H\" \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}"),
            _ => format!("have out{i} \"clear H {spot} {width}\" {{ apply clear_part \"H\" \"{rbase}\" \"{len}\" >> {{ assumption | arith }} }}"),
        };
        let (left, right, rule) = match (size, value) {
            (Size::Byte, None) => (
                format!("veil H {deep} {memory} {spot}"),
                format!("{memory} {spot}"),
                "veil_out",
            ),
            (_, None) => (
                format!("load {width} (veil H {deep} {memory}) {spot}"),
                format!("load {width} {memory} {spot}"),
                "veil_load",
            ),
            (Size::Byte, Some(v)) => (
                format!("put (veil H {deep} {memory}) {spot} {v}"),
                format!("veil H {deep} (put {memory} {spot} {v})"),
                "veil_put",
            ),
            (_, Some(v)) => (
                format!("store {width} (veil H {deep} {memory}) {spot} {v}"),
                format!("veil H {deep} (store {width} {memory} {spot} {v})"),
                "veil_store",
            ),
        };
        self.line(format!(
            "{far}\n  {near}\n  have unveil{i} \"{left} = {right}\" {{ apply {rule}; assumption }}"
        ));
        format!(", unveil{i}")
    }

    pub(super) fn agreement(&mut self, tag: usize, ends: &str, names: &str, formals: &str) {
        if self.arrays {
            self.hold(tag, ends, names, formals);
        }
        let mut needs = vec![self.guarded_entry()];
        if !self.top {
            needs.push("r 30 < WORD".into());
        }
        needs.push(format!(
            "roomy {} (r 31) {}",
            self.guarded_room(),
            self.depth()
        ));
        if self.quiet() {
            needs.push("houses Z H".into());
        }
        needs.push("tame H G".into());
        for b in self.outer.signature.placed() {
            let len = self.outer.signature.room(b.region);
            needs.push(format!("clear H ({}) ({len})", word(b.region.0)));
        }
        writeln!(
            self.out,
            r#"
define need{tag} (H:num -> bool) (G:num -> num){} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};
define give{tag} (r:num -> num) (h:num -> num) {formals}(after:num -> num) = {};
define done{tag} (H:num -> bool) (G:num -> num) (r:num -> num) (h:num -> num) s = ?{names} m (g:num -> num). settles s (\u. {ends}) (veil H g m) (r 30) /\ still H (r 31) g G /\ give{tag} r h {names} m;"#,
            self.spots(),
            needs.join(" /\\ "),
            self.offered().join(" /\\ "),
        )
        .unwrap();
        self.level(tag, ends);
        self.inner_hold(tag);
    }

    pub(super) fn offered(&self) -> Vec<String> {
        if !self.arrays {
            let mut facts = self.promised();
            if !self.behavior.finish.is_empty() {
                facts.push(self.behavior.finish.clone());
            }
            return facts;
        }
        let mut out = if self.top {
            self.outer.clauses()
        } else {
            let claims = self.flow.ensures.iter();
            let mut facts = claims
                .map(|c| self.flow.announce(c, &plain))
                .collect::<Vec<_>>();
            facts.push(match self.outer.signature.write_set() {
                Some(mask) => format!("live {mask} h after"),
                None => "(after = h)".into(),
            });
            facts
        };
        if !self.behavior.finish.is_empty() {
            let names = (0..self.flow.answers)
                .map(|k| plain(Slot::Answer(k)))
                .collect::<Vec<_>>();
            out.push(format!(
                "{} r h {} after",
                self.behavior.local,
                names.join(" ")
            ));
        }
        out
    }

    pub(super) fn start(&mut self, tag: usize) -> Result<(), String> {
        let first = self.flow.order[0];
        let size = self.code.own;
        let (tables, spots) = (self.addresses(), self.spots());
        let open = format!(
            "have allowed \"need{tag} H G{tables} R W r h\" {{ assumption }}\n  unfold_at allowed [need{tag}_def]"
        );
        let next = self.measured("i");
        let past = match &next {
            Some(next) => format!(" {{ intro_as \"I\" \"i\" \"z1\" \"c1\" \"g1\" \"m1\" \"nf1\" \"vf1\"; take \"less\"; take \"given\"; note next smaller \"{next}\"; apply next >> {{ arith | assumption | simp }} }}"),
            None => String::new(),
        };
        let given = self.given().replace(" \"H\" \"G\"", "");
        let held = " { assumption }".repeat(3 + usize::from(self.woven()));
        let go = |cover: &str, state: &str, memory: &str| {
            format!("apply go{first} \"f\" \"R\" \"W\" \"{cover}\" \"G\"{given} \"{state}\" \"{memory}\" \"p\"{held}{past}")
        };
        let body = if self.arrays {
            let Wrapper {
                before,
                after,
                arrive,
                known,
            } = self.wrap(tag)?;
            let given = format!(" {TRY}").repeat(known);
            let run = go("K", "q", "e");
            format!("{open}\n{before}  {{ {run}{given} {arrive} }}\n{after}")
        } else {
            let known = self.known(first).texts(self.flow, &plain).len();
            let count = self.code.segments[&first].entry.len() + self.kept().len();
            let given = format!(" {TRY}").repeat(known);
            let arrive = " { simp }".repeat(count);
            let run = go("H", "r", "h");
            let initial = self.start_execution();
            format!("{open}\n  {run}{given} {{ apply arrive{first}{initial}{arrive} {{ intro; simp }} {{ simp }} {{ apply still_same; assumption }} }}\n")
        };
        let whole = self.whole();
        let turns = self.manner.turns();
        let more = "intro1; ".repeat(self.tables().len());
        let need = format!("need{tag} H G{tables} R W r h ==>");
        let end = format!("returns f R W (Mach r z c p (veil H G h) nf vf) (done{tag} H G r h)");
        let statement = format!("theorem run{tag}: !f R W (H:num -> bool) (G:num -> num){spots} (r:num -> num) z c p (h:num -> num) nf vf.\n  {whole} ==> p + {size} < WORD ==> {need}\n  {end}");
        let Some(own) = self.measured("r") else {
            writeln!(self.out, "\n{statement}\nproof\n  intro\n  {body}qed").unwrap();
            return Ok(());
        };
        writeln!(
            self.out,
            r#"
theorem deep{tag}: !f R W{spots} p. {whole} ==> p + {size} < WORD ==>
  (!n (H:num -> bool) (r:num -> num) z c (G:num -> num) (h:num -> num) nf vf. {own} = n ==> {need} {end})
proof
  {turns}{more}intro1; intro1; intro1; intro1; take "whole_f"; take "room_p"
  apply wf_induct; intro_as "n"; take "smaller"; intro
  {body}qed

{statement}
proof
  intro; note all deep{tag} "f" "R" "W"{given} "p"; apply all "{own}" >> {{ assumption | simp }}
qed"#
        )
        .unwrap();
        Ok(())
    }

    pub(super) fn embark(&mut self, bound: u64) {
        let tag = self.private.expect("a stack proof has a tag");
        let base = place(self.code.base);
        let n = self.code.size;
        let area = format!("(byte_in (DIFF (r 31) {bound}) {bound})");
        let mut clears = String::new();
        for b in self.outer.signature.placed() {
            let (a, len) = (b.region.0, self.outer.signature.room(b.region));
            let ra = word(a);
            writeln!(clears, "  have clear{a} \"clear {area} ({ra}) ({len})\" {{ apply below_clear; assumption }}").unwrap();
        }
        let ends = self.ends().join(" /\\ ");
        let given = self.outer.admitted();
        let given = match given.contains("r 30 < WORD") {
            true => given,
            false => format!("{given} /\\ r 30 < WORD"),
        };
        let after = format!("(veil {area} g m)");
        let promise = self.outer.published(&self.outer.clauses());
        let ended = super::system::published(self.flow);
        let (formals, names) = (ended.formals, ended.names);
        let given_names = ended.given;
        let (lead, tables) = (self.lead(), self.addresses());
        writeln!(
            self.out,
            "\ndefine need0{} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {given};",
            self.spots()
        )
        .unwrap();
        let text = format!(
            r#"define give0 (r:num -> num) (h:num -> num) (answer:num) {formals}(after:num -> num) = {promise};
define done0 (r:num -> num) (h:num -> num) s = ?v {names} m. settles s (\u. {ends}) m (r 30) /\ give0 r h v {names} m;

theorem settled: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> bells Y p ==> need0{tables} R W r h ==>
  returns f R W (Mach r z c {base} h nf vf) (done0 r h)
proof
  intro
  have allowed "need0{tables} R W r h" {{ assumption }}
  unfold_at allowed [need0_def]
{clears}  have full "roomy {area} R W (r 31) {bound}"
  {{ unfold [roomy_def]; split {{ assumption }} {{ split {{ assumption }} {{ split {{ assumption }} {{ apply below_usable >> assumption }} }} }} }}
  have less "roomy {area} R W (r 31) {depth}" {{ apply roomy_less "{area}" "R"  "W" "r 31" "{bound}" {{ assumption }} {{ arith }} }}
  have mild "tame {area} h" {{ apply below_tame; assumption }}
  have ready "need{tag} {area} h{tables} R W r h" {{ unfold [need{tag}_def]; conjs >> {TRY} }}
  have ran "returns f R W (Mach r z c {base} (veil {area} h h) nf vf) (done{tag} {area} h r h)" {{ have face "meets{tag} {lead}f {base}" {{ apply placed{tag} >> assumption }}; unfold_last [meets{tag}_def]; apply face >> assumption }}
  have plain "veil {area} h h = h" {{ apply veil_self }}
  unfold_at ran [plain]
  apply acts_follow "done{tag} {area} h r h" {{ assumption }}
  intro
  have over "done{tag} {area} h r h t" {{ assumption }}
  unfold_at over [done{tag}_def]
  have down "?u x1 x2 x3 x4. t = Mach u x1 x2 (r 30) {after} x3 x4 /\ {ends}" {{ apply landed "t" "\u. {ends}" "{after}" "r 30"; assumption }}
  cases down
  have shape "t = Mach u x1 x2 (r 30) {after} x3 x4" {{ assumption }}
  have gave "give{tag} r h v {names} m" {{ assumption }}
  unfold_at gave [give{tag}_def]
  rewrite [shape]; apply acts_leave
  unfold [done0_def]; exists "v"; {given_names}exists "{after}"
  split {{ rewrite [settles_def]; conjs >> {{ assumption | arith | simp }} }}
  unfold [give0_def]; exists "m"
  split {{ intro; apply veil_out; assumption }}
  conjs >> {{ assumption | arith | simp | {{ apply live_frame; assumption }} | {TRY} }}
qed"#,
            depth = self.depth(),
        );
        let text = self.data.filled(&text);
        writeln!(self.out, "{text}").unwrap();
        let tables = self.data.filled(&self.addresses());
        writeln!(
            self.out,
            r#"
theorem run0: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> bells Y p ==> need0{tables} R W r h ==>
  returns f R W (Mach r z c p h nf vf) (done0 r h)
proof
  intro
  apply settled >> assumption
qed"#
        )
        .unwrap();
    }

    pub(super) fn settle(&mut self, bound: u64) {
        let installation = self.data.installation();
        let tag = self.private.expect("a stack proof has a tag");
        let (name, given) = ("implements", self.accepted());
        let (lead, tables, opened) = (self.lead(), self.addresses(), self.unlocked());
        let base = place(self.code.base);
        let n = self.code.size;
        let area = format!("(byte_in (DIFF (r 31) {bound}) {bound})");
        let count = self.flow.answers;
        let names = (0..count).map(answer).collect::<Vec<_>>();
        let mut clears = String::new();
        for b in self.outer.signature.placed() {
            let (a, len) = (b.region.0, self.outer.signature.room(b.region));
            let ra = word(a);
            writeln!(clears, "  have clear{a} \"clear {area} ({ra}) ({len})\" {{ apply below_clear; assumption }}").unwrap();
        }
        let ends = self.ends().join(" /\\ ");
        let shown = names.join(" ");
        let mut out = String::new();
        for v in &names {
            write!(out, "exists \"{v}\"; ").unwrap();
        }
        let after = format!("(veil {area} g m)");
        let second = match count {
            1 => String::new(),
            _ => "  split { rewrite [second_def]; conjs >> assumption }\n".into(),
        };
        let open = match count {
            1 => "expected_def, promises_def",
            _ => "expected_def",
        };
        let text = format!(
            r#"
theorem {name}: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  {installation} f p ==> p + {n} < WORD ==> {given} R W r h ==>
  returns f R W (Mach r z c {base} h nf vf) (expected r h)
proof
  intro
  have allowed "{given} R W r h" {{ assumption }}
  unfold_at allowed [{opened}]
{clears}  have full "roomy {area} R W (r 31) {bound}"
  {{ unfold [roomy_def]; split {{ assumption }} {{ split {{ assumption }} {{ split {{ assumption }} {{ apply below_usable >> assumption }} }} }} }}
  have less "roomy {area} R W (r 31) {}" {{ apply roomy_less "{area}" "R" "W" "r 31" "{bound}" {{ assumption }} {{ arith }} }}
  have mild "tame {area} h" {{ apply below_tame; assumption }}
  have ready "need{tag} {area} h{tables} R W r h" {{ unfold [need{tag}_def]; conjs >> {TRY} }}
  have parts "meets{tag} {lead}f {base}" {{ apply placed{tag} >> assumption }}
  unfold_last [meets{tag}_def]
  have ran "returns f R W (Mach r z c {base} (veil {area} h h) nf vf) (done{tag} {area} h r h)" {{ apply parts >> assumption }}
  have plain "veil {area} h h = h" {{ apply veil_self }}
  unfold_at ran [plain]
  apply follow "done{tag} {area} h r h" {{ assumption }}
  intro
  have over "done{tag} {area} h r h t" {{ assumption }}
  unfold_at over [done{tag}_def]
  have down "?u x1 x2 x3 x4. t = Mach u x1 x2 (r 30) {after} x3 x4 /\ {ends}" {{ apply landed "t" "\u. {ends}" "{after}" "r 30"; assumption }}
  cases down
  have shape "t = Mach u x1 x2 (r 30) {after} x3 x4" {{ assumption }}
  have gave "give{tag} r h {shown} m" {{ assumption }}
  unfold_at gave [give{tag}_def]
  rewrite [shape]; apply leave
  unfold [{open}]; {out}exists "{after}"
  split {{ rewrite [observed_def]; conjs >> {{ assumption | arith | simp }} }}
{second}  unfold [agreed_def]; exists "m"
  split {{ intro; apply veil_out; assumption }}
  conjs >> {{ assumption | arith | simp | {{ apply live_frame; assumption }} | {TRY} }}
qed"#,
            self.depth(),
        );
        let text = self.data.filled(&text);
        writeln!(self.out, "{text}").unwrap();
        self.image_holds();
    }

    pub(super) fn image_holds(&mut self) {
        if !self.data.blocks.is_empty() {
            return;
        }
        let claim = self.data.image_claim(self.code.size);
        writeln!(
            self.out,
            r#"
{claim}
  unfold [request_def, conforms_def]; rewrite [len]; intro
  apply from_returns
  {{ assumption }}
  {{ apply implements >> {{ assumption | {{ apply install_image >> assumption }} }} }}
qed"#
        )
        .unwrap();
    }

    pub(super) fn demands(&mut self, k: usize) -> Vec<(usize, &'static str, Claim)> {
        let mut out = Vec::new();
        let End::Call(index, args, next) = self.flow.blocks[k].end.clone() else {
            return out;
        };
        if !self.tall {
            return out;
        }
        let line = self.flow.blocks[next].stated.first().map_or(0, |c| c.0);
        let most = self.flow.constant(u64::MAX);
        for x in args {
            if matches!(self.flow.node(x), Node::Param(_)) {
                out.push((line, "Overflow", Fact(x, Cmp::Le, most).into()));
            }
        }
        let height = self.flow.blocks[k].height;
        let height = height.filter(|&x| self.flow.number(x).is_none());
        let depth = self.callees.get(index).map(|c| c.code.depth);
        if let (Some(height), Some(depth)) = (height, depth.filter(|d| d.unit > 0)) {
            let unit = self.flow.constant(depth.unit);
            let grown = self.flow.term(Node::Mul(height, unit));
            let base = self.flow.constant(depth.base + self.frame());
            let all = self.flow.term(Node::Add(grown, base));
            let limit = self.flow.constant(self.code.depth.base);
            out.push((line, "Stack", Fact(all, Cmp::Le, limit).into()));
        }
        out
    }
}

impl Part {
    pub(super) fn reach(&self, words: &[String]) -> String {
        let depth = self.code.depth;
        let Some(measure) = self.flow.measure.filter(|_| depth.unit > 0) else {
            return depth.base.to_string();
        };
        let shown = self.flow.show(measure, &|slot| match slot {
            Slot::Arg(j) => words[j].clone(),
            slot => plain(slot),
        });
        format!("({} * {shown} + {})", depth.unit, depth.base)
    }
}
