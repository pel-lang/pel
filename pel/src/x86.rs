use crate::syntax::{Expr, ExprKind, FnDef, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;
use std::path::Path;

#[path = "xflow.rs"]
mod flow;
#[path = "xinline.rs"]
mod inline;

pub(crate) const MODEL: &str = concat!(
    include_str!("../../prover/theories/x86.thy"),
    "\n",
    include_str!("xzero.thy"),
    "\n",
    include_str!("xloop.thy")
);

const ARGS: [u8; 6] = [7, 6, 2, 1, 8, 9];
const VOLATILE: [u8; 9] = [0, 10, 11, 1, 2, 6, 7, 8, 9];

#[path = "xcall/mod.rs"]
pub(crate) mod calls;

pub(crate) fn requested(root: &Path) -> Res<(bool, bool)> {
    let text = match std::fs::read_to_string(root.join("pel.toml")) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok((false, false)),
        Err(e) => return Err(e.to_string()),
    };
    let (mut enabled, mut calls) = (None, None);
    for (i, line) in text.lines().enumerate() {
        let Some((k, v)) = line.split('#').next().unwrap_or("").split_once('=') else {
            continue;
        };
        let k = k.trim();
        let field = match k {
            "x86_64" => &mut enabled,
            "x86_calls" => &mut calls,
            _ => continue,
        };
        if field.is_some() {
            return Err(format!("pel.toml:{}: duplicate {k}", i + 1));
        }
        *field = Some(
            v.trim()
                .parse::<bool>()
                .map_err(|_| format!("pel.toml:{}: expected {k} = true or false", i + 1))?,
        );
    }
    let (enabled, calls) = (enabled.unwrap_or(false), calls.unwrap_or(false));
    if calls && !enabled {
        return Err("pel.toml: x86_calls requires x86_64 = true".into());
    }
    Ok((enabled, calls))
}

#[derive(Clone)]
struct Value {
    reg: u8,
    term: String,
}

impl Value {
    fn input(reg: u8) -> Self {
        Self {
            reg,
            term: format!("(r {reg})"),
        }
    }
}

#[derive(Clone, Copy)]
struct Slice {
    base: u8,
    len: u8,
    wide: bool,
    writable: bool,
}

impl Slice {
    fn actual(self) -> String {
        self.at("h")
    }

    fn at(self, memory: &str) -> String {
        let Slice {
            base, len, wide, ..
        } = self;
        if wide {
            format!("(sq_of (r {len}) (\\i. load 8 {memory} (r {base} + 8 * i)))")
        } else {
            format!("(sq_of (r {len}) (view r {memory} {base}))")
        }
    }

    fn readable(self) -> String {
        let Slice {
            base, len, wide, ..
        } = self;
        if wide {
            format!("!i. r {base} <= i /\\ i < r {base} + 8 * r {len} ==> R i")
        } else {
            format!("!i. i < r {len} ==> R (r {base} + i)")
        }
    }

    fn span(self) -> String {
        format!("{}r {}", if self.wide { "8 * " } else { "" }, self.len)
    }

    fn writable(self, size: &str) -> String {
        let Self { base, len, .. } = self;
        if self.wide {
            return format!("!i. r {base} <= i /\\ i < r {base} + 8 * r {len} ==> W i /\\ ~(p <= i /\\ i < p + {size}) /\\ ~(r 4 <= i /\\ i < r 4 + 8)");
        }
        format!("!i. i < r {len} ==> W (r {base} + i) /\\ ~(p <= r {base} + i /\\ r {base} + i < p + {size}) /\\ ~(r 4 <= r {base} + i /\\ r {base} + i < r 4 + 8)")
    }

    fn region(self) -> String {
        format!("\"r {}\" \"{}\"", self.base, self.span())
    }
}

fn frame(outputs: &[Slice], mem: &str, initial: &str) -> String {
    if outputs.is_empty() {
        return format!("{mem} = {initial}");
    }
    let mut claim = "(!j. ".to_owned();
    for s in outputs {
        let base = s.base;
        claim += &format!("~(r {base} <= j /\\ j < r {base} + {}) ==> ", s.span());
    }
    format!("{claim}{mem} j = {initial} j)")
}

#[derive(Clone, Default)]
struct Scope {
    values: HashMap<String, Value>,
    remaining: HashMap<String, usize>,
    slices: HashMap<String, Slice>,
    shared: std::collections::HashSet<String>,
}

impl Scope {
    fn slice(&self, e: &Expr) -> Res<Slice> {
        if let ExprKind::Var(x) = &e.kind {
            if let Some(s) = self.slices.get(x) {
                return Ok(*s);
            }
        }
        Err(format!("line {}: x86_64 needs a slice parameter", e.line))
    }

    fn exclusive(&self, name: &str, reg: u8) -> bool {
        self.values.iter().all(|(k, v)| k == name || v.reg != reg)
            && self.slices.values().all(|s| s.base != reg && s.len != reg)
    }

    fn free(&self, r: u8, held: &[u8]) -> bool {
        !held.contains(&r)
            && self.values.values().all(|v| v.reg != r)
            && self.slices.values().all(|s| s.base != r && s.len != r)
    }

    fn reg(&self, e: &Expr, held: &[u8]) -> Res<u8> {
        VOLATILE
            .into_iter()
            .find(|&r| self.free(r, held))
            .ok_or_else(|| format!("line {}: x86_64 ran out of scratch registers", e.line))
    }
}

#[derive(Clone, Default)]
struct Generator<'f> {
    functions: HashMap<&'f str, &'f FnDef>,
    active: Vec<&'f str>,
    expanded: usize,
    branch_id: usize,
    wide: std::collections::BTreeSet<usize>,
    indexed_entry: Option<String>,
    code: Vec<u8>,
    decoder: String,
    ops: Vec<String>,
    proof: String,
    ranges: Vec<String>,
    bounds: Vec<String>,
    outputs: Vec<Slice>,
    updates: Vec<(usize, String)>,
    back: Option<flow::Back>,
    has_loop: bool,
    depth: usize,
}

fn pc(k: usize) -> String {
    if k == 0 {
        "p".to_string()
    } else {
        format!("(p + {k})")
    }
}

fn sum(a: &str, b: &str) -> String {
    match (a.parse::<u64>(), b.parse::<u64>()) {
        (Ok(0), _) => b.into(),
        (_, Ok(0)) => a.into(),
        (Ok(x), Ok(y)) if x.checked_add(y).is_some() => (x + y).to_string(),
        _ => format!("({a} + {b})"),
    }
}

impl Generator<'_> {
    fn memory(&self) -> String {
        match self.updates.last() {
            Some((at, _)) => format!("m{at}"),
            None if self.depth > 0 && !self.outputs.is_empty() => format!("xm{}", self.depth),
            None => "h".into(),
        }
    }

    fn fetch(&self, at: usize) -> String {
        if !self.outputs.is_empty() {
            format!("exec_{}", self.memory())
        } else {
            format!("d{at}")
        }
    }

    fn decode(&mut self, at: usize, instr: &str) {
        if !self.outputs.is_empty() {
            self.ops.push(format!("xfetch mem {} = {instr}", pc(at)));
            return;
        }
        self.decoder += &format!("  have d{at} \"xfetch h {} = {instr}\" {{ simp [xfetch_base, xfetch_def, xdecode_def, arith_assoc, xrel_def] }}\n", pc(at));
    }

    fn advance(&mut self, at: usize, n: usize) {
        self.decoder += &format!(
            "  have w{at}_{n} \"WADD {} {n} = p + {}\" {{ apply wadd_small >> arith }}\n",
            pc(at),
            at + n
        );
    }

    fn emit(&mut self, bytes: &[u8], instr: &str, extra: &str) {
        let at = self.code.len();
        let n = bytes.len();
        self.code.extend_from_slice(bytes);
        self.decode(at, instr);
        self.proof += &format!(
            "  apply xreach_go; rewrite [{}]; simp [xgo_def, UPDATE_def",
            self.fetch(at)
        );
        if instr != "XRet" {
            self.advance(at, n);
            self.proof += &format!(", w{at}_{n}");
        }
        self.proof += &format!("{extra}]\n");
    }

    fn binary(&mut self, op: u8, name: &str, d: u8, s: u8, extra: &str) {
        let rex = 72 | (s >> 3) << 2 | d >> 3;
        self.emit(
            &[rex, op, 192 | ((s & 7) << 3) | (d & 7)],
            &format!("{name} {d} {s}"),
            extra,
        );
    }

    fn mov(&mut self, to: u8, from: u8) {
        if to != from {
            self.binary(137, "XMov", to, from, "");
        }
    }

    fn value_rule(&mut self, at: usize) -> String {
        if self.branch_id == 0 {
            return format!(", value{at}");
        }
        self.proof += &format!("  simp_hyp value{at}\n");
        String::new()
    }

    fn increment(&mut self, lhs: &Value, reg: u8, n: u8) -> Value {
        self.mov(reg, lhs.reg);
        let at = self.code.len();
        let term = sum(&lhs.term, &n.to_string());
        self.proof += &format!("  have value{at} \"WADD {} {n} = {term}\" {{ apply wadd_small >> {{ arith | {{ diffs; arith }} | {{ unfold [WORD_def]; arith }} }} }}\n", lhs.term);
        let rule = self.value_rule(at);
        self.emit(
            &[72 | (reg >> 3), 131, 192 | (reg & 7), n],
            &format!("XAddi {reg} {n}"),
            &rule,
        );
        Value { reg, term }
    }

    fn index(&mut self, s: Slice, i: Value, reg: u8) -> Value {
        let at = self.code.len();
        let base = s.base;
        let index = i.reg;
        let rex = 64 | (reg >> 3) << 2 | (index >> 3) << 1 | base >> 3;
        let dst = (reg & 7) << 3 | 4;
        let sib = (index & 7) << 3 | (base & 7);
        let off = if s.wide {
            format!("(8 * {})", i.term)
        } else {
            i.term.clone()
        };
        let address = format!("(r {base} + {off})");
        let cell = match i
            .term
            .parse::<u64>()
            .ok()
            .and_then(|n| n.checked_mul(if s.wide { 8 } else { 1 }))
        {
            Some(0) => format!("(r {base})"),
            Some(n) => format!("(r {base} + {n})"),
            None => address.clone(),
        };
        if !s.wide || self.indexed_entry.is_some() {
            self.proof += &format!("  have in{at} \"{} < r {}\" {{ arith | {{ diffs; arith }} }}\n", i.term, s.len);
            self.bounds.push(format!("in{at}"));
        }
        if let Some(entry) = &self.indexed_entry {
            self.proof += &format!("  have known{at} \"{entry}\" {{ assumption }}\n  simp_at known{at} [pel_main_requires_def, view_def, in{at}]\n");
        }
        self.proof += &format!(
            "  have a{at} \"WADD (r {base}) {off} = {address}\" {{ apply wadd_small >> {{ arith | {{ diffs; arith }} }} }}\n  \
             have rd{at} \"{}\" {{ assumption }}\n",
            s.readable()
        );
        let normalize = s.wide || self.branch_id > 0 || off == "0";
        let mut rules = if normalize {
            self.proof += &format!("  simp_hyp a{at}\n");
            String::new()
        } else {
            format!(", a{at}, ok{at}")
        };
        let mem = self.memory();
        let mut data = mem.clone();
        if !s.writable && mem != "h" {
            let (lemma, regions) = match self.outputs.as_slice() {
                [dst] => ("xloop_read", dst.region()),
                [a, b] => ("xpair_read", format!("{} {}", a.region(), b.region())),
                _ => unreachable!(),
            };
            let preserved = format!(
                "apply {lemma} \"{mem}\" \"h\" {regions} {} >> {{ assumption | {{ simp [] }} | arith | {{ diffs; arith }} }}",
                s.region()
            );
            let read = if s.wide { "load 8 " } else { "" };
            let all = if s.wide {
                "apply load_same; intro; "
            } else {
                ""
            };
            self.proof += &format!(
                "  have saved{at} \"{read}{mem} {address} = {read}h {address}\" {{ {all}{preserved} }}\n"
            );
            if normalize {
                self.proof += &format!("  simp_hyp saved{at}\n");
            } else {
                rules += &format!(", saved{at}");
            }
            data = "h".into();
        }
        let term = if s.wide {
            self.proof += &format!(
                "  have ok{at} \"{address} + 8 < WORD /\\ (!j. j < 8 ==> R ({address} + j))\" \
                 {{ split {{ arith | {{ diffs; arith }} }} {{ intro; apply rd{at} >> {{ arith | {{ diffs; arith }} }} }} }}\n"
            );
            if normalize {
                self.proof += &format!("  simp_hyp ok{at}\n");
            }
            self.emit(
                &[rex | 8, 139, dst, 192 | sib],
                &format!("XLoad8 {reg} {base} {index}"),
                &rules,
            );
            format!("(load 8 {data} {cell})")
        } else {
            self.proof += &format!("  have ok{at} \"R {address}\" {{ apply rd{at}; assumption }}\n");
            if normalize {
                self.proof += &format!("  simp_hyp ok{at}\n");
            }
            self.emit(
                &[rex, 15, 182, dst, sib],
                &format!("XLoadb {reg} {base} {index}"),
                &rules,
            );
            if data == "h" {
                self.proof += &format!("  note byte{at} memory_bytes \"{cell}\"\n");
            } else {
                self.proof += &format!("  note byte{at} bytes_{data} \"{cell}\"\n");
            }
            format!("({data} {cell})")
        };
        Value { reg, term }
    }

    fn store_frame(
        &self,
        at: usize,
        s: Slice,
        off: &str,
        word: &str,
        addr: &str,
    ) -> (String, String, String) {
        let next = format!("m{at}");
        let mem = self.memory();
        let Some(other) = self.outputs.iter().find(|x| x.base != s.base) else {
            let cells = if s.wide {
                format!("  note cells{at} xword_read \"{mem}\" \"r {}\" \"{off}\" \"{word}\" \"{next}\"\n", s.base)
            } else {
                format!("  note cells{at} xstore_read \"{mem}\" \"{addr}\" \"{word}\" \"{next}\"\n")
            };
            return ("h".into(), frame(&[s], &next, "h"), cells);
        };
        let change = frame(&[s], &next, &mem);
        let joint = frame(&self.outputs, &next, "h");
        let read = if other.wide {
            "apply load_same; intro"
        } else {
            "unfold [view_def]"
        };
        let mut proof = format!(
            r#"  have change{at} "{change}" {{ assumption }}
  have frame{at} "{joint}" {{ apply xpair_frame "h" "{mem}" >> {{ assumption | {{ simp [] }} | {{ intro; simp }} | {{ intro; apply change{at}; assumption }} }} }}
  have put{at} "{} = sq_put {} {off} {word}" {{ assumption }}
  have keep{at} "{} = {}" {{ apply sq_of_cong; intro; {read}; apply xloop_read "{next}" "{mem}" {} {} >> {{ assumption | arith }} }}
"#,
            s.at(&next),
            s.at(&mem),
            other.at(&next),
            other.at(&mem),
            s.region(),
            other.region()
        );
        if mem != "h" {
            proof += &format!(
                r#"  have link{at} "load 8 {next} (r 4) = load 8 {mem} (r 4)" {{ assumption }}
  have ret{at} "load 8 {next} (r 4) = load 8 h (r 4)" {{ rewrite [link{at}]; assumption }}
"#
            );
        }
        (mem, change, proof)
    }

    fn store(&mut self, s: Slice, i: Value, value: Value) {
        let at = self.code.len();
        let Slice { base, len, .. } = s;
        let (reg, index) = (value.reg, i.reg);
        let rex = 64 | (reg >> 3) << 2 | (index >> 3) << 1 | base >> 3;
        let src = (reg & 7) << 3 | 4;
        let sib = (index & 7) << 3 | (base & 7);
        if s.wide {
            self.code.extend_from_slice(&[rex | 8, 137, src, 192 | sib]);
            self.decode(at, &format!("XStore8 {reg} {base} {index}"));
            self.advance(at, 4);
            self.store_word(at, s, &i.term, &value.term);
            self.updates.push((at, i.term));
            return;
        }
        self.code.extend_from_slice(&[rex, 136, src, sib]);
        self.decode(at, &format!("XStoreb {reg} {base} {index}"));
        self.advance(at, 4);
        let off = i.term;
        let addr = format!("(r {base} + {off})");
        let word = format!("(MOD {} 256)", value.term);
        let mem = self.memory();
        let next = format!("m{at}");
        let (initial, frame, extra) = self.store_frame(at, s, &off, &word, &addr);
        self.proof += &format!(
            r#"  have bound{at} "{off} < r {len}" {{ arith | {{ diffs; arith }} }}
  have a{at} "WADD (r {base}) {off} = {addr}" {{ apply wadd_small >> {{ arith | {{ diffs; arith }} }} }}
  use writable{base} "{off}"
  obtain "?{next}. UPDATE {mem} {addr} {word} = {next} /\ loaded xprogram_machine {next} p /\ load 8 {next} (r 4) = load 8 {initial} (r 4) /\ {frame} /\ sq_of (r {len}) (view r {next} {base}) = sq_put (sq_of (r {len}) (view r {mem} {base})) {off} {word}"
    {{ apply xstore_update >> {{ assumption | {{ rewrite [xprogram_sized]; assumption }} | simp [xprogram_sized, xprogram_size_def] }} }}
{extra}  have store{at} "W {addr} /\ UPDATE {mem} {addr} {word} = {next}" {{ split >> assumption }}
  simp_at store{at} []
  simp_hyp a{at}
  note exec_{next} decode "{next}"
  apply xreach_go; rewrite [{fetch}]; simp [xgo_def, w{at}_4]
"#,
            fetch = self.fetch(at)
        );
        self.proof += &format!(
            "  have bytes_{next} \"!j. {next} j < 256\" {{ apply xloop_bytes \"{mem}\" \"{addr}\" \"{}\" >> assumption }}\n",
            value.term
        );
        self.updates.push((at, off));
    }

    fn store_word(&mut self, at: usize, s: Slice, off: &str, word: &str) {
        let Slice { base, len, .. } = s;
        let mem = self.memory();
        let next = format!("m{at}");
        let addr = format!("(r {base} + 8 * {off})");
        let (initial, frame, extra) = self.store_frame(at, s, off, word, &addr);
        self.proof += &format!(
            r#"  have bound{at} "{off} < r {len}" {{ arith | {{ diffs; arith }} }}
  have value{at} "{word} < WORD" {{ assumption | {{ apply xword_bound; assumption }} | arith | {{ diffs; arith }} | arith [WORD_def] }}
  have a{at} "WADD (r {base}) (8 * {off}) = {addr}" {{ apply wadd_small >> {{ arith | {{ diffs; arith }} }} }}
  use xword_access "r {base}" "r {len}" "{off}" "p" "blen xprogram_machine" "r 4" "W"
  have ok{at} "{addr} + 8 < WORD /\ (!j. j < 8 ==> W ({addr} + j))" {{ split >> {{ assumption | arith | {{ diffs; arith }} }} }}
  obtain "?{next}. store 8 {mem} {addr} {word} = {next} /\ loaded xprogram_machine {next} p /\ load 8 {next} (r 4) = load 8 {initial} (r 4) /\ {frame} /\ {after} = sq_put {before} {off} {word}"
    {{ apply xword_update >> {{ assumption | {{ rewrite [xprogram_sized]; assumption }} | simp [xprogram_sized, xprogram_size_def] }} }}
{extra}  have bytes_{next} "!j. {next} j < 256" {{ apply xword_bytes "{mem}" "{addr}" "{word}" >> assumption }}
  have store{at} "store 8 {mem} {addr} {word} = {next}" {{ assumption }}
  simp_hyp store{at}
  simp_hyp a{at}
  simp_hyp ok{at}
  note exec_{next} decode "{next}"
  apply xreach_go; rewrite [{fetch}]; simp [xgo_def, w{at}_4]
"#,
            before = s.at(&mem),
            after = s.at(&next),
            fetch = self.fetch(at),
        );
    }

    fn shift(
        &mut self,
        scope: &mut Scope,
        source: &Expr,
        by: u8,
        left: bool,
        held: &[u8],
    ) -> Res<Value> {
        let input = self.expr(scope, source, held)?;
        if by == 0 {
            return Ok(input);
        }
        let reg = if scope.free(input.reg, held) {
            input.reg
        } else {
            scope.reg(source, held)?
        };
        self.mov(reg, input.reg);
        let at = self.code.len();
        let scale = 1u64 << by;
        let mut rules = format!(", scale{at}");
        self.proof += &format!("  have scale{at} \"pow2 {by} = {scale}\" {{ simp [pow2_num] }}\n");
        let (opcode, name, term) = if left {
            let term = format!("({} * {scale})", input.term);
            self.proof += &format!("  have value{at} \"WMUL {} {scale} = {term}\" {{ apply wmul_small >> {{ arith | {{ unfold [WORD_def]; arith }} }} }}\n", input.term);
            rules += &self.value_rule(at);
            (224, "XShl", term)
        } else {
            (232, "XShr", format!("(DIV {} {scale})", input.term))
        };
        self.emit(
            &[72 | (reg >> 3), 193, opcode | (reg & 7), by],
            &format!("{name} {reg} {by}"),
            &rules,
        );
        Ok(Value { reg, term })
    }

    fn narrow(
        &mut self,
        scope: &mut Scope,
        source: &Expr,
        modulus: i128,
        held: &[u8],
    ) -> Res<Value> {
        let input = self.expr(scope, source, held)?;
        let reg = scope.reg(source, held)?;
        if modulus == 4294967296 {
            let rex = 64 | ((input.reg >> 3) << 2) | (reg >> 3);
            self.emit(
                &[rex, 137, 192 | ((input.reg & 7) << 3) | (reg & 7)],
                &format!("XMov32 {reg} {}", input.reg),
                "",
            );
        } else {
            let (name, op) = match modulus {
                256 => ("XByte", 182),
                65536 => ("XHalf", 183),
                _ => {
                    return Err(format!(
                        "line {}: unsupported x86_64 conversion",
                        source.line
                    ))
                }
            };
            let rex = 64 | ((reg >> 3) << 2) | (input.reg >> 3);
            self.emit(
                &[rex, 15, op, 192 | ((reg & 7) << 3) | (input.reg & 7)],
                &format!("{name} {reg} {}", input.reg),
                "",
            );
        }
        Ok(Value {
            reg,
            term: format!("(MOD {} {modulus})", input.term),
        })
    }

    fn expr(&mut self, scope: &mut Scope, e: &Expr, held: &[u8]) -> Res<Value> {
        match &e.kind {
            ExprKind::Call(name, args) => self.call(scope, e.line, name, args, held),
            ExprKind::Var(x) => {
                let value = scope.values.get(x).cloned().ok_or_else(|| {
                    format!("line {}: expected an x86_64 scalar, got {x}", e.line)
                })?;
                if let Some(remaining) = scope.remaining.get_mut(x) {
                    *remaining -= 1;
                    if *remaining == 0 {
                        scope.values.remove(x);
                    }
                }
                Ok(value)
            }
            ExprKind::Cast(a, ty) if ty == "u32!" && matches!(a.kind, ExprKind::Bin("-", ..)) => {
                let x = self.expr(scope, a, held)?;
                let bound = format!("fit{}", self.code.len());
                self.proof += &format!("  have {bound} \"MOD {v} 4294967296 = {v}\" {{ apply arith_mod \"{v}\" \"4294967296\" \"0\" \"{v}\" >> {{ arith | {{ diffs; arith }} }} }}\n", v=x.term);
                self.ranges.push(bound);
                Ok(x)
            }
            ExprKind::Cast(a, ty) if ty == "usize" || ty == "u64" || ty.ends_with('!') => {
                self.expr(scope, a, held)
            }
            ExprKind::Cast(a, ty) => {
                let n = crate::syntax::cast_modulus(ty)
                    .ok_or_else(|| format!("line {}: unsupported x86_64 cast to {ty}", e.line))?;
                self.narrow(scope, a, n, held)
            }
            ExprKind::Bin("%", a, b) => match b.kind {
                ExprKind::Num(n @ (256 | 65536 | 4294967296)) => self.narrow(scope, a, n, held),
                _ => Err(format!(
                    "line {}: x86_64 needs a remainder by 256, 65536 or 4294967296",
                    e.line
                )),
            },
            ExprKind::Bin(op @ ("<<" | ">>"), a, b) => {
                let ExprKind::Num(k @ 0..=63) = b.kind else {
                    return Err(format!(
                        "line {}: x86_64 shifts require a literal from 0 to 63",
                        e.line
                    ));
                };
                self.shift(scope, a, k as u8, *op == "<<", held)
            }
            ExprKind::Bin(op @ ("*" | "/"), a, b) => {
                let (val, by) = match (&a.kind, &b.kind) {
                    (_, ExprKind::Num(n)) => (a, *n),
                    (ExprKind::Num(n), _) if *op == "*" => (b, *n),
                    _ => (a, 0),
                };
                let Some(by) = u64::try_from(by).ok().filter(|v| v.is_power_of_two()) else {
                    return Err(format!(
                        "line {}: x86_64 multiply and divide require a power of two",
                        e.line
                    ));
                };
                self.shift(scope, val, by.trailing_zeros() as u8, *op == "*", held)
            }
            ExprKind::Len(s) => Ok(Value::input(scope.slice(s)?.len)),
            ExprKind::Num(n) => {
                let val = u64::try_from(*n)
                    .map_err(|_| format!("line {}: x86_64 literals must fit in 64 bits", e.line))?;
                let r = scope.reg(e, held)?;
                if val == 0 {
                    self.binary(49, "XXor", r, r, ", xzero");
                } else if r < 8 && val <= u32::MAX as u64 {
                    let [a, b, c, d] = (val as u32).to_le_bytes();
                    self.emit(&[184 + r, a, b, c, d], &format!("XMovi {r} {val}"), "");
                } else {
                    let mut code = [0u8; 10];
                    code[0] = 72 | (r >> 3);
                    code[1] = 184 + (r & 7);
                    code[2..].copy_from_slice(&val.to_le_bytes());
                    self.emit(&code, &format!("XMov64 {r} {val}"), "");
                }
                Ok(Value {
                    reg: r,
                    term: val.to_string(),
                })
            }
            ExprKind::Index(s, i) => {
                let index = self.expr(scope, i, held)?;
                Ok(self.index(scope.slice(s)?, index, scope.reg(e, held)?))
            }
            ExprKind::Bin(op @ ("+" | "-" | "&" | "|" | "^"), a, b) => {
                let lhs = self.expr(scope, a, held)?;
                if let ("+", ExprKind::Num(n @ 1..=127)) = (*op, &b.kind) {
                    let reg = if scope.free(lhs.reg, held) {
                        lhs.reg
                    } else {
                        scope.reg(e, held)?
                    };
                    return Ok(self.increment(&lhs, reg, *n as u8));
                }
                let mut used = held.to_vec();
                used.push(lhs.reg);
                let rhs = self.expr(scope, b, &used)?;
                let reg = if scope.free(lhs.reg, held) {
                    lhs.reg
                } else {
                    let mut used = held.to_vec();
                    used.push(rhs.reg);
                    scope.reg(e, &used)?
                };
                self.mov(reg, lhs.reg);
                let at = self.code.len();
                let bit = match *op {
                    "&" => Some((33, "XAnd", "BAND")),
                    "|" => Some((9, "XOr", "BOR")),
                    "^" => Some((49, "XXor", "BXOR")),
                    _ => None,
                };
                if let Some((op, name, fun)) = bit {
                    self.binary(op, name, reg, rhs.reg, "");
                    return Ok(Value {
                        reg,
                        term: format!("({fun} {} {})", lhs.term, rhs.term),
                    });
                }
                let (op, name, term, word, small) = match *op {
                    "+" => (1, "XAdd", sum(&lhs.term, &rhs.term), "WADD", "wadd_small"),
                    _ => (
                        41,
                        "XSub",
                        format!("(DIFF {} {})", lhs.term, rhs.term),
                        "WSUB",
                        "wsub_diff",
                    ),
                };
                self.proof += &format!("  have value{at} \"{word} {} {} = {term}\" {{ apply {small} >> {{ arith | {{ diffs; arith }} | {{ unfold [WORD_def]; {{ arith | {{ diffs; arith }} }} }} }} }}\n", lhs.term, rhs.term);
                let rule = self.value_rule(at);
                self.binary(op, name, reg, rhs.reg, &rule);
                Ok(Value { reg, term })
            }
            _ => Err(format!("line {}: unsupported x86_64 expression", e.line)),
        }
    }

    fn check(&mut self, scope: &Scope, line: u32, e: &Expr) -> Res<()> {
        let mut vars: HashMap<_, _> = scope
            .values
            .iter()
            .map(|(x, v)| (x.clone(), crate::lower::Place::Value(v.term.clone())))
            .collect();
        for (x, slice) in &scope.slices {
            let view = if slice.writable {
                slice.at(&self.memory())
            } else {
                slice.actual()
            };
            vars.insert(x.clone(), crate::lower::Place::Value(view));
        }
        let fact = crate::lower::spec(e, &vars, false)?;
        let id = self.proof.len();
        let reason = self.active.last().and_then(|name| crate::lower::called(name, line));
        let step = match reason {
            Some((name, _, _)) => match name.strip_prefix('=') {
                Some(d) => format!("{{ simp [spec_{d}_def] }} | "),
                None => format!("{{ apply lemma_{name} }} | "),
            },
            None => String::new(),
        };
        self.proof += &format!("  have check{id} \"{fact}\" {{ {step}conjs >> {{ assumption | arith | {{ diffs; arith }} | {{ simp [view_def]; {{ arith | close }} }} }} }}\n");
        Ok(())
    }

    fn write_element(
        &mut self,
        scope: &mut Scope,
        line: u32,
        x: &str,
        i: &Expr,
        value: &Expr,
        held: &[u8],
    ) -> Res<()> {
        let slice = scope
            .slices
            .get(x)
            .copied()
            .filter(|s| s.writable && !scope.shared.contains(x))
            .ok_or_else(|| format!("line {}: x86_64 needs a mutable slice", line))?;
        let offset = self.expr(scope, i, held)?;
        let mut used = held.to_vec();
        used.push(offset.reg);
        let source = if slice.wide {
            value
        } else {
            crate::lower::byte(value)
        };
        let val = self.expr(scope, source, &used)?;
        self.store(slice, offset, val);
        Ok(())
    }

    fn block<'a>(&mut self, mut scope: Scope, body: &[&'a Stmt]) -> Res<()> {
        let live = (self.depth == 0).then(|| crate::liveness::registers(body));
        for (pos, stmt) in body.iter().enumerate() {
            if let Some(sets) = &live {
                scope.values.retain(|name, _| sets[pos].contains(name));
            }
            if self.code.len() > 512 {
                return Err("x86_64 supports up to 512 code bytes after inlining".into());
            }
            match &stmt.kind {
                StmtKind::Assert(e) => self.check(&scope, stmt.line, e)?,
                StmtKind::Store(x, i, v) => {
                    self.write_element(&mut scope, stmt.line, x, i, v, &[])?
                }
                StmtKind::Let(_, x, _, v) | StmtKind::Assign(x, v) => {
                    if let ExprKind::Bin("+", a, b) = &v.kind {
                        if let (ExprKind::Var(key), ExprKind::Num(n @ 1..=127)) = (&a.kind, &b.kind)
                        {
                            if let Some(lhs) = scope
                                .values
                                .get(key)
                                .filter(|v| key == x && scope.exclusive(x, v.reg))
                            {
                                let value = self.increment(lhs, lhs.reg, *n as u8);
                                scope.values.insert(x.clone(), value);
                                continue;
                            }
                        }
                    }
                    let value = self.expr(&mut scope, v, &[])?;
                    scope.values.insert(x.clone(), value);
                }
                StmtKind::Return(v) => {
                    let value = self.expr(&mut scope, v, &[])?;
                    self.mov(0, value.reg);
                    self.emit(&[195], "XRet", ", back");
                    if self.depth == 0 && !self.outputs.is_empty() {
                        self.proof += "  note mask xstore_mask \"h\"\n";
                    }
                    if self.branch_id > 0 {
                        for fact in &self.bounds {
                            self.proof += &format!("  simp_hyp {fact}\n");
                        }
                    }
                    self.proof += "  apply xreach_here; ";
                    self.proof += &"left; ".repeat(self.depth);
                    self.proof += "simp [regs_def, mpc_def, memory_def, pel_main_ensures_def";
                    if self.depth > 0 {
                        self.proof += ", view_def]; conjs >> { assumption | arith | { intro; conjs >> { assumption | arith | { diffs; arith } | auto } } | auto }\n";
                    } else if !self.outputs.is_empty() {
                        self.proof += ", xstore_byte, mask, sq_put_def]; conjs >> { assumption | { intro; conjs >> { arith | { diffs; arith } | { simp [view_def] } | { rewrite [eq_sym]; openhead; simp [sq_put_def]; { arith | { ifs; arith } } } | { diffs; auto } | auto } } }\n";
                    } else if !self.ranges.is_empty() {
                        let ranges = self.ranges.join(", ");
                        self.proof += &format!(", view_def, mod_mod32, x_signed32_twice, {ranges}]; conjs >> {{ intro; conjs >> {{ assumption | arith | {{ diffs; arith }} | {{ openhead; simp [add_assoc]; {{ {{ ifs; arith }} | arith }} }} | auto }} }}\n");
                    } else {
                        self.proof += ", view_def]; { { conjs >> { intro; conjs >> { arith | { diffs; arith } | { openhead; simp [add_assoc]; { { ifs; arith } | arith } } } } } | auto }\n";
                    }
                    return Ok(());
                }
                StmtKind::If(test, then, otherwise) => {
                    let paths = |part: &'a [Stmt]| {
                        part.iter()
                            .chain(body[pos + 1..].iter().copied())
                            .collect::<Vec<_>>()
                    };
                    return self.conditional(scope, test, &paths(then), &paths(otherwise));
                }
                StmtKind::While(test, invariant, measure, inner) => {
                    return self.iteration(
                        scope,
                        test,
                        invariant,
                        measure,
                        inner,
                        &body[pos + 1..],
                    );
                }
                _ => {
                    return Err(format!(
                        "line {}: x86_64 supports local variables, comparisons and returns",
                        stmt.line
                    ))
                }
            }
        }
        self.again(&scope)
    }
}

pub(crate) fn compile<'f>(
    f: &'f FnDef,
    functions: impl Iterator<Item = &'f FnDef>,
) -> Res<(Vec<u8>, String)> {
    let sig = crate::lower::signature(f)?;
    if sig.next > ARGS.len() || sig.unique.len() > 2 {
        return Err("x86_64 takes up to six registers and at most two mutable slices".into());
    }
    let body = f.body.as_ref().ok_or("x86_64 needs a compiled body")?;
    let mut scope = Scope::default();
    let mut actual = Vec::new();
    let mut pre = String::new();
    let mut outputs = Vec::new();
    let mut shared = Vec::new();
    let mut next = 0;
    for (name, ty) in &f.params {
        let base = ARGS[next];
        next += 1;
        match ty {
            Type::Slice(writable, t, _) if t == "u8" || t == "u64" => {
                let len = ARGS[next];
                next += 1;
                let slice = Slice {
                    base,
                    len,
                    wide: t == "u64",
                    writable: *writable,
                };
                pre += &format!(
                    "  r {base} + {} < WORD /\\ r {len} < {} /\\\n  ({}) /\\\n",
                    slice.span(),
                    crate::lower::fits(slice.wide),
                    slice.readable()
                );
                if slice.writable {
                    outputs.push(slice);
                    pre += &format!("  ({}) /\\\n", slice.writable("xprogram_size"));
                } else {
                    shared.push(slice);
                }
                actual.push(slice.actual());
                scope.slices.insert(name.clone(), slice);
            }
            Type::Name(t, None) if t == "usize" => {
                let v = Value::input(base);
                actual.push(v.term.clone());
                scope.values.insert(name.clone(), v);
            }
            _ => return Err("x86_64 takes only usize, byte slices and word slices".into()),
        }
    }
    let args = actual.join(" ");
    let indexed = f
        .requires
        .iter()
        .any(|e| !crate::value::walk(e, &mut |a| !matches!(a.kind, ExprKind::Index(..))));
    let mut g = Generator {
        indexed_entry: indexed.then(|| format!("pel_main_requires {args}")),
        functions: functions.map(|f| (f.name.as_str(), f)).collect(),
        active: vec![&f.name],
        outputs,
        ..Generator::default()
    };
    if f.checks
        .iter()
        .any(|(_, c)| matches!(c, crate::syntax::Check::Signed(_)))
    {
        g.proof += "  have x_signed32_twice \"!x. MOD (MOD (x + 2147483648) 4294967296 + 2147483648) 4294967296 = MOD x 4294967296\" { alone; intro; arith }\n";
    }
    let statements: Vec<_> = body.iter().collect();
    let mut template = g;
    let g = loop {
        let mut attempt = template.clone();
        let result = attempt.block(scope.clone(), &statements);
        if attempt.wide.len() == template.wide.len() {
            result?;
            break attempt;
        }
        template.wide = attempt.wide;
    };
    if g.code.len() > 512 {
        return Err("x86_64 supports up to 512 code bytes after inlining".into());
    }
    let mut out = String::new();
    let frame = frame(&g.outputs, "memory u", "h");
    let mut support = String::new();
    let mut setup = String::new();
    if g.outputs.is_empty() {
        setup += "  have ld \"loaded xprogram_machine h p\" { assumption }\n  simp_at ld [xprogram_machine_def, loaded_def, arith_assoc]\n";
    } else {
        for (k, s) in g.outputs.iter().enumerate() {
            let base = s.base;
            for other in shared.iter().chain(&g.outputs[k + 1..]) {
                pre += &format!(
                    "  (!i j. i < {} ==> j < {} ==> ~(r {base} + i = r {} + j)) /\\\n",
                    s.span(),
                    other.span(),
                    other.base
                );
            }
            out += &format!(" {}", s.at("(memory u)"));
            setup += &format!("  have writable{base} \"{}\" {{ unfold [xprogram_sized, xprogram_size_def]; assumption }}\n", s.writable("blen xprogram_machine"));
        }
        support += include_str!("xmemory.thy");
        support += include_str!("xwloop.thy");
        if g.outputs.iter().any(|s| s.wide) {
            support += include_str!("xword.thy");
        }
        if let [a, b] = g.outputs.as_slice() {
            support += include_str!("xpair.thy");
            setup += &format!("  note apart xpair_reverse {} {}\n", a.region(), b.region());
        }
        setup += &format!(
            r#"  have decode "!mem. loaded xprogram_machine mem p ==> {}"
  {{ intro
    have ld "loaded xprogram_machine mem p" {{ assumption }}
    simp_at ld [xprogram_machine_def, loaded_def, arith_assoc]
    conjs >> simp [xfetch_base, xfetch_def, xdecode_def, arith_assoc, xrel_def] }}
  note exec_h decode "h"
"#,
            g.ops.join(" /\\ ")
        );
    }
    let mut bytes = g
        .code
        .iter()
        .map(|b| format!("Byte {b} ("))
        .collect::<String>();
    bytes += "End";
    bytes += &")".repeat(g.code.len());
    let bounds = ARGS[..next]
        .iter()
        .map(|r| format!("  note a_{r} nums \"{r}\"\n  unfold_at a_{r} [WORD_def]\n"))
        .collect::<String>();
    let entry = if g.has_loop {
        "simp_at entry [pel_main_requires_def, view_def]"
    } else if g.outputs.len() == 2 {
        "simp_at entry [pel_main_requires_def]"
    } else {
        "unfold_at entry [pel_main_requires_def, sq_len_of]"
    };
    let text = format!(
        r#"{support}define xprogram_machine = {bytes};

evaluate xprogram_size xprogram_sized = blen xprogram_machine [xprogram_machine_def];

theorem xprogram_machine_code: !R W h p r z c nf vf.
  loaded xprogram_machine h p /\ p + xprogram_size < WORD /\ fine r h /\ r 4 + 8 < WORD /\
  (!j. j < 8 ==> R (r 4 + j)) /\
{pre}  pel_main_requires {args} ==>
  ?u. xreaches R W (Mach r z c p h nf vf) u /\
      pel_main_ensures {args}{out} (regs u 0) /\ {frame} /\ mpc u = load 8 h (r 4) /\ regs u 4 = r 4 + 8 /\
      regs u 3 = r 3 /\ regs u 5 = r 5 /\ regs u 12 = r 12 /\ regs u 13 = r 13 /\ regs u 14 = r 14 /\ regs u 15 = r 15
proof
  unfold [xprogram_size_def]; intro
{setup}{decoder}  have back "r 4 + 8 < WORD /\ (!j. j < 8 ==> R (r 4 + j))" {{ split >> assumption }}
  have entry "pel_main_requires {args}" {{ assumption }}
  {entry}
  have nums "!j. r j < WORD" {{ have fi "fine r h" {{ assumption }}; unfold_at fi [fine_def]; assumption }}
  have memory_bytes "!j. h j < 256" {{ have fi "fine r h" {{ assumption }}; unfold_at fi [fine_def]; assumption }}
{bounds}{proof}qed
"#,
        decoder = g.decoder,
        proof = g.proof
    );
    Ok((g.code, text))
}
