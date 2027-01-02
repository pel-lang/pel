use super::emit::{Choice, Comparison, Segment};
pub use super::proof::compact::compaction;
use super::*;
use crate::arm::scalar::{At, Scalar, Second};
use crate::arm::{Insn, Reg, FRAME, HALVES, HIGH, SLOT};
use crate::model::Width;

use crate::parse::{Condition, Expr, Function, Guard, Line, Pace, Stmt};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::OnceLock;

mod agreement;
mod batches;
mod cycles;
mod guards;
mod interval;
mod sure;
mod through;
pub use through::call_window;
pub(super) use through::through;
mod vector;
mod versions;

const HALF: u64 = 1 << 32;

type State = BTreeMap<Reg, Term>;

pub(super) struct Window {
    inputs: Vec<Option<Reg>>,
    outputs: Vec<Reg>,
    pub(super) clobbers: Vec<Reg>,
    through: Option<through::Through>,
    pub(super) decision: Option<[usize; 2]>,
}

static WINDOW: OnceLock<Window> = OnceLock::new();

pub(super) fn window() -> Option<&'static Window> {
    WINDOW.get()
}

pub(super) fn window_cut(size: usize) -> Option<usize> {
    let [no, yes] = window()?.decision?;
    Some(no.min(yes)).filter(|&at| at < size)
}

pub(super) fn window_bound(size: usize) -> usize {
    match window().and_then(|w| w.decision) {
        Some([no, yes]) => no.max(yes),
        None => through().map_or(size, |call| call.span),
    }
}

pub fn slice(
    src: &str,
    bytes: Vec<u8>,
    args: &str,
    result: &str,
    extra: &str,
    guided: bool,
) -> Result<Unit, String> {
    let reg = |s: &str| {
        s.parse::<Reg>()
            .ok()
            .filter(|n| *n < 16 || (19..=28).contains(n))
            .ok_or_else(|| "expected a register number from 0 to 15 or 19 to 28".to_string())
    };
    let inputs = args
        .split(',')
        .map(|s| if s == "-" { Ok(None) } else { reg(s).map(Some) })
        .collect::<Result<Vec<_>, _>>()?;
    let mut seen = BTreeSet::new();
    if inputs.len() > crate::model::DIRECT || inputs.iter().flatten().any(|r| !seen.insert(r)) {
        return Err("use one to twelve input slots and distinct registers".into());
    }
    let (decision, outputs) = if let Some(destinations) = result.strip_prefix("edges=") {
        let f = window_declaration(src)?;
        if guided || f.result != Width::Bool || !f.others.is_empty() {
            return Err("a decision needs a single boolean result".into());
        }
        let parse = |s: &str| {
            s.parse::<usize>()
                .ok()
                .filter(|n| *n <= 16380 && n % 4 == 0)
        };
        let (no, yes) = destinations
            .split_once(',')
            .and_then(|(a, b)| Some((parse(a)?, parse(b)?)))
            .filter(|(a, b)| a != b && *a.min(b) > 0 && [*a, *b].contains(&bytes.len()))
            .ok_or("expected two distinct aligned exits including the end of the range")?;
        (Some([no, yes]), vec![])
    } else {
        (
            None,
            result.split(',').map(reg).collect::<Result<Vec<_>, _>>()?,
        )
    };
    let clobbers = if extra.is_empty() {
        Vec::new()
    } else {
        extra.split(',').map(reg).collect::<Result<Vec<_>, _>>()?
    };
    if clobbers.iter().any(|n| *n < 19) || clobbers.windows(2).any(|p| p[0] >= p[1]) {
        return Err("expected distinct extra clobbers in increasing order from x19 to x28".into());
    }
    if outputs.iter().any(|n| *n >= 16 && !clobbers.contains(n)) {
        return Err("a result outside x0 to x15 must be explicitly clobbered".into());
    }
    if outputs.len() > 2 || outputs.iter().collect::<BTreeSet<_>>().len() != outputs.len() {
        return Err("use one or two distinct registers for the results".into());
    }
    check_window(
        src,
        bytes,
        Window {
            inputs,
            outputs,
            clobbers,
            through: None,
            decision,
        },
        guided,
    )
}

fn check_window(src: &str, bytes: Vec<u8>, plan: Window, guided: bool) -> Result<Unit, String> {
    WINDOW
        .set(plan)
        .map_err(|_| "already checked a window".to_string())?;
    GIVEN
        .set(bytes)
        .map_err(|_| "already supplied machine code".to_string())?;
    turn(if guided { 0 } else { ALONE });
    let unit = super::compile(src, Goal::Proof)?;
    if Some(unit.image.as_slice()) != given() {
        return Err("the proof does not cover the exact instruction sequence".into());
    }
    Ok(unit)
}

pub(crate) fn window_declaration(src: &str) -> Result<Function, String> {
    let f = crate::parse::declaration(src)?;
    if f.signature.stack.unwrap_or(0) != 0
        || f.effects
        || f.others.len() > 1
        || !f.releases.is_empty()
    {
        return Err(
            "expected a stackless declaration with up to two results and no effects".into(),
        );
    }
    if f.signature.slots() > crate::model::DIRECT {
        return Err("an instruction range takes at most twelve input words".into());
    }
    f.signature.validate()?;
    Ok(f)
}

pub(super) fn declaration(src: &str) -> Result<Function, String> {
    let mut f = window_declaration(src)?;
    f.signature.stack = None;
    Ok(f)
}

static GIVEN: OnceLock<Vec<u8>> = OnceLock::new();
static TURNED: AtomicUsize = AtomicUsize::new(0);
static RAW: AtomicBool = AtomicBool::new(false);
static REACHED: AtomicUsize = AtomicUsize::new(0);

pub fn give(bytes: Vec<u8>) {
    GIVEN.get_or_init(|| bytes);
}

pub fn unreduced() {
    RAW.store(true, Ordering::Relaxed);
}

pub(crate) fn raw() -> bool {
    RAW.load(Ordering::Relaxed)
}

pub const SHAPES: [usize; 6] = [ALONE, 0, 1, 2, WRITTEN, VERSIONS];
const WRITTEN: usize = 3;
const ALONE: usize = 4;
const VERSIONS: usize = 5;
const BATCHED: usize = 6;
const ALIGNED: usize = 7;
const WAYS: usize = 64;
const HOPS: usize = 256;
const TURNS: u64 = 64;

pub fn shapes(function: &Function) -> impl Iterator<Item = usize> + '_ {
    let count = if function.hollow() {
        1
    } else {
        SHAPES.len() + 1
    };
    let group = std::iter::once_with(|| batches::schedule(function).map(|s| s.shape));
    SHAPES.into_iter().chain(group.flatten()).take(count)
}

pub fn turn(shape: usize) {
    TURNED.store(shape, Ordering::Relaxed);
}

pub(super) fn written_out() -> bool {
    TURNED.load(Ordering::Relaxed) == WRITTEN
}

pub(super) fn alone() -> bool {
    TURNED.load(Ordering::Relaxed) == ALONE
}

fn versioned() -> bool {
    TURNED.load(Ordering::Relaxed) == VERSIONS || batched()
}

pub(super) fn batched() -> bool {
    matches!(TURNED.load(Ordering::Relaxed), BATCHED | ALIGNED)
}

pub(super) fn aligned() -> bool {
    TURNED.load(Ordering::Relaxed) == ALIGNED
}

pub fn reached() -> usize {
    REACHED.swap(0, Ordering::Relaxed)
}

pub(super) fn turned(function: &mut Function) {
    match TURNED.load(Ordering::Relaxed) {
        0 => {}
        1 | VERSIONS => turn_all(&mut function.body, &foot),
        BATCHED | ALIGNED => {
            if let Some(body) = batches::schedule(function).and_then(|s| s.grouped()) {
                function.body = body;
            }
        }
        2 => turn_all(&mut function.body, &ahead),
        WRITTEN => function.body = write_out(&function.body, &mut 0),
        _ => signature_only(function),
    }
}

pub(super) fn signature_only(function: &mut Function) {
    let line = function.body.first().map_or(function.line, |l| l.0);
    let zero = |width: Width| match width {
        Width::Bool | Width::Enum(_) => Expr::Variant(width, 0),
        _ => Expr::Num(0),
    };
    let mut all = function.results().into_iter().map(zero).collect::<Vec<_>>();
    let last = match all.len() {
        1 => Stmt::Return(all.remove(0)),
        _ => Stmt::Give(all),
    };
    function.body = vec![Line(line, last)];
}

fn write_out(lines: &[Line], copies: &mut usize) -> Vec<Line> {
    let mut out = Vec::new();
    for Line(line, stmt) in lines {
        match stmt {
            Stmt::If(test, yes, no) => {
                let both = Stmt::If(test.clone(), write_out(yes, copies), write_out(no, copies));
                out.push(Line(*line, both));
            }
            Stmt::While(test, body) => {
                out.push(Line(
                    *line,
                    Stmt::While(test.clone(), write_out(body, copies)),
                ));
            }
            Stmt::For(var, low, high, body) => {
                let body = write_out(body, copies);
                match (low, high) {
                    (Expr::Num(low), Expr::Num(high))
                        if high.saturating_sub(*low) <= TURNS && !stops(&body) =>
                    {
                        each_turn(*line, var, *low..*high, body, (&mut out, copies));
                    }
                    _ => {
                        let own = Stmt::For(var.clone(), low.clone(), high.clone(), body);
                        out.push(Line(*line, own));
                    }
                }
            }
            _ => out.push(Line(*line, stmt.clone())),
        }
    }
    out
}

fn each_turn(
    line: usize,
    var: &str,
    range: std::ops::Range<u64>,
    mut body: Vec<Line>,
    (out, copies): (&mut Vec<Line>, &mut usize),
) {
    let mut all = Vec::new();
    if let Some(Line(_, Stmt::Invariant(claims))) = body.first_mut() {
        all = claims.drain(..).map(|c| c.1).collect();
        body.remove(0);
    }
    body.insert(
        0,
        Line(line, Stmt::Let(var.into(), Expr::Num(0), false, None)),
    );
    for k in range {
        *copies += 1;
        let mut turn = crate::parse::turn::copied(&body, *copies);
        if let Some(Line(_, Stmt::Let(_, value, ..))) = turn.first_mut() {
            *value = Expr::Num(k);
        }
        out.extend(turn);
        let mut now = all.clone();
        now.iter_mut().for_each(|c| c.settle(var, k + 1));
        if !now.is_empty() {
            out.push(Line(line, Stmt::State(now)));
        }
    }
}

fn stops(lines: &[Line]) -> bool {
    lines.iter().any(|l| match &l.1 {
        Stmt::Continue | Stmt::Break => true,
        Stmt::If(_, yes, no) => stops(yes) || stops(no),
        _ => false,
    })
}

type Shape = dyn Fn(usize, Condition, Condition, Vec<Line>, Option<Stmt>) -> Stmt;

fn turn_all(lines: &mut [Line], shape: &Shape) {
    for Line(line, stmt) in lines {
        match stmt {
            Stmt::If(_, yes, no) => {
                turn_all(yes, shape);
                turn_all(no, shape);
            }
            Stmt::While(Pace::Test(test), body) => {
                turn_all(body, shape);
                if !leaves(body) {
                    let (test, body) = (test.clone(), std::mem::take(body));
                    *stmt = shape(*line, test.clone(), test, body, None);
                }
            }
            Stmt::For(var, low, high, body) => {
                turn_all(body, shape);
                if !leaves(body) {
                    let own = Expr::Name(var.clone());
                    let first = Condition(low.clone(), Cmp::Lt, high.clone());
                    let test = Condition(own.clone(), Cmp::Lt, high.clone());
                    let next = Expr::Plus(own.into(), Expr::Num(1).into());
                    let mut body = std::mem::take(body);
                    body.push(Line(*line, Stmt::Set(var.clone(), next)));
                    let start = Stmt::Let(var.clone(), low.clone(), true, None);
                    *stmt = shape(*line, first, test, body, Some(start));
                }
            }
            _ => {}
        }
    }
}

fn ahead(
    line: usize,
    first: Condition,
    test: Condition,
    mut body: Vec<Line>,
    start: Option<Stmt>,
) -> Stmt {
    let mut turn = crate::parse::turn::copied(&body, 1);
    if matches!(turn.first(), Some(Line(_, Stmt::Invariant(_)))) {
        turn.remove(0);
    }
    if let (Some(_), Condition(own, Cmp::Lt, high)) = (&start, &test) {
        let most = Condition(own.clone(), Cmp::Le, high.clone());
        let most = (line, plainly(&most));
        match body.first_mut() {
            Some(Line(_, Stmt::Invariant(all))) => all.push(most),
            _ => body.insert(0, Line(line, Stmt::Invariant(vec![most]))),
        }
    }
    let start = start.into_iter().map(|s| Line(line, s));
    let inner = start.chain(turn);
    let inner = inner.chain([Line(line, Stmt::While(Pace::Test(test), body))]);
    Stmt::If(Guard::Test(line, first), inner.collect(), Vec::new())
}

fn foot(
    line: usize,
    first: Condition,
    test: Condition,
    body: Vec<Line>,
    start: Option<Stmt>,
) -> Stmt {
    let inner = start.into_iter().chain([bottom(line, test, body)]);
    let inner = inner.map(|s| Line(line, s)).collect();
    Stmt::If(Guard::Test(line, first), inner, Vec::new())
}

fn bottom(line: usize, test: Condition, mut body: Vec<Line>) -> Stmt {
    let mut all = match body.first() {
        Some(Line(_, Stmt::Invariant(all))) => all.clone(),
        _ => Vec::new(),
    };
    if !all.is_empty() {
        body.remove(0);
    }
    let stated = all.iter().map(|c| c.1.clone()).collect();
    all.push((line, plainly(&test)));
    body.insert(0, Line(line, Stmt::Invariant(all)));
    body.push(Line(line, Stmt::State(stated)));
    let stop = vec![Line(line, Stmt::Break)];
    let again = Guard::Test(line, test.clone());
    body.push(Line(line, Stmt::If(again, Vec::new(), stop)));
    Stmt::While(Pace::Test(test), body)
}

fn plainly(test: &crate::parse::Condition) -> crate::parse::Claim {
    crate::parse::Claim {
        range: None,
        guards: Vec::new(),
        goal: test.clone(),
    }
}

fn leaves(lines: &[Line]) -> bool {
    lines.iter().any(|l| match &l.1 {
        Stmt::Continue => true,
        Stmt::If(_, yes, no) => leaves(yes) || leaves(no),
        _ => false,
    })
}

pub fn given() -> Option<&'static [u8]> {
    GIVEN.get().map(Vec::as_slice)
}

struct Walk<'a> {
    agreement: Option<agreement::Agreement>,
    flow: &'a mut Flow,
    law: &'a Declaration,
    code: &'a [Insn],
    steps: &'a [Scalar],
    paces: &'a BTreeMap<Reg, i64>,
    live: &'a [BTreeSet<Reg>],
    uses_flags: &'a [bool],
    incoming: BTreeMap<usize, Comparison>,
    heads: BTreeSet<usize>,
    scans: BTreeMap<usize, cycles::Scan>,
    raws: &'a BTreeMap<Term, (Term, u64)>,
    at: BTreeMap<usize, usize>,
    segments: BTreeMap<usize, Segment>,
    links: BTreeMap<usize, State>,
    arms: BTreeSet<usize>,
    made: BTreeMap<usize, Term>,
    passed: BTreeSet<usize>,
    plan: BTreeMap<usize, Vec<Term>>,
    step_proofs: BTreeMap<usize, Vec<(Fact, String)>>,
    known: Vec<Fact>,
    open: Vec<(usize, usize, State)>,
    free: bool,
    split: Option<Fact>,
    turns: usize,
}

struct Stop {
    at: usize,
    state: State,
    memory: Option<Term>,
    flags: Option<Flags>,
}

struct Access {
    spot: Term,
    size: Size,
    signed: bool,
    next: Option<(Reg, Term)>,
    given: Option<Vec<Term>>,
}

#[derive(Clone, Copy)]
enum Flags {
    Compare {
        a: Term,
        b: Term,
        ordered: bool,
        signed: bool,
        wide: bool,
    },
    Carry(Term),
}

pub(super) fn branches_on_carry(step: Scalar, next: Option<Scalar>) -> bool {
    matches!(
        step,
        Scalar::Sum(
            true,
            false,
            true,
            0..=30,
            _,
            Second::Const(_) | Second::Reg(..)
        )
    ) && matches!(next, Some(Scalar::Test(2 | 3, _)))
}

fn carries(code: &mut [Insn], steps: &mut [Scalar]) {
    let targets: BTreeSet<_> = steps
        .iter()
        .enumerate()
        .filter_map(|(i, step)| step.lands(i).map(|(j, _)| j))
        .collect();
    for i in 1..steps.len() {
        let Scalar::Choice(true, false, true, d, [31, 31], 3) = steps[i] else {
            continue;
        };
        let Scalar::Sum(true, false, true, 31, n, Second::Reg(r, 0, 0)) = steps[i - 1] else {
            continue;
        };
        let (sum, carry) = (Insn::Cmn(n, r), Insn::Carry(d, 31));
        if !targets.contains(&i)
            && code[i - 1].encode() == sum.encode()
            && code[i].encode() == carry.encode()
        {
            code[i - 1] = sum;
            code[i] = carry;
            steps[i] = Scalar::Carry(d, n, r);
        }
    }
}

pub(super) fn adopt(
    part: &mut Part,
    bytes: &[u8],
    free: bool,
    function: &Function,
) -> Result<(), String> {
    let agreement = if alone() {
        agreement::Agreement::plan(&mut part.flow, function)?
    } else {
        None
    };
    read(part, bytes, free, alone(), agreement)
}

pub(super) fn leaf(part: &mut Part, bytes: &[u8]) -> Result<(), String> {
    read(part, bytes, true, true, None)
}

fn decoded(word: u32) -> Option<(Insn, Scalar)> {
    if word & 0xffe0_001f == 0xd420_0000 {
        return Some((Insn::Word(word), Scalar::Break));
    }
    let op = Insn::read(word)?;
    Some((op, op.scalar()?))
}

fn read(
    part: &mut Part,
    bytes: &[u8],
    free: bool,
    bare: bool,
    agreement: Option<agreement::Agreement>,
) -> Result<(), String> {
    let words = bytes
        .chunks(4)
        .map(|w| w.try_into().map(u32::from_le_bytes));
    let mut code = Vec::with_capacity(words.len());
    let mut steps = Vec::with_capacity(words.len());
    let cut = window_cut(bytes.len());
    for (i, word) in words.enumerate() {
        let word = word.map_err(|_| "the code does not end with a whole word".to_string())?;
        let (op, step) = through()
            .and_then(|t| t.step(4 * i))
            .or_else(|| decoded(word))
            .or_else(|| cut.map(|_| (Insn::Word(word), Scalar::Break)))
            .ok_or_else(|| format!("the word {word:08x} at byte {} {}", 4 * i, kind(word)))?;
        code.push(op);
        steps.push(step);
    }
    if let Some(window) = window() {
        if part.law.signature.slots() != window.inputs.len()
            || part.law.signature.stack.unwrap_or(0) != 0
            || part.law.signature.has_writes()
            || raw()
            || !part.law.signature.beside.all.is_empty()
            || !(1..=128).contains(&code.len())
        {
            return Err(
                "a window needs a read-only, stackless declaration and one register per input word"
                    .into(),
            );
        }
        let active = cut.map(|at| {
            steps[at / 4] = Scalar::Ret;
            let mut active = behind(&steps, 0);
            active.insert(0);
            active.remove(&(at / 4));
            for (i, word) in bytes.chunks_exact(4).enumerate() {
                if !active.contains(&i) {
                    steps[i] = Scalar::Ret;
                    code[i] = Insn::Word(u32::from_le_bytes(word.try_into().unwrap()));
                }
            }
            active
        });
        for (i, &step) in steps.iter().enumerate() {
            if active.as_ref().is_some_and(|set| !set.contains(&i)) {
                continue;
            }
            if let Some(route) = through() {
                if matches!(
                    step,
                    Scalar::Zero(..) | Scalar::Bit(..) | Scalar::Test(..) | Scalar::Jump(..)
                ) && !step
                    .lands(i)
                    .is_some_and(|(to, _)| to < steps.len() && route.branch(i * 4, to * 4))
                {
                    return Err(
                        "a jump leaves the selected call or lands inside the epilogue".into(),
                    );
                }
                if step.written().into_iter().any(|r| {
                    r >= 16
                        && !(SLOT..HIGH).contains(&r)
                        && !(r < 29 && window.clobbers.contains(&r))
                }) {
                    return Err(format!(
                        "a call writes an unsaved register at byte {}",
                        i * 4
                    ));
                }
                continue;
            }
            if matches!(
                step,
                Scalar::Zero(..) | Scalar::Bit(..) | Scalar::Test(..) | Scalar::Jump(..)
            ) && !conditional_exit(step, i, steps.len())
                && match window.decision {
                    Some(exits) => !step.lands(i).is_some_and(|(to, _)| {
                        to > i && to <= steps.len() || exits.contains(&(4 * to))
                    }),
                    None => {
                        (bare && window.outputs.len() != 2)
                            || !step.lands(i).is_some_and(|(to, _)| to <= steps.len())
                    }
                }
            {
                return Err(
                    "expected a loop inside the range or a conditional exit excluded by the declaration".into(),
                );
            }
            if matches!(step, Scalar::Break | Scalar::Ret)
                || step
                    .written()
                    .into_iter()
                    .any(|r| r >= 16 && !(SLOT..HIGH).contains(&r) && !window.clobbers.contains(&r))
            {
                return Err(
                    "expected a range writing only x0 through x15, scratch vector registers or declared clobbers without a trap or return".into(),
                );
            }
        }
        steps.push(Scalar::Ret);
        code.push(Insn::Ret);
        if let Some([no, yes]) = window.decision {
            steps.resize(no.max(yes) / 4 + 1, Scalar::Ret);
        }
    }
    carries(&mut code, &mut steps);
    let far = |s: &Scalar| matches!(s, Scalar::Place(..));
    if let Some(i) = steps.iter().position(far) {
        if part.law.signature.beside.all.is_empty() {
            let word = code[i].encode();
            return Err(format!(
                "the word {word:08x} at byte {} {}",
                4 * i,
                kind(word)
            ));
        }
        let placed = steps.iter().filter(|s| far(s)).flat_map(|s| s.written());
        let placed = placed.collect::<Vec<_>>();
        for op in &mut code {
            if matches!(op, Insn::Addi(_, n, _) if placed.contains(n)) {
                *op = Insn::Plain(op.encode());
            }
        }
    }
    let kept = |r: &Reg| (18..31).contains(r) && !window().is_some_and(|w| w.clobbers.contains(r));
    let writes = steps
        .iter()
        .map(|step| step.written().into_iter().find(kept));
    if let Some((at, r)) = writes.enumerate().find_map(|(i, r)| Some((4 * i, r?))) {
        return Err(format!(
            "the code writes register {r} at byte {at}, and a proved function leaves registers 18 to 30 as they were"
        ));
    }
    let low = |r: &Reg| (SLOT + 8..SLOT + 16).contains(r);
    let writes = steps
        .iter()
        .map(|step| step.written().into_iter().find(low));
    if let Some((at, r)) = writes.enumerate().find_map(|(i, r)| Some((4 * i, r?))) {
        return Err(format!(
            "the code writes register v{} at byte {at}, and a proved function leaves all 16 bytes of v8 to v15 as they were, where a C compiler keeps only the lower 8",
            r - SLOT
        ));
    }
    part.code.touched.retain(|&r| r < 31);
    part.code.linked = false;
    part.code.kept.clear();
    part.code.left.clear();
    part.code.spots.clear();
    let frame = framed(&steps, part.law.signature.stack)?;
    (part.code.frame, part.code.cells) = (frame, frame);
    (part.code.own, part.code.base) = (0, 0);
    part.code.depth = super::emit::Depth {
        unit: 0,
        base: frame.into(),
    };
    let mut starts = heads(&steps);
    let mut speeds = paces(steps.iter().copied());
    let mut start = State::new();
    for (&x, &r) in &part.code.segments[&part.flow.order[0]].entry {
        start.insert(r, x);
    }
    for slot in 0..part.law.signature.slots().min(crate::model::DIRECT) {
        let own = part.flow.term(Node::Arg(slot));
        start.entry(slot as Reg).or_insert(own);
    }
    if let Some(window) = window() {
        start = window
            .inputs
            .iter()
            .enumerate()
            .filter_map(|(i, &r)| r.map(|n| (n, start[&(i as Reg)])))
            .collect();
    }
    if steps.iter().any(|s| matches!(s, Scalar::Choice(..))) {
        part.flow.untangled();
    }
    let mut raws = BTreeMap::new();
    if raw() {
        for (r, bits) in crate::narrow::small(&part.law.signature) {
            let p = part.flow.params;
            part.flow.params += 1;
            let first = part.flow.order[0];
            let x = part.flow.term(Node::Param(p));
            let own = part.flow.term(Node::Arg(usize::from(r)));
            let size = part.flow.constant(1 << bits);
            let low = part.flow.term(Node::Mod(x, size));
            let most = part.flow.constant(u64::MAX);
            let block = &mut part.flow.blocks[first];
            block.params.push(p);
            block.inferred.push(Fact(low, Cmp::Eq, own));
            block.inferred.push(Fact(x, Cmp::Le, most));
            part.code.raw.push((p, r, bits));
            raws.insert(x, (own, 1 << bits));
            start.insert(r, x);
        }
    }
    part.flow.bare = bare;
    part.flow.others = true;
    part.flow.twins.clone_from(&part.law.signature.twins);
    if !bare && !part.flow.twins.is_empty() {
        return Err("'same or apart' has no reading here for code with a loop".into());
    }
    let result_words = part
        .flow
        .blocks
        .iter()
        .filter_map(|block| match &block.end {
            End::Return(_, values) => Some(values.len() as Reg),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    if window().is_some_and(|w| {
        w.outputs.len() + usize::from(w.decision.is_some()) != result_words as usize
    }) {
        return Err("expected one register per result word".into());
    }
    let mut needed = live(&steps, result_words);
    let uses_flags = live_flags(&steps);
    let mut guesses = vec![Vec::new()];
    let mut tried = 0;
    let limit = part.flow.blocks.len() + WAYS;
    let mut last = (0, "the code has no reading".to_string());
    while let Some(guess) = guesses.pop() {
        tried += 1;
        if tried > 20_000 {
            break;
        }
        let mut walk = Walk {
            agreement,
            flow: &mut part.flow,
            law: &part.law,
            code: &code,
            steps: &steps,
            paces: &speeds,
            live: &needed,
            uses_flags: &uses_flags,
            incoming: BTreeMap::new(),
            heads: starts.clone(),
            scans: BTreeMap::new(),
            raws: &raws,
            at: BTreeMap::new(),
            segments: BTreeMap::new(),
            links: BTreeMap::new(),
            arms: BTreeSet::new(),
            made: BTreeMap::new(),
            passed: BTreeSet::new(),
            plan: BTreeMap::new(),
            step_proofs: BTreeMap::new(),
            known: Vec::new(),
            open: Vec::new(),
            free,
            split: None,
            turns: 0,
        };
        match walk.whole(start.clone(), &guess) {
            Err(Wrong::Dispatch(k, test)) => {
                part.flow.version(k, test, limit)?;
                guesses = vec![Vec::new()];
            }
            Ok(()) => {
                REACHED.store(usize::MAX, Ordering::Relaxed);
                let segments = walk.segments;
                let order = part.flow.order.clone();
                part.code.segments = order
                    .iter()
                    .map(|k| (*k, segments.get(k).cloned().unwrap_or_default()))
                    .collect();
                part.code.placed.clone_from(&order);
                part.code.dead = order
                    .into_iter()
                    .filter(|k| !segments.contains_key(k))
                    .collect();
                part.code
                    .touched
                    .extend(steps.iter().flat_map(|step| step.written()));
                if window().is_some() {
                    if code.pop() != Some(Insn::Ret) {
                        return Err("missing end of window".into());
                    }
                    for seg in part.code.segments.values_mut() {
                        if seg.code.last() == Some(&Insn::Ret) {
                            seg.code.pop();
                        }
                    }
                }
                if let Some(route) = through() {
                    for (i, (op, bytes)) in code.iter_mut().zip(bytes.chunks_exact(4)).enumerate() {
                        let word = u32::from_le_bytes(bytes.try_into().unwrap());
                        if let Some(real) = route.physical(4 * i, word) {
                            *op = real;
                        }
                    }
                }
                part.code.size = 4 * code.len();
                part.code.flat = code;
                return Ok(());
            }
            Err(Wrong::Sure(at)) => {
                let (Scalar::Test(_, far) | Scalar::Zero(.., far)) = steps[at] else {
                    return Err("an unknown branch".into());
                };
                steps[at] = Scalar::Sure(far);
                starts = heads(&steps);
                speeds = paces(steps.iter().copied());
                needed = live(&steps, result_words);
                guesses = vec![Vec::new()];
            }
            Err(Wrong::More(n)) => {
                for i in (0..n).rev() {
                    let mut next = guess.clone();
                    next.push(i);
                    guesses.push(next);
                }
            }
            Err(Wrong::Not(text)) => {
                let all = walk.segments.values();
                let far = all.map(|s| s.code.len()).sum::<usize>() + walk.at.len();
                if far > last.0 || (through().is_some() && last.0 == 0) {
                    last = (far, text);
                }
            }
        }
    }
    REACHED.fetch_max(last.0, Ordering::Relaxed);
    Err(last.1)
}

fn kind(word: u32) -> &'static str {
    let field = |from: u32, bits: u32| word >> from & ((1 << bits) - 1);
    let memory = field(27, 1) == 1 && field(25, 1) == 0;
    let sum = field(24, 5) == 0b10001;
    let call = field(26, 6) == 0b100101 || word & 0xffff_fc1f == 0xd63f_0000;
    if call {
        "is a call"
    } else if field(24, 5) == 0b10000 {
        "takes an address outside of the code"
    } else if field(25, 3) == 0b111 || memory && field(26, 1) == 1 {
        "uses a vector or float register"
    } else if (memory || sum) && field(5, 5) == 31 || sum && field(29, 1) == 0 && field(0, 5) == 31
    {
        "uses the stack"
    } else {
        "has no reading here"
    }
}

impl Flow {
    pub(super) fn unplaced(&self) -> super::emit::Code {
        let mut code = super::emit::Code::again(&[]);
        code.placed.clone_from(&self.order);
        let all = self.order.iter().map(|&k| (k, Segment::default()));
        code.segments = all.collect();
        code
    }

    pub(super) fn older(&mut self, load: Term) -> Vec<Term> {
        let mut all = Vec::new();
        let mut at = load;
        while let Node::Load(memory, region, index, size) = self.node(at) {
            let Node::Store(before, other, place, value, width) = self.node(memory) else {
                break;
            };
            if self.bare && (region, index, size) == (other, place, width) {
                all.push(value);
                break;
            }
            let [(first, a), (second, b)] = [index, place].map(|x| self.slid_from(x));
            let away = region != other
                || first == second && (a + size.bytes() <= b || b + width.bytes() <= a);
            let kinds = [size, width].map(|s| s == Size::Byte);
            if !self.bare || !away || kinds[0] != kinds[1] {
                break;
            }
            at = self.term(Node::Load(before, region, index, size));
            all.push(at);
        }
        all
    }

    fn following(&mut self, from: usize, via: Option<Fact>) -> usize {
        let next = self.fork(Some(from), via, from);
        self.blocks[next].line = self.blocks[from].line;
        self.blocks[next].memory = self.blocks[from].left;
        self.blocks[next].left = self.blocks[from].left;
        self.blocks[next].entries = vec![from];
        next
    }

    fn untangled(&mut self) {
        for k in self.order.clone() {
            let End::Branch(fact, yes, no) = self.blocks[k].end else {
                continue;
            };
            let mut ends = [(yes, fact), (no, fact.invert())];
            for (to, via) in &mut ends {
                if self.blocks[*to].entries.len() < 2 || self.repeats(*to) {
                    continue;
                }
                let own = self.following(k, Some(*via));
                self.blocks[own].end = End::Jump(*to, Vec::new());
                for from in &mut self.blocks[*to].entries {
                    if *from == k {
                        *from = own;
                    }
                }
                let at = self.order.iter().position(|b| *b == k);
                self.order.insert(at.map_or(0, |at| at + 1), own);
                *to = own;
            }
            self.blocks[k].end = End::Branch(fact, ends[0].0, ends[1].0);
        }
    }
}

enum Wrong {
    More(usize),
    Sure(usize),
    Dispatch(usize, Fact),
    Not(String),
}

impl From<String> for Wrong {
    fn from(text: String) -> Self {
        Self::Not(text)
    }
}

fn conditional_exit(step: Scalar, at: usize, count: usize) -> bool {
    matches!(
        step,
        Scalar::Zero(..) | Scalar::Bit(..) | Scalar::Test(0..=13, _)
    ) && step.lands(at).is_none_or(|(to, _)| to > count)
}

fn lands(steps: &[Scalar], at: usize) -> Option<(usize, bool)> {
    let step = steps[at];
    let inside = |&(to, always): &(usize, bool)| always || to < steps.len();
    step.lands(at).filter(|_| !step.step()).filter(inside)
}

fn target(at: usize, far: i64) -> usize {
    at.wrapping_add_signed(far as isize / 4)
}

fn nexts(steps: &[Scalar], i: usize) -> impl Iterator<Item = usize> {
    let step = steps[i];
    let sure = match step {
        Scalar::Sure(far) => Some(target(i, far)),
        _ => None,
    };
    let (far, near) = match lands(steps, i).or(sure.map(|to| (to, true))) {
        Some((to, always)) => (Some(to), !always),
        None => (None, !matches!(step, Scalar::Ret | Scalar::Break)),
    };
    let size = steps.len();
    let all = far.into_iter().chain(near.then_some(i + 1));
    all.filter(move |to| *to < size)
}

fn behind(steps: &[Scalar], from: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut open = vec![from];
    while let Some(i) = open.pop() {
        open.extend(nexts(steps, i).filter(|to| seen.insert(*to)));
    }
    seen
}

fn heads(steps: &[Scalar]) -> BTreeSet<usize> {
    let all = (0..steps.len()).map(|i| behind(steps, i));
    let all = all.collect::<Vec<_>>();
    let mut out = BTreeSet::new();
    for i in 0..steps.len() {
        out.extend(nexts(steps, i).filter(|to| all[*to].contains(to) && !all[*to].contains(&i)));
    }
    out
}

fn framed(steps: &[Scalar], room: Option<u64>) -> Result<u16, String> {
    let moves = |s: &Scalar| matches!(s, Scalar::Frame(..));
    let Some(&Scalar::Frame(true, n)) = steps.first() else {
        return match steps.iter().any(moves) {
            true => Err("the code moves the stack pointer after its first word".into()),
            false => Ok(0),
        };
    };
    let returns = (1..steps.len()).filter(|&i| steps[i] == Scalar::Ret);
    let left = returns
        .clone()
        .filter(|i| steps[i - 1] == Scalar::Frame(false, n));
    let inside = (0..steps.len()).filter_map(|i| lands(steps, i).map(|x| x.0));
    let straight = inside.clone().all(|to| to > 0 && steps[to] != Scalar::Ret);
    if steps.iter().filter(|s| moves(s)).count() != 1 + returns.clone().count()
        || left.count() != returns.count()
        || !straight
    {
        return Err("the code moves the stack pointer in a way that has no reading here".into());
    }
    match room {
        None => Err(format!(
            "the code uses {n} bytes of stack, and the function does not say 'stack {n}'"
        )),
        Some(most) if n > most => Err(format!(
            "the code uses {n} bytes of stack, and the function allows {most}"
        )),
        _ => u16::try_from(n).map_err(|_| "a frame too large for this reading".into()),
    }
}

fn paces(steps: impl IntoIterator<Item = Scalar>) -> BTreeMap<Reg, i64> {
    let mut all = BTreeMap::<Reg, Vec<Option<i64>>>::new();
    for step in steps {
        let pace = match step {
            Scalar::Pair(_, _, _, n, At::Near(1 | 2, k)) if batched() => Some((n, k.cast_signed())),
            _ => step.pace(),
        };
        for r in step.written() {
            let own = pace.filter(|p| p.0 == r).map(|p| p.1);
            all.entry(r).or_default().push(own);
        }
    }
    let all = all.into_iter().filter_map(|(r, ways)| {
        let mut ways = ways.into_iter().flatten();
        let first = ways.next()?;
        ways.all(|k| k == first).then_some((r, first))
    });
    all.collect()
}

fn live_flags(steps: &[Scalar]) -> Vec<bool> {
    let mut live = vec![false; steps.len()];
    loop {
        let mut changed = false;
        for i in (0..steps.len()).rev() {
            if live[i] {
                continue;
            }
            live[i] = match steps[i] {
                Scalar::Choice(..) | Scalar::Also(..) | Scalar::Test(..) | Scalar::Carry(..) => {
                    true
                }
                Scalar::Sum(_, _, true, ..) | Scalar::Logic(_, 3, ..) => false,
                _ => nexts(steps, i).any(|to| live[to]),
            };
            changed |= live[i];
        }
        if !changed {
            return live;
        }
    }
}

fn live(steps: &[Scalar], result_words: Reg) -> Vec<BTreeSet<Reg>> {
    let mut out = vec![BTreeSet::new(); steps.len()];
    loop {
        let mut altered = false;
        for i in (0..steps.len()).rev() {
            let step = steps[i];
            let mut now = BTreeSet::new();
            if step == Scalar::Ret {
                if let Some(window) = window() {
                    now.extend(window.outputs.iter().copied());
                } else {
                    now.extend(0..result_words);
                }
            }
            for to in nexts(steps, i) {
                now.extend(out[to].iter().copied());
            }
            for r in step.written() {
                now.remove(&r);
            }
            now.extend(step.used());
            if now != out[i] {
                out[i] = now;
                altered = true;
            }
        }
        if !altered {
            return out;
        }
    }
}

impl Walk<'_> {
    fn whole(&mut self, start: State, guess: &[usize]) -> Result<(), Wrong> {
        self.scans = self.scans();
        if window().is_some_and(|w| w.through.is_none() && w.decision.is_none())
            && self.flow.bare
            && self
                .steps
                .iter()
                .enumerate()
                .any(|(i, s)| s.lands(i).is_some_and(|(to, _)| to < self.steps.len()))
            && (self.heads.is_empty() || self.scans.len() != self.heads.len())
        {
            return Err(Wrong::Not("a branch needs a loop proof".into()));
        }
        let mut left = guess.iter().copied();
        self.open.push((self.flow.order[0], 0, start));
        while let Some((k, at, state)) = self.open.pop() {
            let Some(needed) = self.live.get(at) else {
                return Err(Wrong::Not("the code runs over its end".into()));
            };
            let state = state.into_iter().filter(|e| needed.contains(&e.0));
            self.block(k, at, state.collect(), &mut left)?;
        }
        Ok(())
    }

    fn block(
        &mut self,
        k: usize,
        at: usize,
        state: State,
        guess: &mut impl Iterator<Item = usize>,
    ) -> Result<(), Wrong> {
        if let Some(&old) = self.at.get(&k) {
            return match old == at {
                true => Err(Wrong::Not(
                    "the code joins two ways that the source keeps apart".into(),
                )),
                false => Err(Wrong::Not(
                    "the code has one step of the source at two places".into(),
                )),
            };
        }
        self.at.insert(k, at);
        if self.flow.bare {
            self.made.clear();
            self.passed.clear();
            self.plan.clear();
            self.step_proofs.clear();
        }
        let mut segment = Segment {
            offset: 4 * at,
            comparison: self.incoming.remove(&k),
            ..Segment::default()
        };
        let end = self.flow.blocks[k].end.clone();
        let choice = self.flow.joined(k);
        let memory = self.flow.blocks[k].memory;
        self.known = self.flow.globals.clone();
        self.known.extend(self.flow.facts_after(k));
        let most = self.flow.constant(u64::MAX);
        for i in 0..self.law.signature.slots() {
            let own = self.flow.term(Node::Arg(i));
            self.known.push(Fact(own, Cmp::Le, most));
        }
        if self.flow.bare {
            self.bounded_difference(k);
            self.cursor_facts(k);
        }
        let mut terms = Vec::new();
        for Fact(a, _, b) in self.known.clone() {
            self.flow.subterms(a, &mut terms);
            self.flow.subterms(b, &mut terms);
        }
        terms.retain(|x| matches!(self.flow.node(*x), Node::Div(..) | Node::Mod(..)));
        terms.sort_unstable();
        terms.dedup();
        for x in terms {
            let all = self.flow.axioms(x, false).into_iter();
            let all = all.filter(|a| a.guards.is_empty()).map(|a| a.fact);
            self.known.extend(all);
        }
        let mut state = state;
        for x in state.values_mut() {
            *x = self.settled(*x);
        }
        for (h, g) in self.flow.twins.clone() {
            let [h, g] = [h, g].map(|slot| self.flow.term(Node::Arg(slot)));
            if self.known.contains(&Fact(g, Cmp::Eq, h)) {
                state.values_mut().filter(|x| **x == g).for_each(|x| *x = h);
            }
        }
        segment.entry = state.iter().map(|(&r, &x)| (x, r)).collect();
        segment.seats = state.iter().map(|(&r, &x)| (r, x)).collect();
        match end {
            End::Return(..) if self.flow.bare && self.splits(k, at, &state, &mut segment)? => {}
            End::Return(..) if versioned() && self.exit(k, at, &state, &mut segment)? => {}
            End::Return(line, answers) => {
                let count = answers.len();
                let stop = self.run(segment.comparison, at, state, memory, |i, step| {
                    i > at && step == Scalar::Ret
                })?;
                if let Some(&x) = stop.state.get(&0).filter(|_| !self.free) {
                    let lane = matches!(self.flow.node(x), Node::Lane(..));
                    if lane && answers.first() != Some(&x) {
                        return Err(Wrong::Not("the code returns a lane of a vector".into()));
                    }
                }
                if let Some([no, yes]) = window().and_then(|w| w.decision) {
                    if !self.free || count != 1 || ![no, yes].contains(&(4 * stop.at)) {
                        return Err(Wrong::Not(
                            "the path does not end at a selected exit".into(),
                        ));
                    }
                    if at < stop.at {
                        segment.code = self.code[at..stop.at].to_vec();
                    }
                    let bit = self.flow.constant(u64::from(4 * stop.at == yes));
                    self.flow.blocks[k].end = End::Return(line, vec![bit]);
                } else {
                    if self.code.get(stop.at) != Some(&Insn::Ret) {
                        return Err(Wrong::Not("a branch before the return".into()));
                    }
                    segment.code = self.code[at..=stop.at].to_vec();
                    let given = (0..count as Reg).map(|r| {
                        let reg = window().map_or(r, |w| w.outputs[r as usize]);
                        stop.state.get(&reg).copied()
                    });
                    if let Some(all) = given.collect::<Option<Vec<_>>>().filter(|_| self.free) {
                        self.flow.blocks[k].end = End::Return(line, all);
                    }
                }
                if let Some(last) = stop.memory.filter(|_| memory.is_some()) {
                    self.leaves_with(k, last);
                }
                if self.flow.bare {
                    self.told_of(k);
                }
            }
            End::Jump(to, _) => {
                let placed = self.at.get(&to).copied();
                let header = self.flow.repeats(to);
                let heads = self.heads.clone();
                let joints = match placed.is_none() && !header && self.arms.contains(&k) {
                    true => self.joints(at),
                    false => Vec::new(),
                };
                let joint = match joints.len() {
                    0 | 1 => joints.first().copied(),
                    n => Some(joints[guess.next().ok_or(Wrong::More(n))?]),
                };
                let mut stop =
                    self.run(segment.comparison, at, state, memory, |i, _| {
                        match placed.or(joint) {
                            Some(to) => i == to,
                            None => !header || heads.contains(&i),
                        }
                    })?;
                if versioned()
                    && header
                    && placed.is_none()
                    && !heads.contains(&stop.at)
                    && matches!(lands(self.steps, stop.at), Some((_, false)))
                {
                    let test = self.test(self.steps[stop.at], &stop)?;
                    self.dispatch(k, &stop, test)?;
                }
                segment.code = self.code[at..stop.at].to_vec();
                if let Some((next, true)) =
                    lands(self.steps, stop.at).filter(|_| placed != Some(stop.at))
                {
                    segment.code.push(self.code[stop.at]);
                    stop.at = next;
                }
                self.cross(k, to, stop, guess)?;
            }
            End::Branch(fact, yes, no) => {
                let known = self.known.clone();
                let sure = [(fact, yes), (fact.invert(), no)];
                let sure = sure.into_iter().find(|s| self.flow.entails(&known, s.0));
                if let Some((_, to)) = sure {
                    segment.sure = Some(to);
                    self.keep_comparison(&segment, [to]);
                    self.open.push((to, at, state));
                } else {
                    let before = segment.clone();
                    let ways = (k, fact, yes, no);
                    match self.taken(at, &state, memory, ways, choice, &mut segment) {
                        Ok(all) => self.open.extend(all),
                        Err(e @ Wrong::Dispatch(..)) => return Err(e),
                        Err(_) if self.chooses(at) => {
                            segment = before;
                            self.arms.extend([yes, no]);
                            self.keep_comparison(&segment, [yes, no]);
                            self.open.push((no, at, state.clone()));
                            self.open.push((yes, at, state));
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
            _ => return Err(Wrong::Not("a call has no reading here".into())),
        }
        let own = at..at + segment.code.len();
        let made = self.made.iter().filter(|e| own.contains(e.0));
        segment.made = made.map(|(&i, &x)| (i - at, x)).collect();
        let around = |x: Term| {
            matches!(
                self.flow.node(x),
                Node::Wrap(_) | Node::Mod(..) | Node::Bits(Logic::Minus, ..)
            )
        };
        let sums = segment.made.iter().filter(|(&i, &x)| {
            use Insn::{Add, Addi, Mul, Sub, Subi};
            let op = segment.code.get(i);
            matches!(op, Some(Add(..) | Addi(..) | Mul(..) | Sub(..) | Subi(..))) && around(x)
        });
        segment.wraps = sums.map(|(&i, _)| i).collect();
        let passed = self.passed.iter().filter(|i| own.contains(i));
        segment.passed = passed.map(|i| i - at).collect();
        let sure = |i: &&usize| matches!(self.steps[at + **i], Scalar::Sure(_));
        segment.hops = segment.passed.iter().filter(sure).copied().collect();
        let plan = self.plan.iter().filter(|e| own.contains(e.0));
        segment.plan = plan.map(|(&i, all)| (i - at, all.clone())).collect();
        segment.step_proofs = self
            .step_proofs
            .range(own)
            .map(|(&i, pairs)| (i - at, pairs.clone()))
            .collect();
        self.segments.insert(k, segment);
        Ok(())
    }

    fn pair(&mut self) -> Option<Fact> {
        let all = self.flow.twins.clone().into_iter();
        let all = all.map(|(h, g)| {
            let [h, g] = [h, g].map(|slot| self.flow.term(Node::Arg(slot)));
            Fact(g, Cmp::Eq, h)
        });
        let all = all.collect::<Vec<_>>();
        let open = |f: &Fact| !self.known.contains(f) && !self.known.contains(&f.invert());
        all.into_iter().find(open)
    }

    fn splits(
        &mut self,
        k: usize,
        at: usize,
        state: &State,
        segment: &mut Segment,
    ) -> Result<bool, Wrong> {
        let memory = self.flow.blocks[k].memory;
        self.split = self.pair();
        let cuts = self.scans.keys().copied().collect::<BTreeSet<_>>();
        let begins = self.flow.repeats(k);
        let made = match self.split {
            Some(_) => Err(Wrong::Not("two slices may be the same".into())),
            None => self.run(segment.comparison, at, state.clone(), memory, |i, _| {
                (i != at || !begins) && cuts.contains(&i)
            }),
        };
        let (fact, branch) = match (made, self.split.take()) {
            (Err(_), Some(fact)) => (fact, false),
            (Err(e), None) => return Err(e),
            (Ok(stop), _) if (stop.at != at || !begins) && cuts.contains(&stop.at) => {
                segment.code = self.code[at..stop.at].to_vec();
                if let Some(last) = stop.memory.filter(|_| memory.is_some()) {
                    self.leaves_with(k, last);
                }
                return self.loop_edge(k, stop.at, stop.state).map(|()| true);
            }
            (Ok(stop), _) => match self.steps[stop.at] {
                Scalar::Ret => return Ok(false),
                step => {
                    let Some((to, always)) = lands(self.steps, stop.at) else {
                        return Err(Wrong::Not("the code leaves in the middle".into()));
                    };
                    let test = match always {
                        true => None,
                        false => Some(self.test(step, &stop)?),
                    };
                    match test.filter(|t| !self.flow.entails(&self.known, *t)) {
                        None => return self.hop(k, at, to, stop, segment).map(|()| true),
                        Some(test) => {
                            if let Some(last) = stop.memory.filter(|_| memory.is_some()) {
                                self.leaves_with(k, last);
                            }
                            (test, true)
                        }
                    }
                }
            },
        };
        if self.flow.blocks.len() > WAYS + self.turns {
            return Err(Wrong::Not(match self.heads.is_empty() {
                true => "the code has too many ways".into(),
                false => "the code repeats itself".into(),
            }));
        }
        let [yes, no] = [fact, fact.invert()].map(|via| {
            let own = self.flow.following(k, Some(via));
            self.flow.blocks[own].end = self.flow.blocks[k].end.clone();
            let place = self.flow.order.iter().position(|b| *b == k);
            let place = place.map_or(0, |at| at + 1);
            self.flow.order.insert(place, own);
            own
        });
        self.flow.blocks[k].end = End::Branch(fact, yes, no);
        if branch {
            let all = self.taken(at, state, memory, (k, fact, yes, no), None, segment)?;
            let mut terms = Vec::new();
            self.flow.subterms(fact.0, &mut terms);
            self.flow.subterms(fact.2, &mut terms);
            for (&i, parts) in self.plan.range(at..at + segment.code.len()) {
                if matches!(self.steps[i], Scalar::One(..)) {
                    terms.extend(parts.iter().skip(1));
                }
            }
            terms.sort_unstable();
            terms.dedup();
            self.read_whole(k, &terms, &[]);
            terms.retain(|&x| matches!(self.flow.node(x), Node::Bits(Logic::Minus, ..)));
            self.typed(k, terms);
            self.open.extend(all);
        } else {
            let to = at + usize::from(matches!(self.steps[at], Scalar::Frame(true, _)));
            segment.code = self.code[at..to].to_vec();
            self.arms.extend([yes, no]);
            self.keep_comparison(segment, [yes, no]);
            self.open.push((no, to, state.clone()));
            self.open.push((yes, to, state.clone()));
        }
        Ok(true)
    }

    fn hop(
        &mut self,
        k: usize,
        at: usize,
        to: usize,
        stop: Stop,
        segment: &mut Segment,
    ) -> Result<(), Wrong> {
        self.turns += 1;
        if self.turns > HOPS {
            return Err(Wrong::Not("the code repeats itself".into()));
        }
        segment.code = self.code[at..=stop.at].to_vec();
        if let Some(last) = stop.memory.filter(|_| self.flow.blocks[k].memory.is_some()) {
            self.leaves_with(k, last);
        }
        if self.scans.contains_key(&to) {
            return self.loop_edge(k, to, stop.state);
        }
        let own = self.flow.following(k, None);
        self.flow.blocks[own].end = self.flow.blocks[k].end.clone();
        let place = self.flow.order.iter().position(|b| *b == k);
        self.flow.order.insert(place.map_or(0, |at| at + 1), own);
        self.flow.blocks[k].end = End::Jump(own, Vec::new());
        let mut terms = Vec::new();
        for &x in stop.state.values() {
            self.flow.subterms(x, &mut terms);
        }
        terms.sort_unstable();
        terms.dedup();
        self.read_whole(k, &terms, &[]);
        self.typed(k, terms);
        self.forward_comparison(own, to, stop.flags);
        self.open.push((own, to, stop.state));
        Ok(())
    }

    fn told_of(&mut self, k: usize) {
        let block = &self.flow.blocks[k];
        let (left, memory) = (block.left, block.memory);
        let End::Return(_, answer) = block.end.clone() else {
            return;
        };
        let first = self.flow.term(Node::Memory);
        let left = left.or(memory).unwrap_or(first);
        let mut terms = Vec::new();
        let laws = self.law.laws.iter();
        let laws = laws.filter_map(|o| self.flow.adopt(self.law, o));
        let mut claims = laws.collect::<Vec<_>>();
        claims.extend(self.flow.ensures.iter().cloned());
        claims.retain(|c| c.bound.is_none());
        for claim in claims {
            let claim = self.flow.finished(&claim, &answer, left);
            for Fact(a, _, b) in claim.guards.iter().chain([&claim.goal]) {
                self.flow.subterms(*a, &mut terms);
                self.flow.subterms(*b, &mut terms);
            }
        }
        terms.sort_unstable();
        terms.dedup();
        terms.retain(|&x| {
            let mut own = Vec::new();
            self.flow.subterms(x, &mut own);
            let bound = |y: &Term| matches!(self.flow.node(*y), Node::Param(_));
            !own.iter().any(|y| bound(y) && !self.raws.contains_key(y))
        });
        let mut made = Vec::new();
        for &x in &answer {
            self.flow.subterms(x, &mut made);
        }
        self.read_whole(k, &terms, &made);
        self.typed(k, terms);
        let mut tested = Vec::new();
        for Fact(a, _, b) in self.flow.facts_before(k) {
            self.flow.subterms(a, &mut tested);
            self.flow.subterms(b, &mut tested);
        }
        tested.sort_unstable();
        tested.dedup();
        tested.reverse();
        if let (Some(law), [result]) = (self.agreement, answer.as_slice()) {
            law.finish(self.flow, k, *result, &tested);
        }
        let zero = self.flow.constant(0);
        let mixes = |x: &Term| {
            matches!(
                self.flow.node(*x),
                Node::Mod(..) | Node::Bits(Logic::Or | Logic::Xor, ..)
            )
        };
        tested.retain(mixes);
        for x in tested
            .into_iter()
            .filter(|_| self.flow.bare)
            .collect::<Vec<_>>()
        {
            let none = match self.flow.node(x) {
                Node::Mod(..) => Fact(x, Cmp::Ne, zero),
                _ => Fact(x, Cmp::Eq, zero),
            };
            let known = self.flow.facts_after(k);
            if !known.contains(&none) && !self.flow.entails(&known, none) {
                continue;
            }
            for axiom in self.flow.axioms(x, false) {
                if axiom.guards == [none] && !self.flow.facts_after(k).contains(&axiom.fact) {
                    self.flow.blocks[k].items.push(Item::Typed(x, axiom.fact));
                }
            }
        }
    }

    fn typed(&mut self, k: usize, terms: Vec<Term>) {
        for x in terms {
            for axiom in self.flow.axioms(x, false) {
                let mut before = self.flow.facts_after(k);
                before.extend_from_slice(&self.flow.globals);
                let sure = |g: &Fact| self.flow.entails(&before, *g);
                let known = before.contains(&axiom.fact) || self.flow.vague(x, &axiom.fact);
                if !known && axiom.guards.iter().all(sure) {
                    let block = &mut self.flow.blocks[k];
                    block.items.push(Item::Typed(x, axiom.fact));
                }
            }
        }
    }

    fn read_whole(&mut self, k: usize, terms: &[Term], made: &[Term]) {
        for &x in terms.iter().filter(|_| self.flow.bare).collect::<Vec<_>>() {
            let Node::Load(memory, region, index, size) = self.flow.node(x) else {
                continue;
            };
            let Ok(most) = u64::try_from(size.limit() - 1) else {
                continue;
            };
            let last = self.flow.constant(size.bytes() - 1);
            let last = self.flow.term(Node::Add(index, last));
            let inside = Fact(last, Cmp::Lt, self.flow.extent(region));
            let small = Fact(x, Cmp::Le, self.flow.constant(most));
            let mut parts = Vec::new();
            self.flow.subterms(index, &mut parts);
            let address = parts
                .iter()
                .copied()
                .filter(|x| terms.binary_search(x).is_ok())
                .collect();
            self.typed(k, address);
            let mut known = self.flow.facts_after(k);
            known.extend(self.known.iter().copied());
            let first = matches!(self.flow.node(memory), Node::Memory);
            let gaps = parts.iter().all(|y| match self.flow.node(*y) {
                Node::Sub(a, b) => self.flow.entails(&known, Fact(b, Cmp::Le, a)),
                _ => true,
            });
            let fits = gaps && self.flow.entails(&known, inside);
            let whole = self.counted(region, index, size, inside);
            if !fits && !made.contains(&x) {
                continue;
            }
            let block = &mut self.flow.blocks[k];
            if !fits || first && whole != inside && !known.contains(&whole) {
                let need = Item::Need(block.line, crate::model::Reason::Access, whole.into());
                block.items.push(need);
            }
            if (first || block.left == Some(memory)) && !known.contains(&small) {
                block.items.push(Item::Typed(x, small));
            }
        }
    }

    fn counted(&mut self, region: Region, index: Term, size: Size, inside: Fact) -> Fact {
        let width = self.flow.constant(size.bytes());
        let first = match (self.flow.node(index), self.flow.number(index)) {
            (Node::Mul(i, n), _) if n == width => i,
            (_, Some(at)) if at % size.bytes() == 0 => self.flow.constant(at / size.bytes()),
            _ => return inside,
        };
        Fact(first, Cmp::Lt, self.flow.length(region))
    }

    fn astray(&mut self, k: usize, x: Term) -> Option<Fact> {
        let Node::Store(_, region, index, _, size) = self.flow.node(x) else {
            return None;
        };
        if !self.flow.bare {
            return None;
        }
        let end = self.flow.constant(size.bytes() - 1);
        let end = self.flow.term(Node::Add(index, end));
        let inside = Fact(end, Cmp::Lt, self.flow.extent(region));
        let mut known = self.flow.facts_after(k);
        known.extend(self.known.iter().copied());
        (!self.flow.entails(&known, inside)).then(|| self.counted(region, index, size, inside))
    }

    fn leaves_with(&mut self, k: usize, last: Term) {
        let mut all = Vec::new();
        let mut at = last;
        while let Node::Store(before, ..) = self.flow.node(at) {
            all.push(at);
            at = before;
        }
        let block = &mut self.flow.blocks[k];
        let old = |x: &Term| {
            let same = |i: &Item| matches!(i, Item::Write(y) if y == x);
            block.items.iter().any(same)
        };
        all.retain(|x| !old(x));
        if self.flow.blocks[k].left != Some(last) {
            let mut read = Vec::new();
            for &x in &all {
                if let Node::Store(_, _, _, value, Size::Byte) = self.flow.node(x) {
                    self.flow.subterms(value, &mut read);
                }
            }
            read.sort_unstable();
            read.dedup();
            let most = self.flow.constant(u64::from(u8::MAX));
            if !self.flow.bare {
                read.clear();
            }
            for x in read {
                let first = |flow: &Flow, m| matches!(flow.node(m), Node::Memory);
                if matches!(self.flow.node(x), Node::Load(m, _, _, Size::Byte) if first(self.flow, m))
                {
                    let typed = Item::Typed(x, Fact(x, Cmp::Le, most));
                    self.flow.blocks[k].items.push(typed);
                } else if let Node::Bits(..) = self.flow.node(x) {
                    let all = self.flow.axioms(x, false).into_iter();
                    let all = all.filter(|a| a.guards.is_empty());
                    let all = all.map(|a| Item::Typed(x, a.fact));
                    self.flow.blocks[k].items.extend(all);
                }
            }
            for x in all.into_iter().rev() {
                if let Some(whole) = self.astray(k, x) {
                    let line = self.flow.blocks[k].line;
                    let need = Item::Need(line, crate::model::Reason::Access, whole.into());
                    self.flow.blocks[k].items.push(need);
                }
                if let Node::Store(_, _, _, value, Size::Byte) = self.flow.node(x) {
                    let block = &mut self.flow.blocks[k];
                    if self.flow.bare && !block.loops.is_empty() {
                        let small = Fact(value, Cmp::Le, most);
                        block
                            .items
                            .push(Item::Need(block.line, Size::Byte.reason(), small.into()));
                    }
                }
                self.flow.blocks[k].items.push(Item::Write(x));
            }
            self.flow.blocks[k].left = Some(last);
        }
    }

    fn chooses(&self, at: usize) -> bool {
        let straight = (at..self.steps.len())
            .take_while(|&i| self.steps[i] != Scalar::Ret && lands(self.steps, i).is_none());
        let mut straight = straight.map(|i| self.steps[i]);
        straight.any(|step| matches!(step, Scalar::Choice(..) | Scalar::Also(..)))
    }

    fn joints(&self, at: usize) -> Vec<usize> {
        let straight = (at..self.steps.len())
            .take_while(|&i| self.steps[i] != Scalar::Ret && lands(self.steps, i).is_none());
        let chosen = straight.filter(|&i| matches!(self.steps[i], Scalar::Choice(..)));
        let mut out = chosen.map(|i| i + 1).collect::<Vec<_>>();
        out.reverse();
        out
    }

    fn keep_comparison(&mut self, segment: &Segment, targets: impl IntoIterator<Item = usize>) {
        if let Some(prior) = segment.comparison {
            self.incoming
                .extend(targets.into_iter().map(|to| (to, prior)));
        }
    }

    fn forward_comparison(&mut self, k: usize, at: usize, flags: Option<Flags>) {
        if self.uses_flags.get(at) != Some(&true) {
            return;
        }
        if let Some(Flags::Compare {
            a,
            b,
            ordered: true,
            signed: true,
            wide,
        }) = flags
        {
            self.incoming.insert(k, Comparison { a, b, wide });
        }
    }

    fn taken(
        &mut self,
        at: usize,
        state: &State,
        memory: Option<Term>,
        (k, fact, yes, no): (usize, Fact, usize, usize),
        choice: Option<Choice>,
        segment: &mut Segment,
    ) -> Result<Vec<(usize, usize, State)>, Wrong> {
        let known = self.known.clone();
        if let Some(choice) = choice.filter(|_| self.offers(at)) {
            let choices = |_, step| matches!(step, Scalar::Choice(..));
            let stop = self.run(segment.comparison, at, state.clone(), memory, choices)?;
            let Some(&step @ Scalar::Choice(.., d, _, _)) = self.steps.get(stop.at) else {
                return Err(Wrong::Not("a branch before a choice".into()));
            };
            self.elected(step, &stop, fact, choice.values)?;
            segment.code = self.code[at..=stop.at].to_vec();
            segment.choice = Some(choice);
            segment.jumped = Some(choice.to);
            let mut state = stop.state;
            state.insert(d, choice.own);
            for arm in choice.arms {
                self.segments.insert(
                    arm,
                    Segment {
                        offset: 4 * (stop.at + 1),
                        ..Segment::default()
                    },
                );
            }
            self.forward_comparison(choice.to, stop.at + 1, stop.flags);
            Ok(vec![(choice.to, stop.at + 1, state)])
        } else {
            let stop = self.run(segment.comparison, at, state.clone(), memory, |_, _| false)?;
            let step = self.steps[stop.at];
            let byte = 4 * stop.at;
            let (to, always) = lands(self.steps, stop.at).ok_or_else(|| {
                let op = if step == Scalar::Ret {
                    "return"
                } else {
                    "stop"
                };
                format!("a {op} at byte {byte} before a branch")
            })?;
            if always {
                return Err(Wrong::Not(format!("a jump at byte {byte} before a branch")));
            }
            segment.code = self.code[at..=stop.at].to_vec();
            let test = self.test(step, &stop)?;
            let holds = |a: Fact, b: Fact| {
                let mut all = known.clone();
                all.push(a);
                self.flow.entails(&all, b)
            };
            let (far, near) = if holds(test, fact) && holds(test.invert(), fact.invert()) {
                (yes, no)
            } else if holds(test, fact.invert()) && holds(test.invert(), fact) {
                (no, yes)
            } else {
                self.dispatch(k, &stop, test)?;
                return Err(Wrong::Not(format!(
                    "the branch at byte {} does not test what the source tests there",
                    4 * stop.at
                )));
            };
            segment.jumped = Some(far);
            self.forward_comparison(near, stop.at + 1, stop.flags);
            self.forward_comparison(far, to, stop.flags);
            let next = (near, stop.at + 1, stop.state.clone());
            Ok(vec![next, (far, to, stop.state)])
        }
    }

    fn offered(&mut self, step: Scalar, stop: &Stop) -> Result<[Term; 3], String> {
        let Scalar::Choice(wide, not, more, _, pair, _) = step else {
            return Err("a branch before a choice".into());
        };
        let zero = self.flow.constant(0);
        let mut both = [zero; 2];
        for (x, r) in both.iter_mut().zip(pair) {
            if r != 31 {
                *x = self.held(&stop.state, r, stop.at)?;
            }
            *x = self.low(wide, *x);
        }
        let [x, y] = both;
        let one = self.flow.constant(1);
        let other = match (not, more) {
            (false, false) => y,
            (false, true) => {
                let next = self.flow.term(Node::Add(y, one));
                match self.fits(y, u64::MAX - 1) {
                    true if wide => next,
                    _ => self.cut(wide, next),
                }
            }
            (true, false) => {
                let most = self.flow.constant(if wide { u64::MAX } else { HALF - 1 });
                self.flow.term(Node::Sub(most, y))
            }
            (true, true) if wide => self.flow.term(Node::Bits(Logic::Minus, zero, y)),
            (true, true) => {
                let limit = self.flow.constant(HALF);
                let value = self.flow.term(Node::Sub(limit, y));
                self.low(false, value)
            }
        };
        Ok([x, y, other])
    }

    fn elected(
        &mut self,
        step: Scalar,
        stop: &Stop,
        fact: Fact,
        values: [Term; 2],
    ) -> Result<(), Wrong> {
        let Scalar::Choice(.., cond) = step else {
            return Err(Wrong::Not("a branch before a choice".into()));
        };
        let test = self.test(Scalar::Test(cond, 4), stop)?;
        let known = self.known.clone();
        let with = |fact| known.iter().copied().chain([fact]).collect::<Vec<_>>();
        let holds = |a: Fact, b: Fact| self.flow.entails(&with(a), b);
        let mut turned = None;
        if holds(test, fact) && holds(test.invert(), fact.invert()) {
            turned = Some(false);
        } else if holds(test, fact.invert()) && holds(test.invert(), fact) {
            turned = Some(true);
        }
        let [x, y, other] = self.offered(step, stop)?;
        let fits = |turned: bool| {
            let [first, second] = values;
            let (yes, no) = if turned {
                (second, first)
            } else {
                (first, second)
            };
            let mut all = [(x, yes, test), (other, no, test.invert())].into_iter();
            all.all(|(have, want, fact)| {
                have == want || self.flow.entails(&with(fact), Fact(have, Cmp::Eq, want))
            })
        };
        let mut ways = turned.map_or(vec![false, true], |turned| vec![turned]);
        ways.retain(|&turned| fits(turned));
        let Some(&turned) = ways.first() else {
            return Err(Wrong::Not(format!(
                "the choice at byte {} takes other values than the source",
                4 * stop.at
            )));
        };
        let turned = self.flow.constant(turned.into());
        self.plan.insert(stop.at, vec![x, y, other, turned]);
        Ok(())
    }

    fn offers(&self, at: usize) -> bool {
        let mut all = self.steps[at..].iter().zip(at..);
        let first = all.find(|(step, i)| {
            matches!(step, Scalar::Choice(..) | Scalar::Ret) || lands(self.steps, *i).is_some()
        });
        matches!(first, Some((Scalar::Choice(..), _)))
    }

    fn test(&mut self, step: Scalar, stop: &Stop) -> Result<Fact, String> {
        let zero = self.flow.constant(0);
        let flags = || stop.flags.ok_or("a branch without a compare".to_string());
        Ok(match step {
            Scalar::Zero(wide, not, t, _) => {
                let x = self.held(&stop.state, t, stop.at)?;
                let x = self.low(wide, x);
                self.plan.insert(stop.at, vec![x]);
                Fact(x, if not { Cmp::Ne } else { Cmp::Eq }, zero)
            }
            Scalar::Bit(set, t, bit, _) => {
                let x = self.held(&stop.state, t, stop.at)?;
                let x = self.part(x, bit, 1);
                self.plan.insert(stop.at, vec![x]);
                Fact(x, if set { Cmp::Ne } else { Cmp::Eq }, zero)
            }
            Scalar::Test(cond, _) => {
                let (a, b, ordered, signed, wide) = match flags()? {
                    Flags::Carry(sum) => {
                        let most = self.flow.constant(u64::MAX);
                        return match cond {
                            2 => Ok(Fact(most, Cmp::Lt, sum)),
                            3 => Ok(Fact(sum, Cmp::Le, most)),
                            _ => Err(format!("a test of condition {cond} has no reading here")),
                        };
                    }
                    Flags::Compare {
                        a,
                        b,
                        ordered,
                        signed,
                        wide,
                    } => (a, b, ordered, signed, wide),
                };
                if aligned() && wide && cond < 2 {
                    if let (Some(x), Some(y)) = (self.negative(a), self.negative(b)) {
                        self.plan.insert(stop.at, vec![x, y]);
                        return Ok(Fact(x, if cond == 0 { Cmp::Eq } else { Cmp::Ne }, y));
                    }
                }
                let up = |flow: &mut Flow, x| {
                    if wide {
                        return flow.term(Node::Bits(Logic::Flip, x, zero));
                    }
                    let [half, all] = [HALF / 2, HALF].map(|n| flow.constant(n));
                    let sum = flow.term(Node::Add(x, half));
                    flow.term(Node::Mod(sum, all))
                };
                match cond {
                    0 => Fact(a, Cmp::Eq, b),
                    1 => Fact(a, Cmp::Ne, b),
                    2 if ordered => Fact(b, Cmp::Le, a),
                    3 if ordered => Fact(a, Cmp::Lt, b),
                    8 if ordered => Fact(b, Cmp::Lt, a),
                    9 if ordered => Fact(a, Cmp::Le, b),
                    10..14 if signed => {
                        let (a, b) = (up(self.flow, a), up(self.flow, b));
                        match cond {
                            10 => Fact(b, Cmp::Le, a),
                            11 => Fact(a, Cmp::Lt, b),
                            12 => Fact(b, Cmp::Lt, a),
                            _ => Fact(a, Cmp::Le, b),
                        }
                    }
                    _ => return Err(format!("a test of condition {cond} has no reading here")),
                }
            }
            _ => return Err("an unknown branch".into()),
        })
    }

    fn held(&self, state: &State, r: Reg, at: usize) -> Result<Term, String> {
        let x = state.get(&r).copied();
        let name = match r {
            32.. => format!("v{}", r - 32),
            31 => "sp".to_string(),
            _ => format!("x{r}"),
        };
        x.ok_or(format!(
            "byte {} reads register {name}, which holds no known value",
            4 * at
        ))
    }

    fn top(&self, x: Term) -> u64 {
        self.flow.ceiling(x)
    }

    fn fits(&mut self, x: Term, most: u64) -> bool {
        self.top(x) <= most || {
            let most = self.flow.constant(most);
            self.flow.entails(&self.known, Fact(x, Cmp::Le, most))
        }
    }

    fn quotient_bounds(&mut self, mut value: Term) {
        while let Node::Div(n, d) = self.flow.node(value) {
            if !self.flow.number(d).is_some_and(|k| k > 0) {
                break;
            }
            let product = self.flow.term(Node::Mul(value, d));
            let lower = Fact(product, Cmp::Le, n);
            if self.known.contains(&lower) {
                break;
            }
            let next = self.flow.term(Node::Add(product, d));
            self.known.extend([lower, Fact(n, Cmp::Lt, next)]);
            value = n;
        }
    }

    fn known_store(&mut self, node: Node) -> Term {
        let own = self.flow.term(node);
        let Node::Store(from, region, index, value, size) = node else {
            return own;
        };
        let limit = if batched() {
            own.0
        } else {
            self.flow.nodes.len()
        };
        let all = (0..limit).map(Term);
        let mut all = all.filter_map(|x| match self.flow.node(x) {
            Node::Store(a, b, i, v, s) if (a, b, s) == (from, region, size) => Some((x, i, v)),
            _ => None,
        });
        let twin = all.find(|&(x, i, v)| x != own && self.alike(i, index) && self.alike(v, value));
        twin.map_or(own, |twin| twin.0)
    }

    fn alike(&self, x: Term, y: Term) -> bool {
        x == y
            || self.flow.entails(&self.known, Fact(x, Cmp::Eq, y))
            || match (self.flow.node(x), self.flow.node(y)) {
                (Node::Div(a, m), Node::Div(b, n)) | (Node::Mod(a, m), Node::Mod(b, n)) => {
                    m == n && self.alike(a, b)
                }
                (Node::Wrap(a), Node::Wrap(b)) => self.alike(a, b),
                _ => false,
            }
    }

    fn low(&mut self, wide: bool, x: Term) -> Term {
        if wide || self.fits(x, HALF - 1) {
            return x;
        }
        self.rest(x, HALF)
    }

    fn rest(&mut self, x: Term, size: u64) -> Term {
        let x = match self.flow.node(x) {
            Node::Mod(a, m) if self.flow.number(m).is_some_and(|m| m % size == 0) => a,
            _ => x,
        };
        let x = match self.raws.get(&x) {
            Some(&(own, all)) if size == all => return own,
            Some(&(own, all)) if size < all => own,
            _ => x,
        };
        let x = match self.flow.node(x) {
            Node::Add(a, c) if self.flow.number(c).is_some_and(|c| c >= size) => {
                let c = self.flow.number(c).unwrap_or(0) % size;
                let c = self.flow.constant(c);
                self.flow.term(Node::Add(a, c))
            }
            _ => x,
        };
        if self.fits(x, size - 1) {
            return x;
        }
        let size = self.flow.constant(size);
        self.flow.term(Node::Mod(x, size))
    }

    fn pieces(&mut self, x: Term, count: u64) -> Vec<Term> {
        let zero = self.flow.constant(0);
        let ring = self.flow.constant(256);
        let mut out = Vec::new();
        for j in 0..count {
            let unit = 1u64 << (8 * j);
            out.push(match self.flow.node(x) {
                Node::Load(memory, region, index, size) if size.bytes() > 1 => {
                    if j < size.bytes() {
                        let j = self.flow.constant(j);
                        let at = self.flow.term(Node::Add(index, j));
                        let byte = Node::Load(memory, region, at, Size::Byte);
                        self.flow.term(byte)
                    } else {
                        zero
                    }
                }
                _ if self.flow.ceiling(x) < unit => zero,
                _ => {
                    let unit = self.flow.constant(unit);
                    let high = self.flow.term(Node::Div(x, unit));
                    self.flow.term(Node::Mod(high, ring))
                }
            });
        }
        out
    }

    fn paired(&mut self, node: fn(Term, Term) -> Node, x: Term, y: Term) -> Term {
        let turned = !self.flow.ids.contains_key(&node(x, y));
        match turned && self.flow.ids.contains_key(&node(y, x)) {
            true => self.flow.term(node(y, x)),
            false => self.flow.term(node(x, y)),
        }
    }

    fn cut(&mut self, wide: bool, x: Term) -> Term {
        match wide {
            true if self.fits(x, u64::MAX) && self.top(x) < u64::MAX => x,
            true if self.exact(x) => x,
            true => self.flow.term(Node::Wrap(x)),
            false => self.low(false, x),
        }
    }

    fn exact(&mut self, x: Term) -> bool {
        let max = self.flow.constant(u64::MAX);
        match self.flow.node(x) {
            Node::Add(a, b) => {
                let rest = self.flow.term(Node::Sub(max, b));
                self.flow.entails(&self.known, Fact(a, Cmp::Le, rest)) || self.inside(x)
            }
            Node::Mul(a, b) => {
                let Some(b) = self.flow.number(b).filter(|b| *b > 0) else {
                    return false;
                };
                let rest = self.flow.constant(u64::MAX / b);
                self.flow.entails(&self.known, Fact(a, Cmp::Le, rest))
            }
            _ => true,
        }
    }

    fn inside(&mut self, x: Term) -> bool {
        let Ok((region, index)) = self.spot(x) else {
            return false;
        };
        if !self.law.signature.placed().any(|b| b.region == region) {
            return false;
        }
        let room = self.flow.extent(region);
        self.flow.entails(&self.known, Fact(index, Cmp::Le, room))
    }

    fn bounded(&mut self, x: Term) -> Term {
        if let Node::Sub(a, k) = self.flow.node(x) {
            let far = self.flow.number(k).filter(|k| *k > 0 && self.flow.bare);
            if let Some(far) = far.filter(|_| !self.flow.entails(&self.known, Fact(k, Cmp::Le, a)))
            {
                let far = self.flow.constant(far.wrapping_neg());
                let sum = self.flow.term(Node::Add(a, far));
                return self.flow.term(Node::Wrap(sum));
            }
        }
        if self.spot(x).is_err() || self.inside(x) {
            return x;
        }
        self.flow.term(Node::Wrap(x))
    }

    fn stripped(&mut self, x: Term) -> Term {
        match self.flow.node(x) {
            Node::Wrap(y) if self.spot(y).is_ok() => y,
            _ => x,
        }
    }

    fn settled(&mut self, x: Term) -> Term {
        match self.flow.node(x) {
            Node::Mod(..) if self.holds_input(x) => x,
            Node::Wrap(y) if self.inside(y) => y,
            Node::Mod(y, m) => {
                let Some(m) = self.flow.number(m).filter(|m| *m > 0) else {
                    return x;
                };
                if self.fits(y, m - 1) {
                    return y;
                }
                let Node::Add(a, c) = self.flow.node(y) else {
                    return x;
                };
                let Some(c) = self.flow.number(c).filter(|c| *c < m) else {
                    return x;
                };
                let gap = self.flow.constant(m - c);
                let over = self.flow.entails(&self.known, Fact(gap, Cmp::Le, a));
                match over && self.fits(a, m - 1) {
                    true => self.flow.term(Node::Sub(a, gap)),
                    false => x,
                }
            }
            _ => x,
        }
    }

    fn bit(&mut self, x: Term, at: usize) -> Result<Term, String> {
        if !self.flow.bare || self.flow.number(x).is_some() || !self.fits(x, 1) {
            return Ok(x);
        }
        let (zero, one) = (self.flow.constant(0), self.flow.constant(1));
        let none = Fact(x, Cmp::Eq, zero);
        if self.flow.entails(&self.known, none) {
            Ok(zero)
        } else if self.flow.entails(&self.known, Fact(one, Cmp::Le, x)) {
            Ok(one)
        } else {
            self.split = Some(none);
            Err(format!(
                "the mask at byte {} depends on a test that is not in the source at this place",
                4 * at
            ))
        }
    }

    fn turned_back(&self, x: Term, y: Term) -> Option<Term> {
        let from = |a: Term, b: Term| match self.flow.node(a) {
            Node::Bits(Logic::Xor, p, q) if p == b => Some(q),
            Node::Bits(Logic::Xor, p, q) if q == b => Some(p),
            _ => None,
        };
        from(x, y).or_else(|| from(y, x))
    }

    fn same(&mut self, x: Term, y: Term) -> bool {
        let (x, y) = (self.settled(x), self.settled(y));
        self.alike(x, y)
    }

    fn part(&mut self, x: Term, from: u8, count: u8) -> Term {
        let down = self.flow.constant(1 << from);
        let x = self.flow.term(Node::Div(x, down));
        match count {
            64.. => x,
            _ if self.fits(x, (1 << count) - 1) => x,
            _ => self.rest(x, 1 << count),
        }
    }

    fn field(&mut self, x: Term, from: u8, to: u8) -> Term {
        let most = to.lt(&64).then(|| self.flow.constant(1 << to));
        let low = most.map(|most| Node::Mod(x, most));
        match low.filter(|low| from > 0 && self.flow.ids.contains_key(low)) {
            Some(low) => {
                let (low, down) = (self.flow.term(low), self.flow.constant(1 << from));
                self.flow.term(Node::Div(low, down))
            }
            None => self.part(x, from, to - from),
        }
    }

    fn times(&mut self, wide: bool, x: Term, by: u8) -> Term {
        let by = self.flow.constant(1 << by);
        let x = self.flow.term(Node::Mul(x, by));
        self.cut(wide, x)
    }

    fn signed(&mut self, x: Term, bits: u8) -> Term {
        if self.fits(x, (1 << (bits - 1)) - 1) {
            return x;
        }
        let bits = self.flow.constant(bits.into());
        self.flow.term(Node::Bits(Logic::Extend, x, bits))
    }

    fn slid(&mut self, wide: bool, x: Term, by: u8) -> Result<Term, String> {
        let half = if wide { 1 << 63 } else { HALF / 2 };
        if self.fits(x, half - 1) {
            return Ok(self.part(x, by, 64));
        }
        if !wide {
            return Err("a signed shift of a half word has no reading here".into());
        }
        let by = self.flow.constant(by.into());
        Ok(self.flow.term(Node::Bits(Logic::Slide, x, by)))
    }

    fn second(
        &mut self,
        wide: bool,
        second: Second,
        place: bool,
        get: &dyn Fn(&Self, Reg) -> Result<Term, String>,
    ) -> Result<Vec<Term>, String> {
        let zero = self.flow.constant(0);
        let own = |walk: &Self, m| if m == 31 { Ok(zero) } else { get(walk, m) };
        Ok(match second {
            Second::Const(k) => {
                let cut = if wide { u64::MAX } else { HALF - 1 };
                vec![self.flow.constant(k & cut)]
            }
            Second::Reg(m, kind, by) => {
                let x = own(self, m)?;
                let x = self.low(wide, x);
                let y = match kind {
                    _ if by == 0 => x,
                    0 => self.times(wide, x, by),
                    1 => self.part(x, by, 64),
                    2 => self.slid(wide, x, by)?,
                    _ => return Err("a turned operand has no reading here".into()),
                };
                vec![y, x]
            }
            Second::Wide(_, _, 1..) if !place => {
                return Err("a shifted wide operand has no reading here".into())
            }
            Second::Wide(m, kind, by) => {
                let x = own(self, m)?;
                let y = match kind {
                    0..=2 => self.part(x, 0, 8 << kind),
                    4..=6 => self.signed(x, 8 << (kind - 4)),
                    _ => x,
                };
                let size = self.flow.constant(1 << by);
                vec![self.flow.term(Node::Mul(y, size)), y, x]
            }
        })
    }

    fn cross(
        &mut self,
        from: usize,
        to: usize,
        stop: Stop,
        guess: &mut impl Iterator<Item = usize>,
    ) -> Result<(), Wrong> {
        let edges = self.flow.edges(to).into_iter();
        let map = edges.filter(|e| e.0 == from).map(|e| e.1).next();
        let map = map.unwrap_or_default();
        if self.at.get(&to).is_some_and(|&at| at != stop.at) {
            return Err(Wrong::Not(
                "the source and the code jump back at different places".into(),
            ));
        }
        if let Some(link) = self.links.get(&to).cloned() {
            for (r, x) in link {
                let want = self.flow.replace(x, &map);
                let have = stop.state.get(&r).copied();
                let same = have.is_some_and(|y| self.same(y, want));
                if !same {
                    return Err(Wrong::Not(format!(
                        "no link of register {r} fits at the head of the loop"
                    )));
                }
            }
            return Ok(());
        }
        let mut state = State::new();
        let known = self.known.clone();
        let cycle = self.cycle(stop.at);
        let changed = cycle
            .iter()
            .flat_map(|&i| self.steps[i].written())
            .collect::<BTreeSet<_>>();
        let steps = cycle.iter().map(|&i| self.steps[i]);
        let local = versioned().then(|| batches::rates(&self.law.signature, steps));
        let speeds = local.as_ref().unwrap_or(self.paces);
        for (r, x) in stop.state {
            if !self.live.get(stop.at).is_some_and(|l| l.contains(&r)) {
                continue;
            }
            let pace = speeds.get(&r).copied();
            let all = self.readings(stop.at, x, changed.contains(&r), pace, &map, &known);
            let i = guess.next().ok_or(Wrong::More(all.len()))?;
            state.insert(r, all[i]);
        }
        self.links.insert(to, state.clone());
        self.open.push((to, stop.at, state));
        Ok(())
    }

    fn cycle(&self, head: usize) -> BTreeSet<usize> {
        let seen = behind(self.steps, head);
        let mut inside = BTreeSet::new();
        loop {
            let more = seen.iter().filter(|i| !inside.contains(*i));
            let more = more
                .filter(|i| nexts(self.steps, **i).any(|to| to == head || inside.contains(&to)));
            let more = more.copied().collect::<Vec<_>>();
            if more.is_empty() {
                return inside;
            }
            inside.extend(more);
        }
    }

    fn readings(
        &mut self,
        at: usize,
        x: Term,
        turns: bool,
        pace: Option<i64>,
        map: &BTreeMap<usize, Term>,
        known: &[Fact],
    ) -> Vec<Term> {
        let mut out = Vec::new();
        let head = self.heads.contains(&at);
        if !turns && head {
            return vec![x];
        }
        for (&p, &start) in map {
            let own = self.flow.term(Node::Param(p));
            if start == x || self.flow.entails(known, Fact(start, Cmp::Eq, x)) {
                out.push(own);
            }
        }
        if !turns || !head {
            out.push(x);
            return out;
        }
        for (&p, &start) in map {
            if matches!(self.flow.node(start), Node::Memory | Node::Store(..)) {
                continue;
            }
            let own = self.flow.term(Node::Param(p));
            if batched() && self.flow.number(start) != Some(0) {
                if let Some(next) = pace.and_then(|k| self.cursor(x, start, own, k)) {
                    out.push(next);
                }
            }
            let ways = match (self.flow.number(start), pace) {
                (Some(0), _) => vec![own],
                (_, Some(_)) => vec![self.flow.term(Node::Sub(own, start))],
                _ => vec![
                    self.flow.term(Node::Sub(start, own)),
                    self.flow.term(Node::Sub(own, start)),
                ],
            };
            for way in ways {
                let size = self.flow.constant(pace.map_or(1, i64::unsigned_abs));
                let way = self.flow.term(Node::Mul(way, size));
                if pace.is_none_or(|k| k > 0) {
                    out.push(self.flow.term(Node::Add(x, way)));
                }
                if pace.is_none_or(|k| k < 0) {
                    if aligned() && self.flow.number(x) == Some(0) {
                        out.push(self.flow.term(Node::Bits(Logic::Minus, x, way)));
                    }
                    out.push(self.flow.term(Node::Sub(x, way)));
                }
            }
        }
        out.push(x);
        for y in out.clone() {
            if y != x && self.spot(y).is_ok() {
                out.push(self.flow.term(Node::Wrap(y)));
            }
        }
        out
    }

    fn run(
        &mut self,
        comparison: Option<Comparison>,
        mut at: usize,
        mut state: State,
        mut memory: Option<Term>,
        done: impl Fn(usize, Scalar) -> bool,
    ) -> Result<Stop, Wrong> {
        let mut flags = comparison.map(|Comparison { a, b, wide }| Flags::Compare {
            a,
            b,
            ordered: true,
            signed: true,
            wide,
        });
        loop {
            let Some(&step) = self.steps.get(at) else {
                return Err(Wrong::Not("the code runs over its end".into()));
            };
            if step == Scalar::Break {
                return Err(Wrong::Not(format!(
                    "cannot exclude a trap at byte {}",
                    4 * at
                )));
            }
            if done(at, step) || step == Scalar::Ret {
                return Ok(Stop {
                    at,
                    state,
                    memory,
                    flags,
                });
            }
            if let Some((_, always)) = lands(self.steps, at) {
                let stop = Stop {
                    at,
                    state,
                    memory,
                    flags,
                };
                if !always && self.always(step, &stop) {
                    return Err(Wrong::Sure(at));
                }
                if always || !self.excluded(step, &stop) {
                    return Ok(stop);
                }
                self.passed.insert(at);
                state = stop.state;
                at += 1;
                continue;
            }
            if let Scalar::Sure(far) = step {
                let step = Scalar::Test(0, far);
                let real = self.code[at].scalar().unwrap_or(step);
                let stop = Stop {
                    at,
                    state,
                    memory,
                    flags,
                };
                if !self.always(real, &stop) {
                    return Err(Wrong::Not(format!(
                        "the branch at byte {} is not taken on every way",
                        4 * at
                    )));
                }
                if target(at, far) <= at {
                    return Err(Wrong::Not(format!(
                        "the branch at byte {} always goes back",
                        4 * at
                    )));
                }
                state = stop.state;
                self.passed.insert(at);
                at = target(at, far);
                continue;
            }
            if let Some(consumed) = self.packed(at, step, &mut state)? {
                at += consumed;
                continue;
            }
            self.act(at, step, &mut state, &mut memory, &mut flags)?;
            at += 1;
        }
    }

    fn excluded(&mut self, step: Scalar, stop: &Stop) -> bool {
        let Ok(test) = self.test(step, stop) else {
            return false;
        };
        let guard = test.invert();
        if self.flow.entails(&self.known, guard) {
            return true;
        }
        let mut terms = Vec::new();
        self.flow.subterms(guard.0, &mut terms);
        self.flow.subterms(guard.2, &mut terms);
        let mut pairs = Vec::new();
        let mark = self.known.len();
        for word in terms {
            let Node::Wrap(a) = self.flow.node(word) else {
                continue;
            };
            if let Some(rest) = self.flow.word_residue(a, &self.known) {
                let fact = Fact(word, Cmp::Eq, rest);
                pairs.push((fact, self.flow.word_proof(word, rest)));
                self.known.push(fact);
            }
        }
        let mut holds = !pairs.is_empty() && self.flow.entails(&self.known, guard);
        if !holds {
            if let Some((fact, proof)) = self.flow.quotient_guard(guard, &self.known) {
                pairs.push((fact, proof));
                self.known.push(fact);
                self.quotient_bounds(fact.2);
                holds = self.flow.entails(&self.known, guard);
            }
        }
        self.known.truncate(mark);
        if holds {
            self.step_proofs.insert(stop.at, pairs);
        }
        holds || self.proves_guard(stop.at, guard)
    }

    fn act(
        &mut self,
        at: usize,
        step: Scalar,
        state: &mut State,
        memory: &mut Option<Term>,
        flags: &mut Option<Flags>,
    ) -> Result<(), String> {
        let zero = self.flow.constant(0);
        for x in state.values_mut() {
            *x = self.settled(*x);
        }
        let own = state.clone();
        let get = move |walk: &Self, r: Reg| match r {
            31 => Ok(zero),
            _ => walk.held(&own, r, at),
        };
        let max = self.flow.constant(u64::MAX);
        let mut plan = Vec::new();
        let (d, value) = match step {
            Scalar::Jump(4) => return Ok(()),
            Scalar::Zero(..) | Scalar::Bit(..) | Scalar::Test(..) => {
                let (state, flags) = (state.clone(), *flags);
                let stop = Stop {
                    at,
                    state,
                    memory: *memory,
                    flags,
                };
                self.test(step, &stop)?;
                return match self.excluded(step, &stop) {
                    true => {
                        self.passed.insert(at);
                        Ok(())
                    }
                    false => Err(format!(
                        "the branch at byte {} leaves the code, and the source does not exclude it",
                        4 * at
                    )),
                };
            }
            Scalar::Jump(_) => {
                return Err(format!("the jump at byte {} leaves the code", 4 * at));
            }
            Scalar::Const(d, k) => (d, self.flow.constant(k)),
            Scalar::Place(page, d, off) => (d, self.beside(at, page, off)?),
            Scalar::Insert(_, d, lane, k) => {
                let old = get(self, d)?;
                let Some(old) = self.flow.number(old) else {
                    return Err("a constant put into an unknown value has no reading here".into());
                };
                let by = 16 * u32::from(lane);
                (d, self.flow.constant(old & !(0xffff << by) | k << by))
            }
            Scalar::Sum(wide, minus, set, d, n, second) => {
                let x = get(self, n)?;
                let x = self.low(wide, x);
                let mut all = self.second(wide, second, false, &get)?;
                let one = self.flow.constant(1);
                let x = match minus && !set && all[0] == one {
                    true => self.bit(x, at)?,
                    false => x,
                };
                if minus && !set && x == zero {
                    let y = self.bit(all[0], at)?;
                    let plain = matches!(second, Second::Reg(_, _, 0));
                    if plain {
                        all = vec![y, y];
                    }
                }
                let y = all[0];
                plan.push(x);
                plan.extend(&all);
                if set {
                    *flags = minus.then_some(Flags::Compare {
                        a: x,
                        b: y,
                        ordered: true,
                        signed: true,
                        wide,
                    });
                }
                let neg = if aligned() && wide && minus && !set {
                    self.decrease(x, y)
                } else {
                    None
                };
                let value = if let Some(sum) = neg {
                    sum
                } else if let Some(by) = self.landed(x, y).filter(|_| wide && !minus) {
                    self.shifted(x, by)
                } else if let (false, true, Some(a), Some(b)) =
                    (minus, set, self.flow.number(x), self.flow.number(y))
                {
                    let most = if wide { u64::MAX } else { HALF - 1 };
                    self.flow.constant(a.wrapping_add(b) & most)
                } else if !minus {
                    let sum = self.paired(Node::Add, x, y);
                    self.cut(wide, sum)
                } else if let (Some(0), Some(n)) = (self.flow.number(x), self.flow.number(y)) {
                    let most = if wide { u64::MAX } else { HALF - 1 };
                    self.flow.constant(n.wrapping_neg() & most)
                } else if y == zero || self.flow.entails(&self.known, Fact(y, Cmp::Le, x)) {
                    self.flow.term(Node::Sub(x, y))
                } else if d == 31 {
                    zero
                } else if wide {
                    self.flow.term(Node::Bits(Logic::Minus, x, y))
                } else {
                    let half = self.flow.constant(HALF);
                    let sum = self.flow.term(Node::Add(x, half));
                    let rest = self.flow.term(Node::Sub(sum, y));
                    self.low(false, rest)
                };
                self.distant(value);
                if branches_on_carry(step, self.steps.get(at + 1).copied()) {
                    *flags = Some(Flags::Carry(self.flow.term(Node::Add(x, y))));
                } else if set && !minus && matches!(second, Second::Const(_)) {
                    *flags = Some(Flags::Compare {
                        a: value,
                        b: zero,
                        ordered: false,
                        signed: false,
                        wide,
                    });
                }
                (d, value)
            }
            Scalar::Also(wide, n, second, cond, rest) => {
                let stop = Stop {
                    at,
                    state: state.clone(),
                    memory: *memory,
                    flags: *flags,
                };
                let test = self.test(Scalar::Test(cond, 4), &stop)?;
                let way = if self.flow.entails(&self.known, test) {
                    1
                } else if self.flow.entails(&self.known, test.invert()) {
                    0
                } else {
                    self.split = Some(test);
                    return Err(format!(
                        "the compare at byte {} depends on a test that is not in the source at this place",
                        4 * at
                    ));
                };
                let x = get(self, n)?;
                let x = self.low(wide, x);
                let y = self.second(wide, second, false, &get)?[0];
                let one = self.flow.constant(1);
                let (same, more) = (rest >> 2 & 1 == 1, rest >> 1 & 1 == 1);
                let (a, b) = match (way, same, more) {
                    (1, ..) => (x, y),
                    (_, true, _) => (zero, zero),
                    (_, _, true) => (one, zero),
                    _ => (zero, one),
                };
                *flags = Some(Flags::Compare {
                    a,
                    b,
                    ordered: way == 1 || !same || more,
                    signed: way == 1,
                    wide,
                });
                let mark = self.flow.constant(way);
                self.plan.insert(at, vec![x, y, a, b, mark]);
                return Ok(());
            }
            Scalar::Logic(wide, kind, not, d, n, second) => {
                let x = get(self, n)?;
                let x = self.low(wide, x);
                let all = self.second(wide, second, false, &get)?;
                plan.push(x);
                plan.extend(&all);
                let mut y = all[0];
                if not {
                    let most = if wide {
                        max
                    } else {
                        self.flow.constant(HALF - 1)
                    };
                    y = match (self.flow.number(most), self.flow.number(y)) {
                        (Some(a), Some(b)) if b <= a => self.flow.constant(a - b),
                        _ => self.flow.term(Node::Sub(most, y)),
                    };
                }
                let op = match kind {
                    1 => Logic::Or,
                    2 => Logic::Xor,
                    _ => Logic::And,
                };
                let low = match op {
                    Logic::And => self.flow.number(y).and_then(|m| m.checked_add(1)),
                    _ => None,
                };
                let low = low.filter(|size| size.is_power_of_two());
                let round = if aligned() && op == Logic::And && wide {
                    self.round(x, y)
                } else {
                    None
                };
                let value = match (x == zero, op) {
                    (true, Logic::And) => zero,
                    _ if y == zero && op == Logic::And => zero,
                    _ if y == zero => x,
                    _ if low.is_some_and(|size| self.fits(x, size - 1)) => x,
                    _ if low.is_some() => self.rest(x, low.expect("a size")),
                    _ if round.is_some() => round.unwrap(),
                    (true, _) => y,
                    _ if op == Logic::Xor && self.turned_back(x, y).is_some() => {
                        self.turned_back(x, y).expect("a value")
                    }
                    _ => {
                        let node = match op {
                            Logic::Or => |x, y| Node::Bits(Logic::Or, x, y),
                            Logic::Xor => |x, y| Node::Bits(Logic::Xor, x, y),
                            _ => |x, y| Node::Bits(Logic::And, x, y),
                        };
                        self.paired(node, x, y)
                    }
                };
                let value = if wide && kind == 1 && not && x == zero {
                    self.inverted_bits(at, value)
                } else {
                    value
                };
                if kind == 3 {
                    *flags = Some(Flags::Compare {
                        a: value,
                        b: zero,
                        ordered: false,
                        signed: false,
                        wide,
                    });
                }
                (d, value)
            }
            Scalar::Field(wide, kind, d, n, r, s) => {
                let x = get(self, n)?;
                let x = self.low(wide, x);
                plan.push(x);
                let bits = if wide { 64 } else { 32 };
                let value = match (kind, r <= s) {
                    (2, true) => self.field(x, r, s + 1),
                    (2, false) if s + 1 == r => self.times(wide, x, bits - r),
                    (2, false) => {
                        let part = self.part(x, 0, s + 1);
                        self.times(wide, part, bits - r)
                    }
                    (0, true) if s + 1 == bits => self.slid(wide, x, r)?,
                    (0, true) => {
                        let part = self.part(x, r, s - r + 1);
                        if !wide && !self.fits(part, (1 << (s - r)) - 1) {
                            return Err("a signed part of a half word has no reading here".into());
                        }
                        self.signed(part, s - r + 1)
                    }
                    (1, _) => {
                        let old = get(self, d)?;
                        let old = self.low(wide, old);
                        plan.push(old);
                        let (from, to, size) = match r <= s {
                            true => (r, 0, s - r + 1),
                            false => (0, bits - r, s + 1),
                        };
                        let part = self.part(x, from, size);
                        let gone = self.part(old, to, size);
                        let gone = self.times(wide, gone, to);
                        let part = self.times(wide, part, to);
                        let kept = self.flow.term(Node::Sub(old, gone));
                        self.flow.term(Node::Add(kept, part))
                    }
                    _ => return Err("a signed field has no reading here".into()),
                };
                (d, value)
            }
            Scalar::One(true, kind @ (0 | 4), d, n) => {
                let x = get(self, n)?;
                plan.push(x);
                let node = match (kind, self.flow.node(x)) {
                    (0, _) => Node::Bits(Logic::Mirror, x, zero),
                    (_, Node::Bits(Logic::Mirror, arg, _)) => {
                        Node::Bits(Logic::Trailing, arg, zero)
                    }
                    _ => Node::Bits(Logic::Leading, x, zero),
                };
                (d, self.flow.term(node))
            }
            Scalar::One(wide, kind, d, n) => {
                let order: &[usize] = match (wide, kind) {
                    (false, 2) => &[3, 2, 1, 0],
                    (true, 3) => &[7, 6, 5, 4, 3, 2, 1, 0],
                    (false, 1) => &[1, 0, 3, 2],
                    _ => return Err("a count of bits has no reading here".into()),
                };
                let x = get(self, n)?;
                let x = self.low(wide, x);
                let bytes = self.pieces(x, order.len() as u64);
                let mut value = zero;
                for (j, &from) in order.iter().enumerate() {
                    let unit = self.flow.constant(1 << (8 * j));
                    let part = self.flow.term(Node::Mul(bytes[from], unit));
                    value = match self.flow.number(part) {
                        Some(0) => value,
                        _ => self.flow.term(Node::Add(value, part)),
                    };
                }
                plan.push(x);
                plan.extend(bytes);
                (d, value)
            }
            Scalar::Two(wide, kind, d, n, m) => {
                let (x, y) = (get(self, n)?, get(self, m)?);
                let (x, y) = (self.low(wide, x), self.low(wide, y));
                plan.extend([x, y]);
                let bits = if wide { 64 } else { 32 };
                let power = |walk: &mut Self| {
                    if let Some(by) = walk.flow.number(y).filter(|by| *by < bits) {
                        return walk.flow.constant(1 << by);
                    }
                    let by = walk.part(y, 0, if wide { 6 } else { 5 });
                    let by = if walk.fits(y, bits - 1) { y } else { by };
                    walk.flow.term(Node::Pow2(by))
                };
                let value = match kind {
                    2 => {
                        if !self.flow.entails(&self.known, Fact(y, Cmp::Ne, zero)) {
                            return Err("a quotient whose divisor may be 0".into());
                        }
                        let quotient = self.flow.term(Node::Div(x, y));
                        if !wide {
                            self.known.push(Fact(quotient, Cmp::Le, x));
                        }
                        quotient
                    }
                    8 => {
                        let by = power(self);
                        let product = self.flow.term(Node::Mul(x, by));
                        self.cut(wide, product)
                    }
                    9 => {
                        let by = power(self);
                        self.flow.term(Node::Div(x, by))
                    }
                    10 if self.fits(x, (1 << (bits - 1)) - 1) => {
                        let by = power(self);
                        self.flow.term(Node::Div(x, by))
                    }
                    _ => return Err("a shift or a quotient without a reading here".into()),
                };
                (d, value)
            }
            Scalar::Product(wide, kind, minus, d, n, m, a) => {
                let (x, y, z) = (get(self, n)?, get(self, m)?, get(self, a)?);
                let half = wide && kind == 0 || kind == 6;
                let (x, y, z) = (self.low(half, x), self.low(half, y), self.low(wide, z));
                plan.extend([x, y, z]);
                let product = self.paired(Node::Mul, x, y);
                let value = match (kind, minus) {
                    (6, _) => {
                        let half = self.flow.constant(HALF);
                        let high = self.flow.term(Node::Div(product, half));
                        self.flow.term(Node::Div(high, half))
                    }
                    (0 | 5, false) => {
                        let sum = self.paired(Node::Add, z, product);
                        self.cut(wide, sum)
                    }
                    (0 | 5, true) => {
                        let divisor = [(x, y), (y, x)]
                            .into_iter()
                            .find_map(|(q, d)| (self.flow.node(q) == Node::Div(z, d)).then_some(d));
                        if let Some(d) = divisor
                            .filter(|&d| self.flow.entails(&self.known, Fact(d, Cmp::Ne, zero)))
                        {
                            plan.push(d);
                            self.flow.term(Node::Mod(z, d))
                        } else if self.flow.entails(&self.known, Fact(product, Cmp::Le, z)) {
                            self.flow.term(Node::Sub(z, product))
                        } else {
                            return Err(
                                "a product may exceed the value it is subtracted from".into()
                            );
                        }
                    }
                    _ => return Err("a signed product has no reading here".into()),
                };
                (d, value)
            }
            Scalar::Pair(kind, load, pair, n, At::Near(way, by)) => {
                let size = if kind == 2 { Size::Double } else { Size::Word };
                let from = self.stripped(get(self, n)?);
                let moved = self.shifted(from, by.cast_signed());
                let (spot, next) = match way {
                    0 => (moved, None),
                    1 => (moved, Some(moved)),
                    _ => (from, Some(self.bounded(moved))),
                };
                let access = Access {
                    spot,
                    size,
                    signed: kind == 1,
                    next: next.map(|x| (n, x)),
                    given: match load {
                        true => None,
                        false => Some(vec![get(self, pair[0])?, get(self, pair[1])?]),
                    },
                };
                return self.several(at, &pair, access, plan, (state, memory));
            }
            Scalar::Frame(..) => return Ok(()),
            Scalar::Memory(size, kind, t, 31, At::Near(0, by)) => {
                let seat = match size {
                    3 if by % 8 == 0 => FRAME + (by / 8) as Reg,
                    2 if by % 4 == 0 => HALVES + (by / 4) as Reg,
                    _ => return Err("such a place on the stack has no reading here".into()),
                };
                let (from, width) = crate::arm::seat(seat).unwrap_or_default();
                if kind == 0 {
                    let value = get(self, t)?;
                    let value = match width {
                        8 => value,
                        _ => self.part(value, 0, 32),
                    };
                    state.retain(|&r, _| {
                        crate::arm::seat(r).is_none_or(|(a, w)| a + w <= from || from + width <= a)
                    });
                    state.insert(seat, value);
                    self.plan.insert(at, vec![value]);
                    return Ok(());
                }
                let own = state.get(&seat).copied();
                let own = own.ok_or(format!(
                    "byte {} reads a place on the stack that the code did not write in this way",
                    4 * at
                ))?;
                plan.push(own);
                let value = if kind == 1 { own } else { self.signed(own, 32) };
                (t, value)
            }
            Scalar::Memory(size, kind, t, n, place) => {
                let size = [Size::Byte, Size::Half, Size::Word, Size::Double][usize::from(size)];
                let from = self.stripped(get(self, n)?);
                let (spot, next) = match place {
                    At::Near(way, by) => {
                        let moved = self.shifted(from, by.cast_signed());
                        match way {
                            0 => (moved, None),
                            1 => (moved, Some(moved)),
                            _ => (from, Some(self.bounded(moved))),
                        }
                    }
                    At::Far(m, wide, up) => {
                        let up = up * size as u8;
                        let all = self.second(true, Second::Wide(m, wide, up), true, &get)?;
                        plan.extend(&all);
                        (self.flow.term(Node::Add(from, all[0])), None)
                    }
                };
                let store = (kind == 0).then(|| get(self, t)).transpose()?;
                if size == Size::Double && self.word_part(spot, store.as_slice()).is_some() {
                    let access = Access {
                        spot,
                        size,
                        signed: kind == 2,
                        next: next.map(|x| (n, x)),
                        given: store.map(|x| vec![x]),
                    };
                    return self.several(at, &[t], access, plan, (state, memory));
                }
                let (region, index) = self.spot(spot)?;
                if let Some(value) = store {
                    let old = memory.ok_or("a store without a memory".to_string())?;
                    let value = match size {
                        Size::Double => value,
                        _ => self.part(value, 0, 8 * size.bytes() as u8),
                    };
                    let node = Node::Store(old, region, index, value, size);
                    let node = self.known_store(node);
                    *memory = Some(node);
                    plan.insert(0, node);
                    if let Some(next) = next {
                        plan.push(next);
                        state.insert(n, next);
                    }
                    self.plan.insert(at, plan);
                    return Ok(());
                }
                let from = memory.filter(|_| self.law.signature.writes(region));
                let from = from.unwrap_or_else(|| self.flow.term(Node::Memory));
                let made = self.known_load(Node::Load(from, region, index, size));
                plan.insert(0, made);
                let made = self.flow.older(made).pop().unwrap_or(made);
                let bits = 8 * size.bytes() as u8;
                let value = match kind {
                    1 => made,
                    2 => self.signed(made, bits),
                    _ if self.fits(made, (1 << (bits - 1)) - 1) => made,
                    _ => return Err("a signed load of a half word has no reading here".into()),
                };
                if let Some(next) = next {
                    plan.push(next);
                    state.insert(n, next);
                }
                (t, value)
            }
            Scalar::Carry(d, n, r) => {
                let (x, y) = (get(self, n)?, get(self, r)?);
                (d, self.flow.term(Node::Bits(Logic::Carry, x, y)))
            }
            Scalar::Choice(.., d, _, cond) => {
                let stop = Stop {
                    at,
                    state: state.clone(),
                    memory: *memory,
                    flags: *flags,
                };
                let test = self.test(Scalar::Test(cond, 4), &stop)?;
                let [x, y, other] = self.offered(step, &stop)?;
                let same = Fact(other, Cmp::Eq, x);
                let with = |fact| {
                    let all = self.known.iter().copied().chain([fact]);
                    self.flow.entails(&all.collect::<Vec<_>>(), same)
                };
                let way = if self.flow.entails(&self.known, test) {
                    1
                } else if self.flow.entails(&self.known, test.invert()) {
                    0
                } else if with(test.invert()) {
                    3
                } else if with(test) {
                    2
                } else {
                    self.split = Some(test);
                    return Err(format!(
                        "the choice at byte {} is not in the source at this place",
                        4 * at
                    ));
                };
                let mark = self.flow.constant(way);
                plan.extend([x, y, other, mark]);
                (d, if way % 2 == 1 { x } else { other })
            }
            Scalar::Quads(size, load, regs, n, place) => {
                return self.quads(at, (size, load, regs), (n, place), state, memory);
            }
            Scalar::StoreLane(lane, t, n, by) => {
                return self.store_lane(at, lane, [t, n, by], state, memory);
            }
            Scalar::Group(group, n, place) => {
                return self.group(at, group, (n, place), state, *memory);
            }
            Scalar::Lanes(op) => {
                let d = op.written().ok_or("a word without a result".to_string())?;
                (d, self.lanes(at, op, state)?)
            }
            Scalar::Low(op) => {
                let d = op.written().ok_or("a word without a result".to_string())?;
                let whole = self.lanes(at, op, state)?;
                plan.push(whole);
                (d, self.below(whole))
            }
            Scalar::Single(op) => (op.written(), self.single(at, op, state)?),
            _ => return Err(format!("the word at byte {} has no reading here", 4 * at)),
        };
        let value = if let Some((q, proof)) = self.flow.wide_quotient(value, &self.known) {
            let mut pairs = Vec::new();
            if let Node::Div(a, _) = self.flow.node(value) {
                if self.flow.upper(a).is_some() {
                    let cap = self.flow.constant(u64::MAX - 1);
                    pairs.push((Fact(a, Cmp::Le, cap), format!("apply high_most >> {SMALL}")));
                }
            }
            pairs.push((Fact(value, Cmp::Eq, q), proof));
            self.step_proofs.insert(at, pairs);
            q
        } else {
            value
        };
        plan.push(value);
        self.made.insert(at, value);
        self.plan.insert(at, plan);
        if d != 31 {
            self.quotient_bounds(value);
            if matches!(
                self.flow.node(value),
                Node::Bits(Logic::Leading | Logic::Trailing, ..)
            ) {
                for axiom in self.flow.axioms(value, false) {
                    if axiom.fact.0 == value
                        && axiom
                            .guards
                            .iter()
                            .all(|g| self.flow.entails(&self.known, *g))
                    {
                        self.known.push(axiom.fact);
                    }
                }
            }
            state.insert(d, value);
        }
        Ok(())
    }

    fn word_part(&mut self, spot: Term, stores: &[Term]) -> Option<Size> {
        let (region, _) = self.spot(spot).ok()?;
        let output = self
            .law
            .signature
            .placed()
            .find(|b| b.region == region && b.unit.record.is_none())?;
        let part = match output.unit.stride {
            4 => return Some(Size::Word),
            2 => Size::Half,
            1 => Size::Byte,
            _ => return None,
        };
        let split = |&v| {
            self.flow.number(v).is_some()
                || self.flow.repeated_lane(v, part).is_some()
                || part == Size::Byte && self.flow.word_bytes(v).is_some()
        };
        (batched() && !stores.is_empty() && stores.iter().all(split)).then_some(part)
    }

    fn several(
        &mut self,
        at: usize,
        regs: &[Reg],
        access: Access,
        rest: Vec<Term>,
        (state, memory): (&mut State, &mut Option<Term>),
    ) -> Result<(), String> {
        let Access {
            spot,
            size,
            signed,
            next,
            given,
        } = access;
        let part = match size {
            Size::Double => self
                .word_part(spot, given.as_deref().unwrap_or_default())
                .unwrap_or(size),
            _ => size,
        };
        let count = size.bytes() / part.bytes();
        let (width, bits) = (part.bytes(), 8 * part.bytes() as u8);
        if given.is_none() && regs.contains(&31) {
            return Err("a load into no register has no reading here".into());
        }
        let (mut nodes, mut values) = (Vec::new(), Vec::new());
        for j in 0..regs.len() {
            let mut whole = Vec::new();
            let repeated = given
                .as_ref()
                .filter(|_| count > 1 && batched())
                .and_then(|values| self.flow.repeated_lane(values[j], part));
            for k in 0..count {
                let far = (j as u64 * count + k) * width;
                let place = self.shifted(spot, far.cast_signed());
                let (region, index) = self.spot(place)?;
                if let Some(given) = &given {
                    let own = given[j];
                    let old = memory.ok_or("a store without a memory")?;
                    let value = match (size, repeated) {
                        (_, Some(lane)) => lane,
                        (Size::Double, _) if count == 1 => own,
                        (Size::Double, _)
                            if part == Size::Byte && self.flow.number(own).is_none() =>
                        {
                            self.mapped_byte(own, k)?
                        }
                        _ => self.part(own, bits * k as u8, bits),
                    };
                    let node = self.known_store(Node::Store(old, region, index, value, part));
                    *memory = Some(node);
                    nodes.push(node);
                    continue;
                }
                let from = memory.filter(|_| self.law.signature.writes(region));
                let from = from.unwrap_or_else(|| self.flow.term(Node::Memory));
                let made = self.known_load(Node::Load(from, region, index, part));
                nodes.push(made);
                whole.push(self.flow.older(made).pop().unwrap_or(made));
            }
            match whole[..] {
                [one] if signed => values.push(self.signed(one, bits)),
                [one] => values.push(one),
                [low, high] => {
                    let step = self.flow.constant(HALF);
                    let high = self.flow.term(Node::Mul(high, step));
                    values.push(self.flow.term(Node::Add(low, high)));
                }
                _ => {}
            }
        }
        if let Some((n, next)) = next {
            state.insert(n, next);
        }
        for (&t, &value) in regs.iter().zip(&values) {
            state.insert(t, value);
        }
        let plan = nodes.into_iter().chain(next.map(|x| x.1));
        self.plan
            .insert(at, plan.chain(rest).chain(values).collect());
        Ok(())
    }

    fn beside(&mut self, at: usize, page: bool, off: i64) -> Result<Term, String> {
        let signature = &self.law.signature;
        let here = 4 * at as i64;
        let far = match (page, signature.beside.page) {
            (true, Some(k)) => here + off - (k as i64 + here) % 4096,
            _ => here + off,
        };
        let known = signature.beside.all.iter().filter_map(|(to, name, _)| {
            let own = signature.buffer(name)?;
            let size = own.fixed? * own.unit.stride;
            Some((own.region.0, to.cast_signed(), size.cast_signed()))
        });
        let known = known.collect::<Vec<_>>();
        let own = self.steps[at].written().first().copied();
        let more = self.steps[at + 1..].iter().find_map(|s| match *s {
            Scalar::Sum(_, false, _, _, n, Second::Const(k)) if Some(n) == own => Some(k as i64),
            Scalar::Memory(_, _, _, n, At::Near(0, k)) if Some(n) == own => Some(k as i64),
            Scalar::Pair(_, _, _, n, At::Near(0, k)) if Some(n) == own => Some(k as i64),
            _ => None,
        });
        let whole = far + more.filter(|_| page).unwrap_or(0);
        let inside = |x: &&(usize, i64, i64)| (0..x.2).contains(&(whole - x.1));
        let near = |x: &&(usize, i64, i64)| page && (0..4096).contains(&(x.1 - far));
        let found = known
            .iter()
            .find(inside)
            .or_else(|| known.iter().find(near));
        let &(slot, to, _) = found.ok_or_else(|| {
            format!(
                "the word at byte {} takes an address outside of the code",
                4 * at
            )
        })?;
        let base = self.flow.term(Node::Arg(slot));
        Ok(match far - to {
            0 => base,
            by => self.shifted(base, by),
        })
    }

    fn landed(&self, x: Term, y: Term) -> Option<i64> {
        let Node::Sub(base, _) = self.flow.node(x) else {
            return None;
        };
        let table = matches!(self.flow.node(base), Node::Arg(slot) if slot >= crate::model::TABLES);
        self.flow.number(y).filter(|_| table).map(|k| k as i64)
    }

    fn shifted(&mut self, x: Term, by: i64) -> Term {
        let size = self.flow.constant(by.unsigned_abs());
        let (node, back) = match self.flow.node(x) {
            Node::Add(a, k) => (Some(a), self.flow.number(k).map(i128::from)),
            Node::Sub(a, k) => (Some(a), self.flow.number(k).map(|k| -i128::from(k))),
            _ => (None, None),
        };
        if let Some((a, k)) = node.zip(back) {
            let all = k + i128::from(by);
            let size = self.flow.constant(all.unsigned_abs() as u64);
            return self.flow.term(match all < 0 {
                true => Node::Sub(a, size),
                false => Node::Add(a, size),
            });
        }
        self.flow.term(match by < 0 {
            true => Node::Sub(x, size),
            false => Node::Add(x, size),
        })
    }

    fn flat(&self, x: Term) -> (Option<crate::model::Region>, Vec<Term>, i128) {
        match self.flow.node(x) {
            Node::Num(n) => (None, Vec::new(), n.into()),
            Node::Arg(slot) => {
                let mut placed = self.law.signature.placed();
                match placed.find(|b| b.region.0 == slot) {
                    Some(b) => (Some(b.region), Vec::new(), 0),
                    None => (None, vec![x], 0),
                }
            }
            Node::Add(a, b) => {
                let (left, right) = (self.flat(a), self.flat(b));
                match left.0.is_some() && right.0.is_some() {
                    true => (None, vec![x], 0),
                    false => {
                        let all = left.1.into_iter().chain(right.1).collect();
                        (left.0.or(right.0), all, left.2 + right.2)
                    }
                }
            }
            Node::Sub(a, b) => {
                let (left, right) = (self.flat(a), self.flat(b));
                let mut rest = left.1.clone();
                let gone = right.1.iter().all(|y| {
                    let at = rest.iter().position(|z| z == y);
                    at.map(|i| rest.remove(i)).is_some()
                });
                match gone && right.0.is_none() {
                    true => (left.0, rest, left.2 - right.2),
                    false => (None, vec![x], 0),
                }
            }
            _ => (None, vec![x], 0),
        }
    }

    fn spot(&mut self, x: Term) -> Result<(crate::model::Region, Term), String> {
        let (Some(region), all, more) = self.flat(x) else {
            let mut told = self.flat(x).1.into_iter();
            return Err(match told.find_map(|y| self.flow.followed(y)) {
                Some(name) => format!(
                    "the code follows '{name}' as a pointer, and here it is a number: nothing is known of the memory behind it"
                ),
                None => "an address without a slice".into(),
            });
        };
        let mut index = self.flow.constant(0);
        for y in all {
            index = self.flow.term(Node::Add(index, y));
        }
        let by = i64::try_from(more).map_err(|_| "an address far from its slice".to_string())?;
        Ok((region, self.shifted(index, by)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn last(input: &[Insn]) -> Scalar {
        let mut code: Vec<_> = input
            .iter()
            .map(|op| Insn::read(op.encode()).unwrap())
            .collect();
        let mut steps: Vec<_> = code.iter().map(|op| op.scalar().unwrap()).collect();
        carries(&mut code, &mut steps);
        assert!(code
            .iter()
            .zip(input)
            .all(|(a, b)| a.encode() == b.encode()));
        *steps.last().unwrap()
    }

    #[test]
    fn flags_reach_both_successors_until_the_next_comparison() {
        let compare = Insn::Cmp(0, 1).scalar().unwrap();
        let select = Insn::Select(0, 2, 3, 11, false).scalar().unwrap();
        let code = [
            compare,
            Scalar::Test(2, 16),
            Scalar::Const(2, 3),
            select,
            Scalar::Ret,
            Scalar::Const(3, 4),
            compare,
            select,
            Scalar::Ret,
        ];
        assert_eq!(
            live_flags(&code),
            [false, true, true, true, false, false, false, true, false]
        );
        let jump = [Scalar::Jump(8), compare, select, Scalar::Ret];
        assert_eq!(live_flags(&jump), [true, false, true, false]);
        let back = [
            compare,
            select,
            Scalar::Zero(true, false, 0, -4),
            Scalar::Ret,
        ];
        assert_eq!(live_flags(&back), [false, true, true, false]);
    }

    #[test]
    fn return_registers_remain_live_up_to_their_last_write() {
        let ret = Scalar::Ret;
        let code = [Scalar::Const(1, 17), ret];
        assert_eq!(live(&[ret], 1), [BTreeSet::from([0])]);
        assert_eq!(live(&[ret], 2), [BTreeSet::from([0, 1])]);
        assert_eq!(
            live(&code, 3),
            [BTreeSet::from([0, 2]), BTreeSet::from([0, 1, 2])]
        );
    }

    #[test]
    fn carry_uses_the_full_add_and_has_one_entry() {
        let sum = Insn::Cmn(8, 3);
        let set = Insn::Carry(5, 31);
        assert_eq!(last(&[sum, set]), Scalar::Carry(5, 8, 3));
        for program in [
            vec![Insn::Beq(8), sum, set],
            vec![Insn::Plain(sum.encode() ^ (1 << 31)), set],
            vec![Insn::Plain(sum.encode() | (1 << 10)), set],
            vec![sum, Insn::Cmp(8, 3), set],
            vec![sum, Insn::Select(5, 31, 31, 2, true)],
            vec![sum, Insn::Carry(5, 3)],
        ] {
            assert!(matches!(last(&program), Scalar::Choice(..)));
        }
    }
}
