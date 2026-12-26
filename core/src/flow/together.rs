use super::emit::{Code, Depth, Segment};
use crate::arm::{input, Insn, HIGH, SLOT};
use crate::model::{Signature, Size};
use crate::parse::{Function, Team, COUNT, ROOM, TARGET};
use std::collections::BTreeMap;

const LIBRARY: u64 = 8192;
const SHIFT: u32 = 17;
const DONE: u32 = 128;
const COUNTER: u32 = 256;
const PART: u32 = 512;
const SLOTS: u32 = 520;
const CREW: u64 = 64;
const FRAME: u64 = 32;
const SP: u32 = 31;
const LINK: u32 = 30;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Mark {
    Crew,
    Give,
    Own,
    Next,
    Take,
    Back,
    Wait,
    End,
    Child,
    Run,
}

#[derive(Clone, Copy)]
enum Jump {
    Always,
    Call,
    Beyond,
    Zero(u32),
    Filled(u32),
    Place(u32),
}

#[derive(Default)]
struct Text {
    code: Vec<Insn>,
    jumps: Vec<(usize, Jump, Mark)>,
    marks: BTreeMap<Mark, usize>,
}

impl Text {
    fn put(&mut self, word: u32) {
        self.code.push(Insn::Raw(word));
    }

    fn mark(&mut self, name: Mark) {
        self.marks.insert(name, self.code.len());
    }

    fn jump(&mut self, kind: Jump, to: Mark) {
        self.jumps.push((self.code.len(), kind, to));
        self.put(0);
    }

    fn load(&mut self, d: u32, from: u32, at: u32) {
        self.put(0xf940_0000 | (at / 8) << 10 | from << 5 | d);
    }

    fn store(&mut self, s: u32, to: u32, at: u32) {
        self.put(0xf900_0000 | (at / 8) << 10 | to << 5 | s);
    }

    fn load_two(&mut self, a: u32, b: u32, at: u32) {
        self.put(0xa940_0000 | (at / 8) << 15 | b << 10 | SP << 5 | a);
    }

    fn store_two(&mut self, a: u32, b: u32, at: u32) {
        self.put(0xa900_0000 | (at / 8) << 15 | b << 10 | SP << 5 | a);
    }

    fn release(&mut self, s: u32, to: u32) {
        self.put(0xc89f_fc00 | to << 5 | s);
    }

    fn wait(&mut self, from: u32, number: u32, name: Mark) {
        self.mark(name);
        self.put(0xf8bf_c000 | from << 5 | 8);
        self.put(0xcb00_0000 | number << 16 | 8 << 5 | 8);
        self.jump(Jump::Filled(8), name);
    }

    fn copy(&mut self, d: u32, s: u32) {
        self.put(0xaa00_03e0 | s << 16 | d);
    }

    fn zero(&mut self, d: u32) {
        self.put(0xd280_0000 | d);
    }

    fn add(&mut self, d: u32, a: u32, n: u32) {
        self.put(0x9100_0000 | n << 10 | a << 5 | d);
    }

    fn less(&mut self, d: u32, a: u32, n: u32) {
        self.put(0xd100_0000 | n << 10 | a << 5 | d);
    }

    fn compare(&mut self, a: u32, b: u32) {
        self.put(0xeb00_001f | b << 16 | a << 5);
    }

    fn region(&mut self, d: u32, room: u32, part: u32) {
        self.put(0x8b00_0000 | part << 16 | SHIFT << 10 | room << 5 | d);
    }

    fn back(&mut self) {
        self.put(0xd65f_03c0);
    }

    fn finish(mut self) -> Vec<Insn> {
        for (at, kind, to) in self.jumps {
            let off = (self.marks[&to] as i64 - at as i64) as u32;
            let near = (off & 0x7_ffff) << 5;
            self.code[at] = Insn::Raw(match kind {
                Jump::Always => 0x1400_0000 | off & 0x3ff_ffff,
                Jump::Call => 0x9400_0000 | off & 0x3ff_ffff,
                Jump::Beyond => 0x5400_0002 | near,
                Jump::Zero(r) => 0xb400_0000 | near | r,
                Jump::Filled(r) => 0xb500_0000 | near | r,
                Jump::Place(d) => 0x1000_0000 | near | d,
            });
        }
        self.code
    }
}

fn slot(k: usize) -> (bool, u32) {
    match input(k) {
        r if r >= SLOT => (true, u32::from(r - SLOT)),
        r => (false, u32::from(r)),
    }
}

fn crew(text: &mut Text) {
    text.mark(Mark::Crew);
    text.put(0xa9bc_7bfd);
    text.store_two(19, 20, 16);
    text.store_two(21, 22, 32);
    text.store_two(23, 15, 48);
    text.copy(19, 0);
    text.put(0xd34e_fc34);
    text.copy(21, 2);
    text.copy(22, 3);
    text.zero(23);
    text.jump(Jump::Zero(20), Mark::Own);
    text.load(8, 19, COUNTER);
    text.add(8, 8, 1);
    text.jump(Jump::Zero(8), Mark::Own);
    text.store(8, 19, COUNTER);
    text.mark(Mark::Give);
    text.add(8, 23, 1);
    text.compare(8, 21);
    text.jump(Jump::Beyond, Mark::Own);
    text.compare(23, 20);
    text.jump(Jump::Beyond, Mark::Own);
    text.region(0, 19, 23);
    text.store(23, 0, PART);
    text.store(22, 0, SLOTS);
    text.load(1, 19, COUNTER);
    text.jump(Jump::Place(2), Mark::Child);
    text.code.push(Insn::Outer(0));
    text.jump(Jump::Filled(0), Mark::Own);
    text.load(1, 19, COUNTER);
    text.region(9, 19, 23);
    text.add(23, 23, 1);
    text.release(1, 9);
    text.jump(Jump::Always, Mark::Give);
    text.mark(Mark::Own);
    text.copy(20, 23);
    text.mark(Mark::Next);
    text.compare(20, 21);
    text.jump(Jump::Beyond, Mark::Take);
    text.copy(0, 20);
    text.copy(1, 22);
    text.jump(Jump::Call, Mark::Run);
    text.add(20, 20, 1);
    text.jump(Jump::Always, Mark::Next);
    text.mark(Mark::Take);
    text.zero(20);
    text.mark(Mark::Back);
    text.compare(20, 23);
    text.jump(Jump::Beyond, Mark::End);
    text.region(0, 19, 20);
    text.code.push(Insn::Outer(1));
    text.load(1, 19, COUNTER);
    text.region(9, 19, 20);
    text.add(9, 9, DONE);
    text.add(20, 20, 1);
    text.wait(9, 1, Mark::Wait);
    text.jump(Jump::Always, Mark::Back);
    text.mark(Mark::End);
    text.load_two(19, 20, 16);
    text.load_two(21, 22, 32);
    text.load_two(23, 15, 48);
    text.put(0xa8c4_7bfd);
    text.back();
    text.wait(1, 0, Mark::Child);
    text.less(SP, SP, 32);
    text.store_two(0, 1, 0);
    text.store(LINK, SP, 16);
    text.load(0, 1, PART);
    text.load(1, 1, SLOTS);
    text.jump(Jump::Call, Mark::Run);
    text.load_two(0, 1, 0);
    text.load(LINK, SP, 16);
    text.add(SP, SP, 32);
    text.add(9, 1, DONE);
    text.release(0, 9);
    text.back();
}

struct Ends {
    room: usize,
    count: usize,
    target: Option<(usize, u64)>,
    all: usize,
}

impl Ends {
    fn of(own: &Signature) -> Option<Self> {
        let room = own.buffer(ROOM)?.region.0;
        let count = own.scalars.iter().find(|s| s.name == COUNT)?.slot;
        let target = own.buffer(TARGET);
        Some(Self {
            room,
            count,
            target: target.map(|b| (b.region.0, b.unit.stride)),
            all: own.slots(),
        })
    }

    fn passed(&self) -> impl Iterator<Item = usize> {
        let room = self.room;
        let end = self.target.map_or(self.count, |t| t.0);
        (0..end).filter(move |k| !(room..room + 2).contains(k))
    }
}

fn enter(text: &mut Text, ends: &Ends) -> u32 {
    let link = 8 * ends.all as u32;
    let frame = (link + 8).next_multiple_of(16);
    text.less(SP, SP, frame);
    for k in 0..ends.all {
        let at = k as u32;
        match slot(k) {
            (true, s) => text.put(0xfd00_0000 | at << 10 | SP << 5 | s),
            (false, s) => text.store(s, SP, 8 * at),
        }
    }
    text.store(LINK, SP, link);
    text.load(0, SP, 8 * ends.room as u32);
    text.load(1, SP, 8 * ends.room as u32 + 8);
    text.load(2, SP, 8 * ends.count as u32);
    text.add(3, SP, 0);
    text.jump(Jump::Call, Mark::Crew);
    text.zero(0);
    text.load(LINK, SP, link);
    text.add(SP, SP, frame);
    text.back();
    frame
}

fn run(text: &mut Text, ends: &Ends, piece: usize) -> Result<(), String> {
    text.mark(Mark::Run);
    text.less(SP, SP, 32);
    text.store_two(0, 1, 0);
    text.store(LINK, SP, 16);
    text.copy(12, 1);
    text.copy(13, 0);
    for (j, k) in ends.passed().enumerate() {
        let at = k as u32;
        match slot(j + 1) {
            (true, d) => text.put(0xfd40_0000 | at << 10 | 12 << 5 | d),
            (false, d) => text.load(d, 12, 8 * at),
        }
    }
    match slot(0) {
        (true, d) => text.put(0x9e67_0000 | 13 << 5 | d),
        (false, d) => text.copy(d, 13),
    }
    text.code.push(Insn::Call(piece as u32));
    if let Some((target, stride)) = ends.target {
        text.load_two(1, 2, 0);
        text.load(3, 2, 8 * target as u32);
        let sizes = [Size::Byte, Size::Half, Size::Word, Size::Double];
        let size = sizes.into_iter().find(|s| s.bytes() == stride);
        let size = size.ok_or("a part gives its result to a number")?;
        text.code.push(Insn::Place(0, 3, 1, size));
    }
    text.load(LINK, SP, 16);
    text.add(SP, SP, 32);
    text.back();
    Ok(())
}

pub(super) fn code(
    function: &Function,
    team: &Team,
    helpers: &[Function],
    inner: u64,
) -> Result<Code, String> {
    let piece = helpers.iter().position(|h| h.name == team.piece);
    let piece = piece.ok_or_else(|| format!("the part '{}' is missing", team.part))?;
    let need = inner + 2 * FRAME;
    if need > team.stack {
        return Err(format!(
            "the part '{}' needs {need} bytes of stack, but the block gives {}",
            team.part, team.stack
        ));
    }
    let ends = Ends::of(&function.signature).ok_or("missing room of the threads")?;
    let mut text = Text::default();
    let frame = enter(&mut text, &ends);
    crew(&mut text);
    run(&mut text, &ends, piece)?;
    let code = text.finish();
    let near = (SLOT..SLOT + 8).chain(SLOT + 16..HIGH);
    let far = HIGH..HIGH + 32;
    let base = u64::from(frame) + CREW + LIBRARY.max(FRAME + inner);
    Ok(Code {
        flat: Vec::new(),
        raw: Vec::new(),
        dead: Default::default(),
        placed: vec![0],
        size: 4 * code.len(),
        own: 0,
        base: 0,
        linked: false,
        touched: (0..15).chain(near).chain(far).collect(),
        kept: Vec::new(),
        left: BTreeMap::new(),
        inputs: None,
        frame: 0,
        cells: 0,
        spots: BTreeMap::new(),
        depth: Depth { unit: 0, base },
        segments: BTreeMap::from([(
            0,
            Segment {
                code,
                ..Segment::default()
            },
        )]),
    })
}
