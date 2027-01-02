use super::super::byte_plan::{Edit, Plan};
use super::vector::{compare, splat, Binary::*, Pair, Unary::*};
use super::*;

const BASE: u32 = 0;
const REMAINING: u32 = 1;
const WRITE: u32 = 3;
const READ: u32 = 4;
const END: u32 = 5;
const NEEDED: u32 = 7;
const COUNTS: u32 = 8;
const FULL: u32 = 9;

const PARAMETER: u32 = 20;
const TABLE: u32 = 23;
const KEY: u32 = 27;
const EIGHT: u32 = 28;
const NIBBLES: u32 = 29;
const OFFSETS: u32 = 30;
const WEIGHTS: u32 = 31;

fn x(register: u32) -> Arg {
    Var(register as usize)
}

fn selectors() -> [[u8; 16]; 4] {
    let mut rows = [[0; 16]; 4];
    for mask in 0usize..16 {
        for side in 0..2 {
            let mut lanes = [if side == 0 { 0 } else { 7 }; 4];
            let mut rank = if side == 0 {
                mask.count_ones() as usize
            } else {
                0
            };
            for i in 0..4 {
                if mask & (1 << i) == 0 {
                    lanes[rank] = (4 * side + i) as u8;
                    rank += 1;
                }
            }
            for pair in 0..2 {
                rows[2 * pair + side][mask] = lanes[2 * pair] | lanes[2 * pair + 1] << 4;
            }
        }
    }
    rows
}

impl Emit<'_> {
    fn compare_mask(&mut self, cc: Cc, d: u32, a: u32) {
        self.put(compare(cc.invert(), 0, true, d, a, KEY), Effect::Boundary);
    }

    fn add_signed_byte(&mut self, d: u32, source: u32, nonpositive: Label) {
        self.put(0x2b208000 | source << 16 | d << 5 | d, Effect::Flags);
        self.jump(nonpositive, 0x5400000d, true);
    }

    fn post_byte(&mut self, load: bool, reg: u32, base: u32) {
        self.put(
            0x38001400 | u32::from(load) << 22 | base << 5 | reg,
            Effect::Boundary,
        );
    }

    fn reserve(&mut self, cc: Cc, again: Label, ready: Label, tail: Label) {
        self.adjust(REMAINING, REMAINING, 16, true);
        self.put(0x3ce06800 | REMAINING << 16 | BASE << 5, Effect::Boundary);
        self.compare_mask(cc, 1, 0);
        if cc != Cc::Eq {
            self.unary(Not, 1, 1);
        }
        self.unary(Addv, 1, 1);
        self.unary(FmovW, COUNTS, 1);
        self.add_signed_byte(NEEDED, COUNTS, ready);
        self.subtract_flags(ZERO, Test(Cc::Eq, x(NEEDED), Num(8)));
        self.adjust(COUNTS, END, 16, true);
        self.select(END, Cc::Eq, x(COUNTS), x(END), Alternative::Same);
        self.conditional(Test(Cc::Hs, x(REMAINING), Num(80)), again);
        self.jump(tail, 0x14000000, false);
    }

    fn selector_tables(&mut self) {
        self.number(10, u32::from_le_bytes([1, 2, 4, 8]).into());
        self.unary(Dup4s, WEIGHTS, 10);
        self.row(
            OFFSETS,
            std::array::from_fn(|i| if i % 8 < 4 { 0 } else { 0x88 }),
        );
        self.put(splat(15, NIBBLES), Effect::Boundary);
        self.put(splat(8, EIGHT), Effect::Boundary);
        let counts = u64::from_le_bytes([8; 8]);
        if let Some((_, word)) = logical_immediate(FULL, Alu::Or, Num(0), Num(counts)) {
            self.put(word | ZERO << 5, Effect::Register);
        } else {
            self.number(FULL, counts);
        }
        for (i, row) in selectors().into_iter().enumerate() {
            self.row(TABLE + i as u32, row);
        }
    }

    fn drop_masks(&mut self, cc: Cc) {
        self.pair_q(Pair::Load, 2, READ, 32);
        self.pair_q(Pair::LoadPost, 0, READ, 64);
        for i in 0..4 {
            self.compare_mask(cc, 4 + i, i);
        }
        for v in 4..8 {
            self.vector(if cc == Cc::Eq { Bic } else { And }, v, WEIGHTS, v);
        }
        self.vector(Addp, 4, 4, 5);
        self.vector(Addp, 6, 6, 7);
        self.vector(Addp, 4, 4, 6);
        self.unary(Cnt, 5, 4);
        self.vector(Addp, 6, 5, 5);
        self.vector(Sub8b, 6, EIGHT, 6);
        self.unary(FmovX, COUNTS, 6);
    }

    fn shuffle(&mut self) {
        self.orr_high_bytes(4, 16);
        self.vector(Tbl2, 16, TABLE, 4);
        self.vector(Tbl2, 17, TABLE + 2, 4);
        self.unary(Neg, 5, 5);
        self.ushll_halves(18, 5, false, 2);
        self.ushll_halves(19, 5, true, 2);
        self.vector(Zip1, 4, 16, 17);
        self.vector(Zip2, 7, 16, 17);
        self.vector(Ushl4s, 4, 4, 18);
        self.vector(Ushl4s, 7, 7, 19);
        for (packed, first) in [(4, 0), (7, 2)] {
            self.vector(Orr, packed, packed, OFFSETS);
            self.vector(And, 6, packed, NIBBLES);
            self.ushr_bytes(packed, packed, 4);
            self.vector(Zip1, 16, 6, packed);
            self.vector(Zip2, 17, 6, packed);
            self.vector(Tbl1, first, first, 16);
            self.vector(Tbl1, first + 1, first + 1, 17);
        }
    }

    fn store_groups(&mut self) {
        for i in 0..8 {
            let step = 10 + i % 2;
            let shift = i * 8;
            self.put(
                0xd3400000 | shift << 16 | (shift + 7) << 10 | COUNTS << 5 | step,
                Effect::Register,
            );
            self.store_lane(i / 2, i % 2, WRITE, step);
        }
    }

    fn vector_edits(&mut self, edits: [Edit; 2]) {
        for (idx, op) in edits.into_iter().enumerate() {
            let k = PARAMETER + idx as u32;
            for i in 0..4 {
                match op {
                    Edit::Keep => {}
                    Edit::Set(_) => self.vector(Orr, i, k, k),
                    Edit::Add(_) => self.vector(Add16b, i, i, k),
                    Edit::SubFrom(_) => self.vector(Sub16b, i, k, i),
                    Edit::Multiply(_) => self.vector(Mul16b, i, i, k),
                    Edit::And(_) => self.vector(And, i, i, k),
                    Edit::Or(_) => self.vector(Orr, i, i, k),
                    Edit::Xor(_) => self.vector(Eor, i, i, k),
                }
            }
        }
    }

    fn scalar_edit(&mut self, op: Edit) {
        let r = COUNTS;
        match op {
            Edit::Keep => {}
            Edit::Set(n) => self.number(r, n.into()),
            Edit::Add(n) => self.adjust(r, r, n.into(), false),
            Edit::SubFrom(n) => self.maths(r, Alu::Sub, Num(n.into()), x(r)),
            Edit::Multiply(n) => self.maths(r, Alu::Mul, x(r), Num(n.into())),
            Edit::And(n) => self.maths(r, Alu::And, x(r), Num(n.into())),
            Edit::Or(n) => self.maths(r, Alu::Or, x(r), Num(n.into())),
            Edit::Xor(n) => self.maths(r, Alu::Xor, x(r), Num(n.into())),
        }
    }

    fn retain(&mut self, plan: Plan) -> Result<(), String> {
        let Plan {
            comparison: cc,
            key,
            edits,
        } = plan;
        let [reserve, ready, block, next, tail, done, all] = std::array::from_fn(|i| i);
        let mut labels = [0; 7];
        self.mov(WRITE, BASE);
        self.mov(READ, BASE);
        self.maths(END, Alu::Add, x(BASE), x(REMAINING));
        self.conditional(Test(Cc::Lo, x(REMAINING), Num(80)), tail);
        self.put(splat(key, KEY), Effect::Boundary);
        self.number(NEEDED, 8);
        labels[reserve] = self.image.text.len();
        self.reserve(cc, reserve, ready, tail);
        labels[ready] = self.image.text.len();
        self.adjust(REMAINING, REMAINING, 64, true);
        self.selector_tables();
        for (idx, edit) in edits.into_iter().enumerate() {
            if let Some(k) = edit.constant() {
                self.put(splat(k, PARAMETER + idx as u32), Effect::Boundary);
            }
        }
        labels[block] = self.image.text.len();
        self.drop_masks(cc);
        self.vector_edits(edits);
        self.conditional(Test(Cc::Eq, x(COUNTS), Num(0)), next);
        self.conditional(Test(Cc::Eq, x(COUNTS), x(FULL)), all);
        self.shuffle();
        self.store_groups();
        labels[next] = self.image.text.len();
        self.subtract_flags(REMAINING, Test(Cc::Hs, x(REMAINING), Num(64)));
        self.jump(block, 0x54000000 | bits(Cc::Hs), true);
        labels[tail] = self.image.text.len();
        self.conditional(Test(Cc::Eq, x(READ), x(END)), done);
        self.post_byte(true, COUNTS, READ);
        self.conditional(Test(cc.invert(), x(COUNTS), Num(key.into())), tail);
        for op in edits {
            self.scalar_edit(op);
        }
        self.post_byte(false, COUNTS, WRITE);
        self.jump(tail, 0x14000000, false);
        labels[done] = self.image.text.len();
        self.maths(BASE, Alu::Sub, x(WRITE), x(BASE));
        self.put(0xd65f03c0, Effect::Boundary);
        labels[all] = self.image.text.len();
        self.adjust(WRITE, WRITE, 64, false);
        if edits == [Edit::Keep; 2] {
            self.conditional(Test(Cc::Eq, x(WRITE), x(READ)), next);
        }
        self.pair_q(Pair::Store, 0, WRITE, -64);
        self.pair_q(Pair::Store, 2, WRITE, -32);
        self.jump(next, 0x14000000, false);
        self.resolve(&labels)
    }
}

pub(in crate::arm64) fn encode(image: &mut Object, body: Body, plan: Plan) -> Result<(), String> {
    let offset = image.text.len();
    let mut output = Emit {
        name: &body.name,
        image,
        frame: Frame {
            homes: (0..16).map(|i| Some(Home::Cpu(i))).collect(),
            live_after_extend: Default::default(),
            saved: vec![],
            deferred: 0,
            outgoing: 0,
            bytes: 0,
        },
        jumps: vec![],
        state: State::default(),
        search: false,
    };
    output.retain(plan)?;
    image.functions.push(Symbol {
        name: body.name,
        public: body.public,
        offset,
        size: image.text.len() - offset,
    });
    Ok(())
}

#[test]
fn table_pairs_place_live_indices_in_order_for_every_group() {
    let [a, b, c, d] = selectors();
    for drop in 0usize..256 {
        let (left, right) = (drop & 15, drop >> 4);
        let packed = u32::from_le_bytes([a[left], c[left], b[right], d[right]]);
        let shifted = packed >> (4 * left.count_ones());
        let kept = (0..8).filter(|i| drop & (1 << i) == 0);
        for (rank, index) in kept.enumerate() {
            assert_eq!((shifted >> (4 * rank)) & 15, index, "drop {drop}");
        }
    }
}
