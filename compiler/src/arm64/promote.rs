use super::machine::*;
use std::collections::BTreeMap;

fn cell(addr: Address, width: usize, size: usize) -> Option<usize> {
    let Offset(Stack(base), delta) = addr else {
        return None;
    };
    let at = base.checked_add(delta)?;
    (width == 8 && at.is_multiple_of(8) && at.checked_add(width)? <= size).then_some(at / 8)
}

pub(super) fn private_words(body: &mut Body) -> bool {
    let size = body.frame;
    let mut escapes = false;
    let mut check = |a: &mut Arg| escapes |= matches!(a, Stack(_));
    for block in &mut body.blocks {
        for op in &mut block.ops {
            match op {
                Inst::Set(_, Expr::Load(addr, w)) if cell(*addr, *w, size).is_some() => {}
                Inst::Store(addr, w, v) if cell(*addr, *w, size).is_some() => check(v),
                _ => op.visit(&mut check),
            }
        }
        block.end.visit(&mut check);
    }
    !escapes
}

pub fn after_expansion(body: &mut Body) {
    if body.frame != 0 {
        super::simplify::run(body);
        super::allocate::discard_unused(body);
        run(body);
    }
}

pub fn run(body: &mut Body) {
    if body.frame == 0 || !private_words(body) {
        return;
    }
    let mut candidate = body.clone();
    replace(&mut candidate, |at| Some(at / 8), body.frame / 8, &[], 0);
    let live = super::allocate::discard_unused(&mut candidate);
    if live[0].range(body.registers..).next().is_none() {
        *body = candidate;
    }
}

pub(super) fn fields(body: Body) -> Option<Body> {
    partial(body).filter(|b| b.frame == 0)
}

pub(super) fn partial(mut body: Body) -> Option<Body> {
    let ends = &body.allocation_ends;
    if ends.last() != Some(&body.frame) {
        return None;
    }
    let owner = |at| ends.partition_point(|&end| end <= at);
    let mut pinned = vec![false; ends.len() + 1];
    let mut cells = BTreeMap::new();
    let mut pin = |a: &mut Arg| {
        if let Stack(at) = *a {
            pinned[owner(at)] = true;
        }
    };
    for block in &mut body.blocks {
        for op in &mut block.ops {
            let (base, delta, width) = match op {
                Inst::Set(_, Expr::Load(Offset(Stack(base), delta), width)) => {
                    (*base, *delta, *width)
                }
                Inst::Store(Offset(Stack(base), delta), width, v) => {
                    pin(v);
                    (*base, *delta, *width)
                }
                _ => {
                    op.visit(&mut pin);
                    continue;
                }
            };
            let at = base.checked_add(delta)?;
            if !matches!(width, 1 | 2 | 4 | 8)
                || !at.is_multiple_of(width)
                || at.checked_add(width)? > *ends.get(owner(base))?
                || cells.insert(at, width).is_some_and(|old| old != width)
            {
                return None;
            }
        }
        block.end.visit(&mut pin);
    }
    if pinned.pop()? {
        return None;
    }
    cells.retain(|&at, _| !pinned[owner(at)]);
    if cells.is_empty() {
        return None;
    }
    let mut end = 0;
    for (index, (&start, width)) in cells.iter_mut().enumerate() {
        if start < end {
            return None;
        }
        end = start + *width;
        *width = index;
    }
    let first = body.registers;
    let widths = value_widths(&body);
    let keep = pinned.iter().rposition(|&p| p).map_or(0, |i| i + 1);
    replace(
        &mut body,
        |at| cells.get(&at).copied(),
        cells.len(),
        &widths,
        keep,
    );
    let live = super::allocate::discard_unused(&mut body);
    if live[0].range(first..).next().is_some() {
        return None;
    }
    if body.frame == 0 && body.blocks.len() >= 3 {
        super::simplify::run(&mut body);
        super::thread::run(&mut body);
    }
    Some(body)
}

fn value_widths(body: &Body) -> Vec<usize> {
    let mut widths = vec![0; body.registers];
    for &r in body.params.iter().flatten() {
        widths[r] = 8;
    }
    for op in body.blocks.iter().flat_map(|b| &b.ops) {
        let width = match *op {
            Inst::Set(_, Expr::Load(_, n)) => n,
            Inst::Set(_, Expr::Flag(_, 0..=255)) => 1,
            _ => 8,
        };
        op.defs(|r| widths[r] = widths[r].max(width));
    }
    widths
}

fn replace(
    body: &mut Body,
    index: impl Fn(usize) -> Option<usize>,
    count: usize,
    widths: &[usize],
    keep: usize,
) {
    let first = body.registers;
    body.registers += count;
    body.allocation_ends.truncate(keep);
    body.frame = body.allocation_ends.last().copied().unwrap_or(0);
    for op in body.blocks.iter_mut().flat_map(|b| &mut b.ops) {
        match *op {
            Inst::Set(r, Expr::Load(Offset(Stack(base), off), _)) => {
                if let Some(cell) = index(base + off) {
                    *op = Inst::Set(r, Expr::Copy(Var(first + cell)));
                }
            }
            Inst::Store(Offset(Stack(base), off), width, v) => {
                let Some(cell) = index(base + off) else {
                    continue;
                };
                let value = if width == 8 || matches!(v, Var(r) if widths[r] <= width) {
                    Expr::Copy(v)
                } else {
                    Expr::Math(Alu::And, v, Num((1 << (width * 8)) - 1))
                };
                *op = Inst::Set(first + cell, value);
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn promotion_needs_a_definition_on_every_incoming_path() {
        let mut b = Body::new("partial", false);
        let addr = b.space(8);
        let write = b.block();
        let read = b.block();
        b.end(Exit::If(Test(Cc::Ne, Num(0), Num(1)), write, read));
        b.at = write;
        b.store(addr, 0, 8, Num(1));
        b.end(Exit::Jump(read));
        b.at = read;
        let r = b.load(addr, 0, 8);
        b.end(Exit::Return(vec![r]));
        let saved = b.clone();
        run(&mut b);
        assert_eq!(b, saved);
        assert!(fields(b).is_none());
    }

    #[test]
    fn mixed_fields_share_neither_storage_nor_high_bits() {
        let mut b = Body::new("mixed", false);
        let base = b.space(16);
        let mut result = Vec::new();
        for (offset, width) in [(0, 1), (1, 1), (2, 2), (4, 4), (8, 8)] {
            b.store(base, offset, width, Num(u64::MAX - offset as u64));
            result.push(b.load(Stack(offset), 0, width));
        }
        b.end(Exit::Return(result));
        let mut b = fields(b).unwrap();
        super::super::simplify::run(&mut b);
        assert_eq!(b.frame, 0);
        assert_eq!(
            b.blocks[0].end,
            Exit::Return(vec![
                Num(255),
                Num(254),
                Num(65533),
                Num(0xffff_fffb),
                Num(u64::MAX - 8)
            ])
        );
    }

    #[test]
    fn partial_overlap_mixed_views_and_escaped_cells_keep_storage() {
        for (off, width) in [(0, 1), (1, 1), (2, 2), (4, 8), (16, 1), (usize::MAX, 1)] {
            let mut b = Body::new("overlap", false);
            let base = b.space(16);
            b.store(base, 0, 4, Num(17));
            let r = b.load(base, off, width);
            b.end(Exit::Return(vec![r]));
            assert!(fields(b).is_none());
        }
        let mut b = Body::new("alias", false);
        let base = b.space(8);
        b.store(base, 0, 1, Num(4));
        b.call("touch", vec![base], &[]);
        let r = b.load(base, 0, 1);
        b.end(Exit::Return(vec![r]));
        assert!(fields(b).is_none());
    }

    #[test]
    fn an_interior_address_keeps_its_entire_allocation() {
        let mut b = Body::new("views", false);
        let before = b.space(8);
        let shared = b.space(24);
        let after = b.space(8);
        b.store(before, 0, 8, Num(6));
        b.store(shared, 0, 8, Num(7));
        b.store(shared, 16, 8, Num(9));
        b.store(after, 0, 1, Num(256));
        let interior = b.offset(shared, 8);
        b.call("visit", vec![interior], &[]);
        let a = b.load(before, 0, 8);
        let x = b.load(shared, 0, 8);
        let y = b.load(shared, 16, 8);
        let z = b.load(after, 0, 1);
        b.end(Exit::Return(vec![a, x, y, z]));
        assert!(fields(b.clone()).is_none());
        let mut b = partial(b).unwrap();
        super::super::simplify::run(&mut b);
        super::super::allocate::discard_unused(&mut b);
        assert_eq!(b.frame, 32);
        assert_eq!(b.blocks[0].end, Exit::Return(vec![Num(6), x, y, Num(0)]));
        assert_eq!(b.blocks[0].ops.len(), 5);
        assert!(matches!(&b.blocks[0].ops[2], Inst::Call(_, args, ..) if args == &[Stack(16)]));
        assert_eq!(
            b.blocks[0].ops[0],
            Inst::Store(Offset(shared, 0), 8, Num(7))
        );
        assert_eq!(
            b.blocks[0].ops[1],
            Inst::Store(Offset(shared, 16), 8, Num(9))
        );
    }

    #[test]
    fn indirect_uses_keep_storage_and_direct_access_cannot_cross_slots() {
        for path in 0..5 {
            let mut b = Body::new("exposed", false);
            let p = b.argument();
            let base = b.space(16);
            let next = b.space(8);
            b.store(base, 8, 8, Num(19));
            b.store(next, 0, 8, Num(42));
            let mut result = vec![];
            match path {
                0 => b.store(p, 0, 8, base),
                1 => b.push(Inst::Store(Index(base, p, 3), 8, Num(9))),
                2 => result.push(base),
                3 => b.store(base, 16, 8, Num(5)),
                _ => b.call("visit", vec![Stack(24)], &[]),
            }
            result.push(b.load(base, 8, 8));
            result.push(b.load(next, 0, 8));
            b.end(Exit::Return(result));
            if path < 3 {
                let candidate = partial(b).unwrap();
                assert_eq!(candidate.frame, 16);
                assert!(candidate.blocks[0]
                    .ops
                    .iter()
                    .any(|op| matches!(op, Inst::Set(_, Expr::Load(Offset(Stack(0), 8), 8)))));
            } else {
                assert!(partial(b).is_none());
            }
        }
    }

    #[test]
    fn narrow_stores_consider_every_reaching_definition() {
        let mut b = Body::new("updates", false);
        let base = b.space(8);
        let input = b.argument();
        let value = b.reg();
        let wide = b.block();
        let join = b.block();
        b.set(value, Expr::Flag(Test(Cc::Ne, input, Num(0)), 1));
        b.end(Exit::If(Test(Cc::Hi, input, Num(99)), wide, join));
        b.at = wide;
        b.set(value, Expr::Copy(input));
        b.end(Exit::Jump(join));
        b.at = join;
        b.store(base, 0, 1, Var(value));
        let r = b.load(base, 0, 1);
        b.end(Exit::Return(vec![r]));
        let b = fields(b).unwrap();
        assert!(matches!(
            b.blocks[join].ops[0],
            Inst::Set(_, Expr::Math(Alu::And, _, Num(255)))
        ));
    }

    #[test]
    fn only_disjoint_private_words_become_registers() {
        for escape in [false, true] {
            let mut b = Body::new("select", false);
            let addr = b.space(16);
            b.store(addr, 8, 8, Num(42));
            if escape {
                b.call("touch", vec![addr], &[]);
            }
            let result = b.load(Stack(8), 0, 8);
            b.end(Exit::Return(vec![result]));
            run(&mut b);
            assert_eq!(b.frame, if escape { 16 } else { 0 });
            assert_eq!(matches!(b.blocks[0].ops[0], Inst::Store(..)), escape);
        }
        for (off, width) in [(1, 8), (4, 4)] {
            let mut b = Body::new("overlap", false);
            let addr = b.space(16);
            b.store(addr, 0, 8, Num(42));
            let result = b.load(addr, off, width);
            b.end(Exit::Return(vec![result]));
            run(&mut b);
            assert_eq!(b.frame, 16);
        }
    }
}
