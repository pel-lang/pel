use super::machine::*;
use std::collections::BTreeMap;

fn cell(addr: Address, width: usize, size: usize) -> Option<usize> {
    let Offset(Stack(base), delta) = addr else {
        return None;
    };
    let at = base.checked_add(delta)?;
    (width == 8 && at.is_multiple_of(8) && at.checked_add(width)? <= size).then_some(at / 8)
}

fn private(body: &mut Body) -> bool {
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
    if body.frame == 0 || !private(body) {
        return;
    }
    let mut candidate = body.clone();
    replace(&mut candidate, |at| at / 8, body.frame / 8, &[]);
    let live = super::allocate::discard_unused(&mut candidate);
    if live[0].range(body.registers..).next().is_none() {
        *body = candidate;
    }
}

pub(super) fn fields(mut body: Body) -> Option<Body> {
    let mut cells = BTreeMap::new();
    let mut escaped = false;
    let mut check = |arg: &mut Arg| escaped |= matches!(arg, Stack(_));
    for block in &mut body.blocks {
        for op in &mut block.ops {
            let (base, delta, width) = match op {
                Inst::Set(_, Expr::Load(Offset(Stack(base), delta), width)) => {
                    (*base, *delta, *width)
                }
                Inst::Store(Offset(Stack(base), delta), width, v) => {
                    check(v);
                    (*base, *delta, *width)
                }
                _ => {
                    op.visit(&mut check);
                    continue;
                }
            };
            let at = base.checked_add(delta)?;
            if !matches!(width, 1 | 2 | 4 | 8)
                || !at.is_multiple_of(width)
                || at.checked_add(width).is_none_or(|end| end > body.frame)
                || cells.insert(at, width).is_some_and(|old| old != width)
            {
                return None;
            }
        }
        block.end.visit(&mut check);
    }
    if escaped || cells.is_empty() {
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
    replace(&mut body, |at| cells[&at], cells.len(), &widths);
    let live = super::allocate::discard_unused(&mut body);
    live[0].range(first..).next().is_none().then_some(body)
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

fn replace(body: &mut Body, index: impl Fn(usize) -> usize, count: usize, widths: &[usize]) {
    let first = body.registers;
    body.registers += count;
    body.frame = 0;
    for op in body.blocks.iter_mut().flat_map(|b| &mut b.ops) {
        match *op {
            Inst::Set(r, Expr::Load(Offset(Stack(base), off), _)) => {
                *op = Inst::Set(r, Expr::Copy(Var(first + index(base + off))));
            }
            Inst::Store(Offset(Stack(base), off), width, v) => {
                let value = if width == 8 || matches!(v, Var(r) if widths[r] <= width) {
                    Expr::Copy(v)
                } else {
                    Expr::Math(Alu::And, v, Num((1 << (width * 8)) - 1))
                };
                *op = Inst::Set(first + index(base + off), value);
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
