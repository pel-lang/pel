use super::machine::*;

fn cell(addr: Address, width: usize, size: usize) -> Option<usize> {
    let Offset(Stack(base), delta) = addr else {
        return None;
    };
    let at = base.checked_add(delta)?;
    (width == 8 && at.is_multiple_of(8) && at < size).then_some(at / 8)
}

pub fn run(body: &mut Body) {
    let size = body.frame;
    if size == 0 {
        return;
    }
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
    if escapes {
        return;
    }
    let first = body.registers;
    body.registers += size / 8;
    body.frame = 0;
    for op in body.blocks.iter_mut().flat_map(|b| &mut b.ops) {
        match *op {
            Inst::Set(r, Expr::Load(a, w)) => {
                if let Some(i) = cell(a, w, size) {
                    *op = Inst::Set(r, Expr::Copy(Var(first + i)));
                }
            }
            Inst::Store(a, w, v) => {
                if let Some(i) = cell(a, w, size) {
                    *op = Inst::Set(first + i, Expr::Copy(v));
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
