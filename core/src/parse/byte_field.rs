use super::{turn, Expr, Op, Parser, Shape, Size, Unit};

impl Parser<'_> {
    pub(super) fn byte_field(&mut self, name: String, mut index: Expr) -> Result<Expr, String> {
        if !self.ghost {
            return Err("a byte field in this position requires a specification".into());
        }
        if self.typed(&name) != Some(Shape::Slice(Unit::BYTE)) {
            return Err("a byte field requires an unsigned byte slice".into());
        }
        let reverse = if self.eat("be") {
            true
        } else {
            self.expect("le")?;
            false
        };
        let width = match self.token() {
            "u8" => Size::Byte,
            "u16" => Size::Half,
            "u32" => Size::Word,
            "u64" | "usize" => Size::Double,
            _ => return Err("a byte field needs an unsigned integer width".into()),
        }
        .bytes();
        self.pos += 1;
        self.expect("]")?;
        let mut cost = 8;
        turn::visit(&mut index, &mut |_| cost += 1);
        self.field_budget = self
            .field_budget
            .checked_sub(cost * width)
            .ok_or("expanded byte fields are too large")?;
        let binary = |op, x, y| Expr::Binary(op, Box::new(x), Box::new(y));
        let byte = |n| {
            let at = match n {
                0 => index.clone(),
                _ => Expr::Plus(Box::new(index.clone()), Box::new(Expr::Num(n))),
            };
            let value = self.element_of(name.clone(), at);
            let shift = 8 * if reverse { width - 1 - n } else { n };
            if shift == 0 {
                value
            } else {
                binary(Op::Shl, value, Expr::Num(shift))
            }
        };
        Ok((1..width).fold(byte(0), |word, i| binary(Op::Or, word, byte(i))))
    }
}
