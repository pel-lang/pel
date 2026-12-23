use super::*;

impl Builder<'_> {
    pub(super) fn view(
        &mut self,
        s: &State,
        expr: &Expr,
        mode: Mode,
    ) -> Result<Option<View>, String> {
        let (region, version, bounds) = match expr {
            Expr::Name(n) => {
                let Ok((region, version)) = self.region(s, n, mode) else {
                    return Ok(None);
                };
                (region, version, None)
            }
            Expr::Slice(n, lo, hi) => {
                let (region, version) = self.region(s, n, mode)?;
                (region, version, Some((lo, hi)))
            }
            Expr::Old(x) if mode == Mode::Ghost => return self.view(s, x, Mode::Entry),
            _ => return Ok(None),
        };
        if self.function.signature.unit(region) != Size::Byte {
            return Err("compare slices of wide elements by index".into());
        }
        let extent = self.term(Value::Argument(region.length()));
        let (start, length) = if let Some((lo, hi)) = bounds {
            let start = self.expr(s, lo, mode)?;
            self.number(start)?;
            let end = self.expr(s, hi, mode)?;
            self.number(end)?;
            self.need(s, Reason::Range, Test(start, Cmp::Le, end))?;
            self.need(s, Reason::Range, Test(end, Cmp::Le, extent))?;
            let length = match (self.values[start.0], self.values[end.0]) {
                (Value::Num(0), _) => end,
                (_, Value::Plus(a, b)) if a == start => b,
                (_, Value::Plus(a, b)) if b == start => a,
                (Value::Num(a), Value::Num(b)) if a <= b => self.term(Value::Num(b - a)),
                _ if end == start => self.term(Value::Num(0)),
                _ => self.term(Value::Minus(end, start)),
            };
            (start, length)
        } else {
            (self.term(Value::Num(0)), extent)
        };
        Ok(Some(View {
            region,
            version,
            start,
            length,
        }))
    }

    pub(super) fn shift(&mut self, a: Id, b: Id) -> Id {
        match (self.values[a.0], self.values[b.0]) {
            (Value::Num(0), _) => b,
            (_, Value::Num(0)) => a,
            _ => self.sum(a, b),
        }
    }
}
