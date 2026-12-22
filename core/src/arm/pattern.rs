use super::*;

fn offset(m: &Model, index: Id) -> (Option<Id>, u64) {
    match m.value(index) {
        Value::Num(k) => (None, k),
        Value::Plus(base, delta) => match m.value(delta) {
            Value::Num(k) => (Some(base), k),
            _ => (Some(index), 0),
        },
        _ => (Some(index), 0),
    }
}

type Site = (usize, fn(u32) -> Insn<usize>);

pub(super) fn join(out: &mut [Insn<usize>], sites: Vec<Site>) {
    for (i, skip) in sites {
        out[i] = skip(((out.len() - i) * 4) as u32);
    }
}

pub(super) fn guard(m: &Model, t: Test) -> bool {
    matches!(m.value(t.0), Value::And(..))
        && t.1 == Cmp::Eq
        && m.value(t.2) == Value::Variant(Width::Bool, 1)
}

fn chunk(m: &Model, tests: &[Test]) -> Option<(Region, Id, Size, u64)> {
    let &Test(x, Cmp::Eq, _) = tests.first()? else {
        return None;
    };
    let Value::Read(Version::Entry, region, index, Size::Byte) = m.value(x) else {
        return None;
    };
    let (base, start) = offset(m, index);
    let mut value = 0;
    let mut selected = None;
    for (k, &Test(a, op, b)) in tests.iter().take(8).enumerate() {
        let Value::Read(Version::Entry, source, next, Size::Byte) = m.value(a) else {
            break;
        };
        let Value::Num(n @ 0..=255) = m.value(b) else {
            break;
        };
        let (origin, at) = offset(m, next);
        if op != Cmp::Eq
            || region != source
            || base != origin
            || start.checked_add(k as u64) != Some(at)
        {
            break;
        }
        value |= n << (k * 8);
        let size = match k + 1 {
            2 => Size::Half,
            4 => Size::Word,
            8 => Size::Double,
            _ => continue,
        };
        selected = Some((region, index, size, value));
    }
    selected
}

impl Selection {
    pub(super) fn match_tests(
        &mut self,
        m: &Model,
        mut id: Id,
        out: &mut Vec<Insn<usize>>,
    ) -> Result<(Vec<Site>, Id), String> {
        let mut tests = Vec::new();
        while let Value::And(t, tail) = m.value(id) {
            tests.push(t);
            id = tail;
        }
        let mut sites: Vec<Site> = Vec::new();
        let mut i = 0;
        while i < tests.len() {
            if let Some((region, index, size, value)) =
                self.pack.then(|| chunk(m, &tests[i..])).flatten()
            {
                let index = self.compute(m, index, out)?;
                let loaded = self.emit(
                    Key::Indexed(region, index, size),
                    |d| Insn::Load(d, region.0, index, size),
                    out,
                )?;
                let literal = self.constant(value, out)?;
                out.push(Insn::Cmp(loaded, literal));
                sites.push((out.len(), Insn::Bne));
                out.push(Insn::Bne(0));
                i += size.bytes() as usize;
            } else {
                sites.push(self.conditional(m, tests[i].invert(), out)?);
                i += 1;
            }
        }
        Ok((sites, id))
    }
}
