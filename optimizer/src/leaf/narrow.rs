use super::{constant, ineligible, shrink, simple, Ins, State};

#[derive(Clone, Copy)]
struct Form {
    source: usize,
    written: usize,
    bits: u32,
    inner: u64,
    outer: u64,
}

impl Form {
    fn fresh(source: usize, written: usize) -> Self {
        Self {
            source,
            written,
            bits: 64,
            inner: 0,
            outer: 0,
        }
    }

    fn add(mut self, term: u64) -> Self {
        self.outer = self.outer.wrapping_add(term);
        self
    }

    fn mask(mut self, width: u32) -> Option<Self> {
        if width == 0 || width > self.bits {
            return None;
        }
        self.inner = self.inner.wrapping_add(self.outer) & (u64::MAX >> (64 - width));
        self.bits = width;
        self.outer = 0;
        Some(self)
    }

    fn word(self, dest: u128) -> Option<Vec<Ins>> {
        let source = self.source as u128;
        if let Some(word) = self.mask(32) {
            return Some(vec![immediate(dest, source, word.inner as i32)?]);
        }
        if !matches!(self.bits, 8 | 16) {
            return None;
        }
        let half = 1u64 << (self.bits - 1);
        let before = (self.inner as i64 - half as i64) as i32;
        let after = self.outer.wrapping_add(half) as i32;
        let mut out = Vec::with_capacity(3);
        if before != 0 {
            out.push(immediate(dest, source, before)?);
        }
        out.push(op(
            "Sxt",
            dest,
            if before == 0 { source } else { dest },
            self.bits.into(),
        ));
        if after != 0 {
            out.push(immediate(dest, dest, after)?);
        }
        Some(out)
    }
}

fn op(name: &str, d: u128, n: u128, k: u128) -> Ins {
    Ins {
        op: name.into(),
        a: vec![d, n, k],
        to: None,
        fixed: false,
        mark: false,
    }
}

fn immediate(d: u128, n: u128, delta: i32) -> Option<Ins> {
    match delta {
        0 => Some(op("Low", d, n, 32)),
        1..=4095 => Some(op("Addiw", d, n, delta as u128)),
        -4095..=-1 => Some(op("Subiw", d, n, (-delta) as u128)),
        _ => None,
    }
}

fn form(ins: &Ins, regs: &[Form; 16], known: &State) -> Option<Form> {
    let value = |i: usize| regs[ins.a[i] as usize];
    let get = |i: usize| known[ins.a[i] as usize];
    let imm = |i: usize| u64::try_from(ins.a[i]).ok();
    match ins.op.as_str() {
        "Mov" | "Low" => Some(value(1)),
        "Addi" => Some(value(1).add(imm(2)?)),
        "Subi" => Some(value(1).add(imm(2)?.wrapping_neg())),
        "Add" | "Addw" => match get(2) {
            Some(c) => Some(value(1).add(c)),
            None => Some(value(2).add(get(1)?)),
        },
        "Sub" => Some(value(1).add(get(2)?.wrapping_neg())),
        _ => None,
    }
}

fn literal(ins: &Ins, known: &State) -> Option<u64> {
    let get = |i: usize| known[ins.a[i] as usize];
    let shift = || u32::try_from(*ins.a.get(2)?).ok();
    match ins.op.as_str() {
        "Lsli" => get(1)?.checked_shl(shift()?),
        "Lsri" => get(1)?.checked_shr(shift()?),
        "Low" => {
            let width = shift().filter(|k| (1..=64).contains(k))?;
            Some(get(1)? & (u64::MAX >> (64 - width)))
        }
        "Addw" => Some(get(1)?.wrapping_add(get(2)?) & u32::MAX as u64),
        "Movwide" if ins.a[1] > 3 => None,
        _ => constant(ins, known),
    }
}

fn analyse(code: &[Ins], stored: Option<(usize, u32)>) -> Option<Form> {
    let mut known = [None; 16];
    let mut regs = std::array::from_fn(|r| Form::fresh(r, 0));
    let mut words = [None; 16];
    for (i, ins) in code.iter().enumerate() {
        let d = ins.a[0] as usize;
        let value = literal(ins, &known);
        let expr = form(ins, &regs, &known).filter(|_| value.is_none());
        let bits = match ins.op.as_str() {
            "Low" => Some(u32::try_from(ins.a[2]).ok()?),
            "Addw" => Some(32),
            _ => None,
        };
        words[d] = match (ins.op.as_str(), bits) {
            ("Mov", _) => words[ins.a[1] as usize],
            (_, Some(32)) => expr,
            _ => None,
        };
        regs[d] = expr
            .and_then(|v| match bits {
                Some(width) => v.mask(stored.map_or(width, |(_, size)| size.min(width))),
                None => Some(v),
            })
            .unwrap_or_else(|| Form::fresh(d, i + 1));
        known[d] = value;
    }
    match stored {
        Some((r, bits)) => regs[r].mask(bits),
        None => words[0],
    }
}

pub(crate) fn stored(code: &mut Vec<Ins>) -> bool {
    if code.iter().any(|ins| ins.to.is_some()) {
        return false;
    }
    let first = code.iter().rposition(|ins| ins.fixed).map_or(0, |i| i + 1);
    let body = &mut code[first..];
    if ineligible(body) {
        return false;
    }
    let flow = super::Flow::new(body, 0);
    let mut changed = false;
    for i in 1..body.len() {
        let store = &body[i];
        let size = match store.op.as_str() {
            "Store" if store.a[3] <= 2 => store.a[3],
            "Strb" => 0,
            _ => continue,
        };
        let prev = &body[i - 1];
        let (end, arg) = if prev.op == "Rev"
            && prev.a[0] == store.a[0]
            && prev.a[2] == size
            && flow.unused(i, prev.a[0])
            && !store.a[1..3].contains(&prev.a[0])
        {
            (i - 1, 1)
        } else {
            (i, 0)
        };
        let start = body[..end]
            .iter()
            .rposition(|ins| !simple(ins))
            .map_or(0, |j| j + 1)
            .max(end.saturating_sub(64));
        let r = body[end].a[arg] as usize;
        let Some(value) = analyse(&body[start..end], Some((r, 8 << size))) else {
            continue;
        };
        if value.inner == 0
            && value.source != r
            && !body[start + value.written..end]
                .iter()
                .any(|ins| ins.a[0] as usize == value.source)
        {
            body[end].a[arg] = value.source as u128;
            changed = true;
        }
    }
    if changed {
        let mut next = code.split_off(first);
        while shrink(&mut next, 0) {}
        code.append(&mut next);
    }
    changed
}

pub(crate) fn truncated(code: &mut Vec<Ins>) -> bool {
    if code.len() < 3 || code.last().unwrap().op != "Ret" || code.iter().any(|ins| ins.to.is_some())
    {
        return false;
    }
    let n = code.len() - 3;
    let def = &code[n];
    let low = &code[n + 1];
    if def.fixed
        || low.fixed
        || low.op != "Low"
        || low.a[0] != 0
        || low.a[2] != 32
        || !match def.op.as_str() {
            "Ldrb" => true,
            "Packed" => def.a[3] <= 2,
            "Rev" => def.a[2] <= 2,
            _ => false,
        }
        || def.a[0] != low.a[1]
    {
        return false;
    }
    code[n].a[0] = 0;
    code.remove(n + 1);
    true
}

pub(crate) fn narrow(code: &mut Vec<Ins>) -> bool {
    if !code.iter().any(|ins| ins.op == "Addw") || code.iter().any(|ins| ins.to.is_some()) {
        return false;
    }
    let first = code[..code.len() - 1]
        .iter()
        .rposition(|ins| ins.fixed || !simple(ins))
        .map_or(0, |i| i + 1);
    let body = &code[first..];
    if ineligible(body) || !body[..body.len() - 1].iter().all(simple) {
        return false;
    }
    let size = body.len();
    let Some(expr) = analyse(&body[..size - 1], None) else {
        return false;
    };
    let Some(words) = expr.word(0) else {
        return false;
    };
    let mut next = body[..expr.written].to_vec();
    next.extend(words);
    next.push(body[size - 1].clone());
    while shrink(&mut next, 0) {}
    if next.len() >= size {
        return false;
    }
    code.truncate(first);
    code.extend(next);
    true
}

pub(crate) fn signed_load(code: &mut Vec<Ins>, span: crate::ReadSpan) -> bool {
    if span.base >= 8 || !matches!(span.bytes, 1 | 2) || code.iter().any(|ins| ins.to.is_some()) {
        return false;
    }
    let first = code.iter().position(|ins| !ins.mark).unwrap_or(code.len());
    let body = &code[first..];
    if ineligible(body) {
        return false;
    }
    let flow = super::Flow::new(body, 0);
    let mut addresses = crate::access::Addresses::new(span);
    for (i, pair) in body.windows(2).enumerate() {
        let (load, extend) = (&pair[0], &pair[1]);
        if extend.op == "Sxt"
            && extend.a[2] == (8 * span.bytes) as u128
            && match load.op.as_str() {
                "Ldrb" => span.bytes == 1,
                "Packed" => span.bytes == 2 && load.a[3] == 1,
                _ => false,
            }
            && load.a[0] == extend.a[1]
            && (load.a[0] == extend.a[0] || flow.unused(i + 1, load.a[0]))
            && addresses.permits(load.a[1], Some(load.a[2]), 0, span.bytes)
        {
            let a = vec![extend.a[0], load.a[1], load.a[2], span.bytes as u128 - 1];
            code[first + i].op = "SignedLoad".into();
            code[first + i].a = a;
            code.remove(first + i + 1);
            return true;
        }
        addresses.step(load);
    }
    false
}
