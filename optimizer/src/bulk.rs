use super::{sep_within_on, temp, Hints, Ins};

pub(crate) fn plain(op: &str, a: &[u128]) -> Ins {
    Ins {
        op: op.into(),
        a: a.to_vec(),
        to: None,
        fixed: false,
        mark: false,
    }
}

pub(crate) fn jump(op: &str, to: usize) -> Ins {
    Ins {
        to: Some(to),
        ..plain(op, &[])
    }
}

fn scratch(code: &[Ins], keep: u16) -> impl Iterator<Item = u128> {
    let used = code.iter().fold(keep, |m, i| {
        i.uses()
            .into_iter()
            .chain(i.defs())
            .fold(m, |m, r| m | (1 << r))
    });
    (10u128..16).filter(move |n| used & (1 << n) == 0)
}

fn fill(code: &[Ins], head: usize, tail: usize, hints: &Hints) -> Option<Vec<Ins>> {
    let keep = hints.leaf.as_ref()?.keep;
    let test = &code[head];
    if test.op != "Cmp"
        || code[head + 1].op != "Bhs"
        || code[head + 1].to != Some(tail + 1)
        || code[tail].op != "Branch"
    {
        return None;
    }
    let (index, count) = (test.a[0], test.a[1]);
    let store = &code[tail - 2];
    let step = &code[tail - 1];
    if store.op != "Strb" || step.op != "Addi" || step.a != [index, index, 1] {
        return None;
    }
    let (value, dst, write) = (store.a[0], store.a[1], store.a[2]);
    if hints.writable_bytes & (1 << dst) == 0
        || [value, count, dst].contains(&index)
        || code[..head].iter().any(|ins| ins.defs().contains(&dst))
    {
        return None;
    }
    let body = &code[head + 2..tail - 2];
    let (offsets, literal) = match body {
        [init, rest @ ..] if init.op == "Movz" => (rest, Some(init)),
        [rest @ .., init] if init.op == "Movz" => (rest, Some(init)),
        _ => (body, None),
    };
    if let Some(init) = literal {
        if init.a[0] != value
            || !temp(value)
            || keep & (1 << value) != 0
            || [count, dst, write].contains(&value)
            || offsets.iter().any(|ins| ins.uses().contains(&value))
            || code[tail + 1..]
                .iter()
                .any(|ins| ins.uses().contains(&value))
        {
            return None;
        }
    }
    match offsets {
        [] if write == index => {}
        [add] if add.op == "Add" && add.a[0] == write => {
            if !temp(write)
                || keep & (1 << write) != 0
                || [index, count, value, dst].contains(&write)
                || code[tail + 1..]
                    .iter()
                    .any(|ins| ins.uses().contains(&write))
            {
                return None;
            }
            let base = match (add.a[1], add.a[2]) {
                (r, s) if r == index => s,
                (r, s) if s == index => r,
                _ => return None,
            };
            if base == index || base == write {
                return None;
            }
        }
        _ => return None,
    }
    let mut free = scratch(code, keep);
    let (stride, left) = (free.next()?, free.next()?);
    let mut output = code[..head].to_vec();
    let input = if let Some(init) = literal {
        let byte = init.a[1] & 255;
        output.push(plain("Movz", &[value, byte]));
        value
    } else {
        let tmp = free.next()?;
        output.push(plain("Low", &[tmp, value, 8]));
        tmp
    };
    let packed = if literal.is_some_and(|init| init.a[1] & 255 == 0) {
        input
    } else {
        let dst = if literal.is_some() {
            free.next()?
        } else {
            input
        };
        output.push(plain("ByteOnes", &[stride]));
        output.push(plain("Mul", &[dst, input, stride]));
        dst
    };
    output.push(plain("Movz", &[stride, 8]));
    let start = output.len();
    output.push(test.clone());
    output.push(jump("Bhs", 0));
    output.extend_from_slice(offsets);
    output.push(plain("Sub", &[left, count, index]));
    output.push(plain("Cmp", &[left, stride]));
    let small = output.len();
    output.push(jump("Blo", 0));
    output.push(plain("Store", &[packed, dst, write, 3]));
    output.push(plain("Addi", &[index, index, 8]));
    output.push(jump("Branch", start));
    output[small].to = Some(output.len());
    output.extend_from_slice(&code[tail - 2..tail]);
    output.push(jump("Branch", start));
    output[start + 1].to = Some(output.len());
    output.extend_from_slice(&code[tail + 1..]);
    Some(output)
}

fn forward<const N: usize>(
    output: &mut Vec<Ins>,
    body: &[Ins],
    chunk: [Ins; N],
    scratch: [u128; 2],
    width: u128,
) -> Option<()> {
    let [test, _, offsets @ .., load, store, step] = body else { return None };
    let (index, count) = (test.a[0], test.a[1]);
    let [stride, left] = scratch;
    let start = output.len();
    output.push(test.clone());
    output.push(jump("Bhs", 0));
    output.extend_from_slice(offsets);
    output.push(plain("Movz", &[stride, width]));
    output.push(plain("Sub", &[left, count, index]));
    output.push(plain("Cmp", &[left, stride]));
    let split = output.len();
    output.push(jump("Blo", 0));
    output.extend(chunk);
    output.push(plain("Addi", &[index, index, width]));
    output.push(jump("Branch", start));
    output[split].to = Some(output.len());
    output.extend([load.clone(), store.clone(), step.clone()]);
    output.push(jump("Branch", start));
    output[start + 1].to = Some(output.len());
    Some(())
}

fn copy(code: &[Ins], head: usize, tail: usize, hints: &Hints, size: u128, wide: bool) -> Option<Vec<Ins>> {
    let keep = hints.leaf.as_ref()?.keep;
    let width = if wide { 2 } else { 1 << size };
    let (loads, stores) = if wide { ("Ldrq", "Strq") } else { ("Ldrb", "Strb") };
    let (shared, writable) = if wide {
        (hints.shared_words, hints.writable_words)
    } else {
        (hints.shared_copy, hints.writable_bytes)
    };
    let test = &code[head];
    if test.op != "Cmp"
        || code[head + 1].op != "Bhs"
        || code[head + 1].to != Some(tail + 1)
        || code[tail].op != "Branch"
    {
        return None;
    }
    let (index, count) = (test.a[0], test.a[1]);
    let load = &code[tail - 3];
    let store = &code[tail - 2];
    let step = &code[tail - 1];
    if load.op != loads || store.op != stores || step.op != "Addi" || step.a != [index, index, 1] {
        return None;
    }
    let (value, src, read) = (load.a[0], load.a[1], load.a[2]);
    let (dst, write) = (store.a[1], store.a[2]);
    let fixed = [index, count, src, dst];
    if shared & (1 << src) == 0
        || writable & (1 << dst) == 0
        || store.a[0] != value
        || !temp(value)
        || keep & (1 << value) != 0
        || fixed.contains(&value)
        || write == value
        || src == dst
        || fixed[1..].contains(&index)
    {
        return None;
    }
    let offsets = &code[head + 2..tail - 3];
    if offsets.iter().any(|ins| ins.op != "Add") {
        return None;
    }
    let mut derived = vec![index];
    for op in offsets {
        let d = op.a[0];
        if !temp(d)
            || keep & (1 << d) != 0
            || fixed.contains(&d)
            || derived.contains(&d)
            || ![read, write].contains(&d)
        {
            return None;
        }
        let base = match (op.a[1], op.a[2]) {
            (r, s) if s == index => r,
            (r, s) if r == index => s,
            _ => return None,
        };
        if base == index || base == value || offsets.iter().any(|t| t.a[0] == base) {
            return None;
        }
        derived.push(d);
    }
    if !derived.contains(&read)
        || !derived.contains(&write)
        || code[..head]
            .iter()
            .any(|ins| ins.defs().into_iter().any(|r| r == src || r == dst))
        || code[tail + 1..].iter().any(|ins| {
            ins.uses()
                .into_iter()
                .any(|r| r == value || derived[1..].contains(&r))
        })
    {
        return None;
    }
    let mut free = scratch(code, keep);
    let (stride, left) = (free.next()?, free.next()?);
    let mut output = code[..head].to_vec();
    if wide {
        let chunk = [
            plain("Elem", &[stride, src, read]),
            plain("Pair", &[value, left, stride]),
            plain("Elem", &[stride, dst, write]),
            plain("Pairs", &[value, left, stride]),
        ];
        forward(&mut output, &code[head..tail], chunk, [stride, left], width)?;
    } else {
        let chunk = [plain("Packed", &[value, src, read, size]), plain("Store", &[value, dst, write, size])];
        forward(&mut output, &code[head..tail], chunk, [stride, left], width)?;
    }
    output.extend_from_slice(&code[tail + 1..]);
    Some(output)
}

fn within(code: &[Ins], hints: &Hints, backward: (usize, usize), ascending: (usize, usize)) -> Option<Vec<Ins>> {
    let keep = hints.leaf.as_ref()?.keep;
    let (head, tail) = backward;
    let (next, last) = ascending;
    let [test, split, init] = &code[..head] else { return None };
    let [bottom, check, finished, down, reverse @ ..] = &code[head..tail] else { return None };
    let [start] = code.get(tail + 1..next)? else { return None };
    let [compare, done, advance @ .., up] = &code[next..last] else { return None };
    let output = &code[last + 1..];
    if test.op != "Cmp" || split.op != "Bhs" || split.to != Some(tail + 1)
        || init.op != "Mov" || bottom.op != "Movz" || check.op != "Cmp"
        || finished.op != "Bhs" || finished.to != Some(last + 1) || down.op != "Subi"
        || start.op != "Movz" || compare.op != "Cmp" || done.op != "Bhs" || done.to != finished.to
        || up.op != "Addi" || code[tail].op != "Branch" || code[last].op != "Branch"
        || output.is_empty() || output.iter().any(|i| i.to.is_some())
    {
        return None;
    }
    let (from, to) = (test.a[0], test.a[1]);
    let (right, limit) = (init.a[0], init.a[1]);
    let left = start.a[0];
    let zero = bottom.a[0];
    if bottom.a[1] != 0 || check.a != [zero, right] || down.a != [right, right, 1]
        || start.a[1] != 0 || compare.a != [left, limit] || up.a != [left, left, 1]
    {
        return None;
    }
    let base = reverse.get(2)?.a.get(1).copied()?;
    let fixed = [from, to, right, left, limit, base];
    if fixed.iter().enumerate().any(|(i, r)| fixed[..i].contains(r))
        || hints.writable_bytes & (1 << base) == 0
    {
        return None;
    }
    let vacant = |r: u128| {
        temp(r) && !fixed.contains(&r) && keep & (1 << r) == 0
            && !output.iter().any(|op| op.uses().contains(&r))
    };
    if !vacant(zero) {
        return None;
    }
    let transfer = |ops: &[Ins], index| {
        let [a, b, load, store] = ops else { return None };
        if a.op != "Add" || b.op != "Add" || load.op != "Ldrb" || store.op != "Strb" {
            return None;
        }
        let (value, read, write) = (load.a[0], load.a[2], store.a[2]);
        if load.a[1] != base || store.a[..2] != [value, base] || read == write || write == value
            || ![read, write, value].into_iter().all(vacant)
        {
            return None;
        }
        let address = |op: &Ins, d, offset| {
            op.a[0] == d && (op.a[1..] == [offset, index] || op.a[1..] == [index, offset])
        };
        if !(address(a, read, from) && address(b, write, to)
            || address(b, read, from) && address(a, write, to))
        {
            return None;
        }
        Some([plain("Packed", &[value, base, read, 3]), plain("Store", &[value, base, write, 3])])
    };
    let from_end = transfer(reverse, right)?;
    let from_start = transfer(advance, left)?;
    let mut free = scratch(code, keep);
    let (stride, remaining) = (free.next()?, free.next()?);
    let exit = head + 2;
    let mut out = code[..=exit].to_vec();
    out.push(plain("Movz", &[stride, 8]));
    out.push(plain("Cmp", &[right, stride]));
    let small = out.len();
    out.push(jump("Blo", 0));
    out.push(plain("Subi", &[right, right, 8]));
    out.extend_from_slice(&reverse[..2]);
    out.extend(from_end);
    out.push(jump("Branch", head));
    out[small].to = Some(out.len());
    out.extend_from_slice(&code[exit + 1..=tail]);
    out[1].to = Some(out.len());
    out.push(start.clone());
    forward(&mut out, &code[next..last], from_start, [stride, remaining], 8)?;
    out[exit].to = Some(out.len());
    out.extend_from_slice(output);
    Some(out)
}

pub(super) fn lower(code: &mut Vec<Ins>, hints: &Hints) -> bool {
    expand(code, hints, false)
}

pub(super) fn copies(code: &mut Vec<Ins>, hints: &Hints) -> bool {
    expand(code, hints, true)
}

fn expand(code: &mut Vec<Ins>, hints: &Hints, only_copies: bool) -> bool {
    if hints.writable_bytes == 0 && hints.writable_words == 0 || code.len() > 64 {
        return false;
    }
    if code.iter().any(|ins| ins.fixed || ins.uses().into_iter().chain(ins.defs()).any(|r| r >= 16)) {
        return false;
    }
    let mut edges = code.iter().enumerate().filter_map(|(i, ins)| ins.to.filter(|&t| t <= i).map(|t| (t, i)));
    let Some((head, tail)) = edges.next() else {
        return false;
    };
    if let Some(second) = edges.next() {
        if only_copies && !sep_within_on() {
            return false;
        }
        let Some(proposal) = within(code, hints, (head, tail), second) else {
            return false;
        };
        *code = proposal;
        return true;
    }
    let span = tail - head;
    if !(4..=7).contains(&span)
        || tail + 1 >= code.len()
        || code.iter().filter(|op| op.to.is_some()).count() != 2
    {
        return false;
    }
    let proposal = if hints.shared_copy != 0 && span >= 5 && code[tail - 3].op == "Ldrb" {
        copy(code, head, tail, hints, 3, false)
    } else if hints.shared_words != 0 && span >= 5 && code[tail - 3].op == "Ldrq" {
        copy(code, head, tail, hints, 3, true)
    } else if only_copies {
        None
    } else {
        fill(code, head, tail, hints)
    };
    let Some(proposal) = proposal else {
        return false;
    };
    *code = proposal;
    true
}
