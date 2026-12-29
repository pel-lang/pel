use super::{BTreeMap, End, Flow, Insn, Reg, Segment};

fn literal_word(code: &[Insn], d: Reg) -> Option<u64> {
    let [Insn::Movz(r, low), more @ ..] = code else {
        return None;
    };
    if *r != d {
        return None;
    }
    let mut value = u64::from(*low);
    for &op in more {
        let Insn::Movk(r, lane, part) = op else {
            return None;
        };
        if r != d {
            return None;
        }
        let shift = 16 * lane;
        value = value & !(65535u64 << shift) | u64::from(part) << shift;
    }
    Some(value)
}

fn forwarded(first: &[Insn], next: &[Insn]) -> Option<Vec<Insn>> {
    let [before @ .., Insn::Beq(_)] = first else {
        return None;
    };
    if let [prefix @ .., jump @ (Insn::Blo(_) | Insn::Bhs(_))] = next {
        let [loads @ .., Insn::Cmp(..) | Insn::Cmpi(..)] = prefix else {
            return None;
        };
        let ready = loads.iter().all(|op| {
            matches!(
                op,
                Insn::Movz(..) | Insn::Movk(..) | Insn::Fill(..) | Insn::Movn(..)
            )
        });
        return (ready && before.ends_with(prefix)).then(|| vec![*jump]);
    }
    let [loads @ .., Insn::Cmp(_, d)] = before else {
        return None;
    };
    let end = next
        .iter()
        .position(|op| matches!(op, Insn::Cmp(_, r) if r == d))?;
    if !matches!(
        &next[end..],
        [_, Insn::Beq(_)] | [_, Insn::Beq(_), Insn::Jump(_)]
    ) {
        return None;
    }
    let old = literal_word(loads, *d)?;
    let new = literal_word(&next[..end], *d)?;
    let mut code = Vec::new();
    for lane in 0..4 {
        let word = |n: u64| (n >> (16 * lane)) as u16;
        if word(old) != word(new) {
            code.push(Insn::Movk(*d, lane, word(new)));
        }
    }
    if code.len() >= end {
        return None;
    }
    code.extend_from_slice(&next[end..]);
    Some(code)
}

impl Flow {
    pub(super) fn forward_comparisons(
        &self,
        placed: &[usize],
        segments: &mut BTreeMap<usize, Segment>,
    ) {
        for pair in placed.windows(2).rev() {
            let (k, next) = (pair[0], pair[1]);
            let End::Branch(_, hit, miss) = self.blocks[k].end else {
                continue;
            };
            if miss != next
                || !self.dispatch_exits.contains(&hit)
                || self.blocks[next].entries != [k]
                || !self.blocks[next].items.is_empty()
                || !self.blocks[next].params.is_empty()
                || segments[&k].chain.is_some()
                || segments[&next].chain.is_some()
            {
                continue;
            }
            if let Some(code) = forwarded(&segments[&k].code, &segments[&next].code) {
                segments.get_mut(&k).expect("comparison").following = Some(next);
                segments.get_mut(&next).expect("continuation").code = code;
            }
        }
    }
}
