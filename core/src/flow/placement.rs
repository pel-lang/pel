use super::{data::Data, emit, Part};
use crate::arm::Insn;
use std::collections::BTreeMap;

pub(super) fn extent(parts: &[Part], root: usize) -> Result<Vec<u8>, String> {
    let mut first = root;
    let mut pending = vec![root];
    let mut seen = vec![false; parts.len()];
    while let Some(index) = pending.pop() {
        if std::mem::replace(&mut seen[index], true) {
            continue;
        }
        first = first.min(index);
        let part = &parts[index];
        for (i, op) in part.list().enumerate() {
            if let Insn::Call(distance) = op {
                let target = part.code.base + 4 * i + distance as usize;
                let at = parts[..index]
                    .iter()
                    .position(|p| p.code.base == target && p.code.own > 0);
                pending.push(at.ok_or("a retained call has no later helper")?);
            }
        }
    }
    let span = parts[first..=root].iter().rev().flat_map(Part::list);
    Ok(crate::arm::bytes(&span.collect::<Vec<_>>()))
}

pub(super) struct Request {
    ordinary: Vec<u8>,
    actual: Vec<u8>,
}

impl Request {
    pub(super) fn new(src: &str, actual: Vec<u8>) -> Result<Self, String> {
        if actual.is_empty() || !actual.len().is_multiple_of(4) || actual.len() > emit::CODE {
            return Err("expected whole instructions in the retained image".into());
        }
        let crate::Route::Graph(unit) = crate::route(src, super::Goal::Image)? else {
            return Err("expected a retained call in the ordinary image".into());
        };
        Ok(Self {
            ordinary: unit.image,
            actual,
        })
    }

    pub(super) fn arrange(&self, data: &mut Data, parts: &mut [Part]) -> Result<(), String> {
        if parts.len() < 2
            || !data.entry.is_empty()
            || !data.blocks.is_empty()
            || parts
                .iter()
                .any(|p| p.code.own == 0 || !p.code.flat.is_empty())
            || data.image(parts) != self.ordinary
        {
            return Err("expected the ordinary caller and its retained helpers".into());
        }
        let actual = &self.actual;
        let positions: BTreeMap<_, _> = parts
            .iter()
            .enumerate()
            .map(|(i, p)| (p.code.base, i))
            .collect();
        let mut bases = vec![None; parts.len()];
        let last = parts.len() - 1;
        bases[last] = Some(0usize);
        for (index, part) in parts.iter_mut().enumerate().rev() {
            let from = bases[index].ok_or("a helper has no retained call")?;
            if from + part.code.own > actual.len() {
                return Err(format!(
                    "'{}' extends outside the selected image",
                    part.law.name
                ));
            }
            for &k in &part.code.placed {
                let segment = part.code.segments.get_mut(&k).unwrap();
                for (i, op) in segment.code.iter_mut().enumerate() {
                    let offset = segment.offset + 4 * i;
                    let at = from + offset;
                    let word = u32::from_le_bytes(actual[at..at + 4].try_into().unwrap());
                    if let Insn::Call(distance) = *op {
                        let target = part.code.base + offset + distance as usize;
                        let callee = *positions.get(&target).ok_or("unknown retained helper")?;
                        if callee >= index || word >> 25 != 0x4a {
                            return Err(format!("expected a forward call at byte {at}"));
                        }
                        let delta = (word & 0x1ff_ffff) * 4;
                        let to = at + delta as usize;
                        if bases[callee].replace(to).is_some_and(|old| old != to) {
                            return Err("calls to one helper have different targets".into());
                        }
                        *op = Insn::Call(delta);
                    }
                    if op.encode() != word {
                        return Err(format!(
                            "linked bytes differ for '{}' at byte {offset}",
                            part.law.name
                        ));
                    }
                }
            }
            part.code.base = from;
            part.code.size = actual.len();
        }
        let mut order = (0..parts.len()).collect::<Vec<_>>();
        order.sort_by_key(|&i| parts[i].code.base);
        let mut end = 0;
        for &index in &order {
            let code = &parts[index].code;
            let gap = actual
                .get(end..code.base)
                .ok_or("overlapping retained helpers")?;
            if !gap.is_empty() {
                data.gaps.insert(index, gap.to_vec());
            }
            end = code.base + code.own;
        }
        if end != actual.len() {
            return Err("unexpected instructions after the last retained helper".into());
        }
        data.order = order;
        data.code = end;
        if data.image(parts) != *actual {
            return Err("the placed code differs from the selected image".into());
        }
        Ok(())
    }
}
