use super::{inline, pages, Block, End, Goal};
use crate::arm::{input, Insn, Reg, CELLS, FRAME, HALVES};
use crate::model::{Signature, DIRECT, INPUTS, PARAMETERS};
use crate::parse::Function;
use std::collections::BTreeMap;

const INCOMING: Reg = HALVES - PARAMETERS as Reg;
const ADMIN: Reg = 3;

pub(super) fn argument(slot: usize) -> Reg {
    if slot < INPUTS {
        input(slot)
    } else {
        FRAME + (slot - INPUTS) as Reg
    }
}

fn wrapper_words(inputs: usize, count: usize) -> usize {
    usize::from(ADMIN) + inputs + count
}

pub struct FrameWords {
    pub inputs: usize,
    pub locals: usize,
    pub page_wrapper: Option<usize>,
}

impl FrameWords {
    fn of(f: &Function) -> Self {
        let inputs = f.signature.slots();
        let page_wrapper = pages::first(f).map(|_| wrapper_words(inputs, f.pages.len()));
        Self {
            inputs,
            locals: 2 * f.locals.len(),
            page_wrapper,
        }
    }

    pub fn limit(&self) -> usize {
        if self.locals == 0 {
            INPUTS
        } else {
            DIRECT
        }
    }

    pub fn extended(&self) -> bool {
        self.inputs + self.locals > self.limit()
    }
}

pub fn proof_frames(mut f: Function, system: &str) -> Result<BTreeMap<String, FrameWords>, String> {
    let (_, target) = Goal::Image.for_system(system)?.split();
    pages::target(&f, true, target)?;
    inline::expand(&mut f)?;
    let all = f.helpers.iter().chain([&f]);
    Ok(all
        .map(|part| (part.name.clone(), FrameWords::of(part)))
        .collect())
}

pub(super) fn policy(f: &Function, executable: bool) -> Result<(), String> {
    let all = f.helpers.iter().chain([f]);
    for part in all.filter(|part| FrameWords::of(part).extended()) {
        let line = part.line;
        if !executable {
            return Err(format!(
                "line {line}: extended call frames have no machine-code proof yet"
            ));
        }
        if part.team.is_some() || part.system.is_some() {
            return Err(format!(
                "line {line}: extended call frames require an ordinary Pel function"
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Default)]
pub(super) struct Frame {
    pub(super) inputs: Reg,
    first: usize,
    count: Reg,
    outgoing: Reg,
}

impl Frame {
    pub(super) fn bind(function: &Function, signature: &mut Signature) -> Self {
        let first = signature.slots();
        for page in &function.pages {
            page.bind(signature);
        }
        Self {
            inputs: function.signature.slots() as Reg,
            first,
            count: function.pages.len() as Reg,
            outgoing: 0,
        }
    }

    pub(super) fn plan(&mut self, blocks: &[Block]) -> Result<(), String> {
        let largest = blocks
            .iter()
            .filter_map(|b| match &b.end {
                End::Call(_, args, _) => Some(args.len()),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        if largest > PARAMETERS {
            return Err("call arguments exceed the parameter limit".into());
        }
        self.outgoing = largest.saturating_sub(INPUTS) as Reg;
        if self.words() > CELLS {
            return Err("call and resource storage exceed the space for stack slots".into());
        }
        Ok(())
    }

    fn end(self) -> usize {
        self.first + usize::from(self.count)
    }

    pub(super) fn wrapped(self) -> bool {
        self.count > 0
    }

    fn area(self) -> Reg {
        if self.wrapped() {
            wrapper_words(self.inputs.into(), self.count.into()) as Reg
        } else {
            0
        }
    }

    pub(super) fn words(self) -> Reg {
        let local = self
            .first
            .saturating_sub(usize::from(self.inputs).max(DIRECT));
        self.outgoing + self.area() + local.div_ceil(2) as Reg
    }

    pub(super) fn mapping(self, index: usize) -> Reg {
        FRAME + ADMIN + self.inputs + index as Reg
    }

    pub(super) fn input(self, slot: usize) -> Reg {
        if (self.first..self.end()).contains(&slot) {
            self.outgoing + self.mapping(slot - self.first)
        } else if (usize::from(self.inputs).max(DIRECT)..self.first).contains(&slot) {
            FRAME + self.outgoing + self.area() + ((self.first - slot - 1) / 2) as Reg
        } else if (INPUTS..usize::from(self.inputs)).contains(&slot) {
            INCOMING + (slot - INPUTS) as Reg
        } else {
            input(slot)
        }
    }

    pub(super) fn resolve(self, ops: &mut [Insn], bytes: u16, wrapper: bool) -> Result<(), String> {
        for op in ops {
            let slot = match op {
                Insn::Recall(_, r) => r,
                Insn::Stash(r, _) if *r >= INCOMING => {
                    return Err("cannot overwrite an incoming argument".into());
                }
                Insn::Stash(r, _) => r,
                _ => continue,
            };
            if *slot >= INCOMING {
                let index = *slot - INCOMING;
                let offset = bytes / 8 + index;
                if usize::from(index) + INPUTS >= usize::from(self.inputs) || offset >= 4096 {
                    return Err("incoming argument outside stack addressing range".into());
                }
                *slot = FRAME + offset;
            } else if wrapper && *slot >= FRAME {
                *slot += self.outgoing;
            }
        }
        Ok(())
    }
}
