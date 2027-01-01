use super::{window, window_declaration, Scalar, Unit, Window};
use crate::arm::{Insn, Reg};
use std::collections::BTreeSet;

pub(in crate::flow) struct Through {
    pub entry: usize,
    pub call: usize,
    pub leave: usize,
    pub split: usize,
    pub other: usize,
    pub span: usize,
    pub room: u64,
    pub resumes: BTreeSet<usize>,
    epilogue: usize,
}

pub(in crate::flow) fn through() -> Option<&'static Through> {
    window()?.through.as_ref()
}

impl Through {
    fn new(bytes: &[u8], plan: &str) -> Result<Self, String> {
        let positions = plan
            .split(',')
            .map(str::parse::<usize>)
            .collect::<Result<Vec<_>, _>>();
        let [entry, leave, split, other] = positions
            .ok()
            .and_then(|xs| <[usize; 4]>::try_from(xs).ok())
            .filter(|xs| xs.iter().all(|x| *x < 1 << 20 && *x % 4 == 0))
            .ok_or("expected the caller entry, exit, helper split and helper address")?;
        if bytes.len() > 512 || bytes.len() % 4 != 0 || leave >= split || split >= bytes.len() {
            return Err("expected two complete bodies and a caller epilogue".into());
        }
        let end = other + (bytes.len() - split);
        let span = end.max(entry + split);
        if span >= 1 << 20 || !(end <= entry || entry + split <= other) {
            return Err("expected disjoint linked bodies within a single megabyte".into());
        }
        let mut call = None;
        let mut epilogue = 0;
        let mut resumes = BTreeSet::new();
        for (i, word) in bytes.chunks_exact(4).enumerate() {
            let word = u32::from_le_bytes(word.try_into().unwrap());
            let at = 4 * i;
            if word >> 26 == 37 {
                let delta = ((word << 6).cast_signed() >> 4) as i64;
                if at >= leave
                    || call.replace(at).is_some()
                    || (entry + at) as i64 + delta != other as i64
                {
                    return Err("expected a single direct call to the selected helper".into());
                }
            } else if word == Insn::Ret.encode() {
                if at >= split {
                    resumes.insert(at);
                } else if at >= leave && epilogue == 0 {
                    epilogue = at + 4;
                } else {
                    return Err("expected one caller epilogue".into());
                }
            }
        }
        let call = call.ok_or("missing the selected call")?;
        if epilogue == 0 || resumes.is_empty() {
            return Err("both functions must return".into());
        }
        if epilogue < leave + 8 {
            return Err("expected a stack restore before return".into());
        }
        let restore = u32::from_le_bytes(bytes[epilogue - 8..epilogue - 4].try_into().unwrap());
        let room = u64::from(restore >> 10 & 4095);
        if restore & 0xffc003ff != 0x910003ff || room == 0 || room % 16 != 0 {
            return Err("expected a positive aligned stack restore before return".into());
        }
        Ok(Self {
            entry,
            leave,
            split,
            other,
            span,
            room,
            call,
            resumes,
            epilogue,
        })
    }

    pub fn address(&self, at: usize) -> usize {
        if at >= self.split {
            self.other + (at - self.split)
        } else {
            self.entry + at
        }
    }

    pub fn step(&self, at: usize) -> Option<(Insn, Scalar)> {
        if at == self.call {
            let jump = self.split - at;
            return Some((Insn::Jump(jump as u32), Scalar::Jump(jump as i64)));
        }
        if self.resumes.contains(&at) {
            let back = at - (self.call + 4);
            return Some((Insn::Back(back as u32), Scalar::Jump(-(back as i64))));
        }
        if at == self.leave {
            return Some((Insn::Ret, Scalar::Ret));
        }
        if (self.leave..self.epilogue).contains(&at) {
            return Some((Insn::Word(0xd4200000), Scalar::Break));
        }
        None
    }

    pub fn physical(&self, at: usize, word: u32) -> Option<Insn> {
        if at == self.call || (self.leave..self.epilogue).contains(&at) {
            Some(Insn::Raw(word))
        } else {
            self.resumes.contains(&at).then_some(Insn::Ret)
        }
    }

    pub fn branch(&self, from: usize, to: usize) -> bool {
        if from == self.call || self.resumes.contains(&from) {
            true
        } else if from < self.split {
            to < self.split && !(self.leave < to && to < self.epilogue)
        } else {
            to >= self.split
        }
    }
}

pub fn call_window(src: &str, bytes: Vec<u8>, plan: &str, saved: &str) -> Result<Unit, String> {
    let f = window_declaration(src)?;
    let clobbers = saved
        .split(',')
        .map(str::parse::<Reg>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "expected a list of saved registers")?;
    if !clobbers.iter().all(|x| (19..=30).contains(x))
        || clobbers.windows(2).any(|p| p[0] >= p[1])
        || clobbers.last() != Some(&30)
    {
        return Err("expected sorted saves from x19 through x30 including the link".into());
    }
    let through = Some(Through::new(&bytes, plan)?);
    let slots = f.signature.slots();
    let inputs = (0..slots as Reg).map(Some).collect();
    let outputs = (0..=f.others.len() as Reg).collect();
    super::check_window(
        src,
        bytes,
        Window {
            inputs,
            outputs,
            clobbers,
            through,
            decision: None,
        },
        false,
    )
}
