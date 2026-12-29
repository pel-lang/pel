use super::{Insn, Reg};
use std::collections::BTreeSet;

impl<R: Copy> Insn<R> {
    fn target(self) -> Option<usize> {
        match self {
            Self::Bhs(k) | Self::Blo(k) | Self::Bne(k) | Self::Beq(k) | Self::Jump(k) => {
                Some((k / 4) as usize)
            }
            _ => None,
        }
    }
    fn destination(self) -> Option<R> {
        match self {
            Self::Movz(d, _)
            | Self::Adr(d, _)
            | Self::Table(d, ..)
            | Self::Movk(d, _, _)
            | Self::Movn(d, _)
            | Self::Mov(d, _)
            | Self::Add(d, _, _)
            | Self::Mul(d, _, _)
            | Self::Sub(d, _, _)
            | Self::Subi(d, _, _)
            | Self::Addi(d, _, _)
            | Self::Load(d, _, _, _)
            | Self::Fetch(d, _, _, _)
            | Self::Near(d, _)
            | Self::Recall(d, _) => Some(d),
            _ => None,
        }
    }
}

impl Insn<usize> {
    fn inputs(self) -> Vec<usize> {
        use Insn::*;
        match self {
            Movk(n, _, _) | Mov(_, n) | Subi(_, n, _) | Addi(_, n, _) => vec![n],
            Field(_, n, _, _) => vec![n],
            Add(_, n, m)
            | Mul(_, n, m)
            | Sub(_, n, m)
            | Div(_, n, m)
            | And(_, n, m)
            | Or(_, n, m)
            | Xor(_, n, m)
            | Lslv(_, n, m)
            | Lsrv(_, n, m)
            | Load(_, n, m, _)
            | Fetch(_, n, m, _)
            | OrelseSame(n, m)
            | Pick(_, n, m)
            | Select(_, n, m, ..)
            | Hop(_, n, m, _)
            | High(_, n, m)
            | Choose(_, n, m, ..)
            | Cmn(n, m)
            | Slide(_, n, m)
            | Share(_, n, m)
            | Cmp(n, m) => vec![n, m],
            Spin(_, n, _)
            | Cmpi(n, _)
            | Empty(n, _)
            | Filled(n, _)
            | Masked(_, _, n, _)
            | Stash(_, n)
            | Reverse(_, n)
            | Mirror(_, n)
            | Zeros(_, n)
            | Not(_, n)
            | Spread(_, n, ..)
            | Carry(_, n)
            | Orelse(n, _)
            | Leap(n)
            | Cmni(n, _) => {
                vec![n]
            }
            Store(t, n, m, _) | Place(t, n, m, _) | StoreTwo(t, n, m, _) => vec![t, n, m],
            Take(_, n, ..) | LoadTwo(_, _, n, _) => vec![n],
            Give(t, n, ..) => vec![t, n],
            Spot(_, n, m) | Along(_, n, m, _) | Blend(_, _, n, m, ..) => vec![n, m],
            Call(_) | Again(_) => (0..8).collect(),
            Ret => vec![0],
            RepeatNe(_) => vec![],
            Back(_) | Repeat(_) | RepeatHs(_) => (0..=8).collect(),
            LoadPair(_, _, b) => vec![b],
            StorePair(t, u, b) => vec![t, u, b],
            Movz(..) | Movn(..) | Adr(..) | Table(..) | Base(..) | Hole | Raw(_) | Plain(_)
            | Outer(_) | Beq(_) | Jump(_) | Bhs(_) | Blo(_) | Bne(_) | Bge(_) | Blt(_)
            | Recall(..) | Fill(..) | Lanes(_) | Vector(_) | Trap(_) | Stop | Word(_)
            | Lower(_) | Raise(_) | Near(..) => vec![],
        }
    }
    pub(super) fn color(self, reg: &[Reg]) -> Insn {
        use Insn::*;
        match self {
            Movz(d, v) => Movz(reg[d], v),
            Adr(d, off) => Adr(reg[d], off),
            Table(d, k, off) => Table(reg[d], k, off),
            Movk(d, lane, v) => Movk(reg[d], lane, v),
            Movn(d, v) => Movn(reg[d], v),
            Stash(d, n) => Stash(d, reg[n]),
            Recall(d, n) => Recall(reg[d], n),
            Lower(n) => Lower(n),
            Raise(n) => Raise(n),
            Near(d, n) => Near(reg[d], n),
            Mov(d, n) => Mov(reg[d], reg[n]),
            Add(d, n, m) => Add(reg[d], reg[n], reg[m]),
            Mul(d, n, m) => Mul(reg[d], reg[n], reg[m]),
            Div(d, n, m) => Div(reg[d], reg[n], reg[m]),
            And(d, n, m) => And(reg[d], reg[n], reg[m]),
            Or(d, n, m) => Or(reg[d], reg[n], reg[m]),
            Xor(d, n, m) => Xor(reg[d], reg[n], reg[m]),
            Lslv(d, n, m) => Lslv(reg[d], reg[n], reg[m]),
            Lsrv(d, n, m) => Lsrv(reg[d], reg[n], reg[m]),
            Field(d, n, r, s) => Field(reg[d], reg[n], r, s),
            Sub(d, n, m) => Sub(reg[d], reg[n], reg[m]),
            Subi(d, n, k) => Subi(reg[d], reg[n], k),
            Addi(d, n, k) => Addi(reg[d], reg[n], k),
            Load(t, n, m, size) => Load(reg[t], reg[n], reg[m], size),
            Store(t, n, m, size) => Store(reg[t], reg[n], reg[m], size),
            Fetch(t, n, m, size) => Fetch(reg[t], reg[n], reg[m], size),
            Place(t, n, m, size) => Place(reg[t], reg[n], reg[m], size),
            Spot(d, n, m) => Spot(reg[d], reg[n], reg[m]),
            LoadTwo(t, u, b, k) => LoadTwo(reg[t], reg[u], reg[b], k),
            StoreTwo(t, u, b, k) => StoreTwo(reg[t], reg[u], reg[b], k),
            Take(t, n, k, size) => Take(reg[t], reg[n], k, size),
            Give(t, n, k, size) => Give(reg[t], reg[n], k, size),
            LoadPair(t, u, b) => LoadPair(reg[t], reg[u], reg[b]),
            StorePair(t, u, b) => StorePair(reg[t], reg[u], reg[b]),
            RepeatHs(k) => RepeatHs(k),
            RepeatNe(k) => RepeatNe(k),
            Cmp(n, m) => Cmp(reg[n], reg[m]),
            Cmpi(n, i) => Cmpi(reg[n], i),
            Bhs(k) => Bhs(k),
            Blo(k) => Blo(k),
            Bne(k) => Bne(k),
            Reverse(d, n) => Reverse(reg[d], reg[n]),
            Mirror(d, n) => Mirror(reg[d], reg[n]),
            Zeros(d, n) => Zeros(reg[d], reg[n]),
            Blend(op, d, n, m, right, k) => Blend(op, reg[d], reg[n], reg[m], right, k),
            Not(d, n) => Not(reg[d], reg[n]),
            Spread(d, n, r, s) => Spread(reg[d], reg[n], r, s),
            Slide(d, n, m) => Slide(reg[d], reg[n], reg[m]),
            Share(d, n, m) => Share(reg[d], reg[n], reg[m]),
            Bge(k) => Bge(k),
            Blt(k) => Blt(k),
            Cmn(n, m) => Cmn(reg[n], reg[m]),
            Carry(d, n) => Carry(reg[d], reg[n]),
            Lanes(op) => Lanes(op),
            Vector(op) => Vector(op),
            Along(d, n, m, k) => Along(reg[d], reg[n], reg[m], k),
            Fill(d, v) => Fill(reg[d], v),
            Empty(n, k) => Empty(reg[n], k),
            Filled(n, k) => Filled(reg[n], k),
            Masked(op, d, n, v) => Masked(op, reg[d], reg[n], v),
            Pick(d, n, m) => Pick(reg[d], reg[n], reg[m]),
            High(d, n, m) => High(reg[d], reg[n], reg[m]),
            Spin(d, n, by) => Spin(reg[d], reg[n], by),
            Select(d, n, m, c, next) => Select(reg[d], reg[n], reg[m], c, next),
            Base(d, k) => Base(reg[d], k),
            Hop(d, n, m, s) => Hop(reg[d], reg[n], reg[m], s),
            Leap(n) => Leap(reg[n]),
            Hole => Hole,
            Raw(word) => Raw(word),
            Plain(word) => Plain(word),
            Outer(k) => Outer(k),
            Trap(n) => Trap(n),
            Stop => Stop,
            Word(n) => Word(n),
            Cmni(n, i) => Cmni(reg[n], i),
            Choose(d, n, m, high, minus) => Choose(reg[d], reg[n], reg[m], high, minus),
            Orelse(n, i) => Orelse(reg[n], i),
            OrelseSame(n, m) => OrelseSame(reg[n], reg[m]),
            Ret => Ret,
            Back(k) => Back(k),
            Beq(k) => Beq(k),
            Jump(k) => Jump(k),
            Call(k) => Call(k),
            Again(k) => Again(k),
            Repeat(k) => Repeat(k),
        }
    }
}

pub(super) fn parallel_moves(out: &mut Vec<Insn<usize>>, mut moves: Vec<(usize, usize)>) {
    while !moves.is_empty() {
        if let Some(index) = moves
            .iter()
            .position(|&(dst, _)| !moves.iter().any(|&(_, source)| source == dst))
        {
            let (dst, src) = moves.swap_remove(index);
            out.push(Insn::Mov(dst, src));
        } else {
            let reg = moves[0].0;
            let temp = 16 + out.len();
            out.push(Insn::Mov(temp, reg));
            for (_, src) in &mut moves {
                if *src == reg {
                    *src = temp;
                }
            }
        }
    }
}

pub(super) fn assign(
    code: Vec<Insn<usize>>,
    tail: bool,
    following: usize,
    loop_slots: usize,
) -> Result<Vec<Insn>, String> {
    use Insn::*;
    if code
        .iter()
        .any(|op| matches!(op, LoadPair(..) | StorePair(..) | RepeatHs(_)))
    {
        return Err("block schedules require assigned registers".into());
    }
    let mut forbidden = vec![0u16; 16 + code.len()];
    let mut live = vec![BTreeSet::new(); code.len() + 2];
    let mut saves = vec![None; code.len()];
    if tail {
        live[code.len()].extend(0..8);
        live[code.len() + 1].extend(0..8);
    }
    for i in (0..code.len()).rev() {
        let op = code[i];
        let mut uses = if matches!(op, Ret | Back(_) | Jump(_)) {
            BTreeSet::new()
        } else {
            live[i + 1].clone()
        };
        if let Some(k) = op.target() {
            uses.extend(&live[i + k]);
        }
        if let Some(d) = op.destination() {
            uses.remove(&d);
            if d < 16 {
                for &v in &live[i + 1] {
                    if v >= 16 {
                        forbidden[v] |= 1 << d;
                    }
                }
            }
        }
        if let Call(start) = op {
            let mut kept = live[i + 1].iter().copied().filter(|&v| v != 8);
            let saved = kept.next();
            if saved.is_some_and(|k| k >= 8) || kept.next().is_some() {
                return Err(
                    "the call needs more than one live word besides its return address".into(),
                );
            }
            saves[start as usize] = saved;
            uses.remove(&8);
        }
        if let Some(k) = saves[i] {
            uses.insert(k);
        }
        uses.extend(op.inputs());
        live[i] = uses;
    }
    let mut reg: Vec<Reg> = (0..16).collect();
    reg.resize(16 + code.len(), Reg::MAX);
    let mut labels = Vec::with_capacity(code.len());
    let mut out = Vec::with_capacity(code.len());
    for (i, op) in code.iter().copied().enumerate() {
        labels.push(out.len());
        if let Some(k) = saves[i] {
            out.push((i, Mov(17, k as Reg)));
        }
        if let Some(d) = op.destination().filter(|&d| d >= 16) {
            let mut busy: [bool; 16] = std::array::from_fn(|i| forbidden[d] & (1 << i) != 0);
            if loop_slots > 0 {
                busy[..8 + loop_slots].fill(true);
            }
            for &v in &live[i + 1] {
                if v != d {
                    *busy
                        .get_mut(reg[v] as usize)
                        .ok_or("unassigned live value")? = true;
                }
            }
            if let Some(&Mov(target, source)) = code.get(i + 1) {
                if source == d && (8..8 + loop_slots).contains(&target) && !live[i + 2].contains(&d)
                {
                    reg[d] = target as Reg;
                }
            }
            if reg[d] == Reg::MAX {
                reg[d] = busy
                    .iter()
                    .position(|&b| !b)
                    .ok_or("register pressure exceeds the leaf ABI")?
                    as Reg;
            }
        }
        if let Call(start) = op {
            let saved = saves[start as usize];
            out.push((i, Mov(16, 30)));
            out.push((i, Call(0)));
            out.push((i, Mov(30, 16)));
            if live[i + 1].contains(&8) {
                out.push((i, Mov(8, 0)));
            }
            if let Some(k) = saved {
                out.push((i, Mov(k as Reg, 17)));
            }
            continue;
        }
        let op = op.color(&reg);
        if !matches!(op,Mov(d,n) if d==n) {
            out.push((i, op));
        }
    }
    labels.push(out.len());
    let end = out.len() + following;
    labels.push(end);
    Ok(out
        .into_iter()
        .enumerate()
        .map(|(pos, (i, op))| {
            if matches!(op, Call(_)) {
                return Call(((end - pos) * 4) as u32);
            }
            if let Repeat(_) = op {
                return Repeat(((labels[i] - labels[loop_slots + 1]) * 4) as u32);
            }
            if let Back(_) = op {
                return Back(((labels[i] - labels[1]) * 4) as u32);
            }
            let Some(k) = op.target() else { return op };
            let off = ((labels[i + k] - labels[i]) * 4) as u32;
            match op {
                Bhs(_) => Bhs(off),
                Blo(_) => Blo(off),
                Bne(_) => Bne(off),
                Beq(_) => Beq(off),
                Jump(_) => Jump(off),
                _ => unreachable!(),
            }
        })
        .collect())
}
