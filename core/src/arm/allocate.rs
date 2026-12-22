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
            | Self::Mov(d, _)
            | Self::Add(d, _, _)
            | Self::Sub(d, _, _)
            | Self::Subi(d, _, _)
            | Self::Addi(d, _, _)
            | Self::Ldrb(d, _, _) => Some(d),
            _ => None,
        }
    }
}

impl Insn<usize> {
    fn inputs(self) -> Vec<usize> {
        use Insn::*;
        match self {
            Mov(_, n) | Subi(_, n, _) | Addi(_, n, _) => vec![n],
            Add(_, n, m) | Sub(_, n, m) | Ldrb(_, n, m) | Cmp(n, m) => vec![n, m],
            Strb(t, n, m) => vec![t, n, m],
            Ret => vec![0],
            Back(_) | Repeat(_) => (0..=8).collect(),
            Movz(..) | Beq(_) | Jump(_) | Bhs(_) | Blo(_) | Bne(_) => vec![],
        }
    }
    fn color(self, reg: &[Reg]) -> Insn {
        use Insn::*;
        match self {
            Movz(d, v) => Movz(reg[d], v),
            Mov(d, n) => Mov(reg[d], reg[n]),
            Add(d, n, m) => Add(reg[d], reg[n], reg[m]),
            Sub(d, n, m) => Sub(reg[d], reg[n], reg[m]),
            Subi(d, n, k) => Subi(reg[d], reg[n], k),
            Addi(d, n, k) => Addi(reg[d], reg[n], k),
            Ldrb(t, n, m) => Ldrb(reg[t], reg[n], reg[m]),
            Strb(t, n, m) => Strb(reg[t], reg[n], reg[m]),
            Cmp(n, m) => Cmp(reg[n], reg[m]),
            Bhs(k) => Bhs(k),
            Blo(k) => Blo(k),
            Bne(k) => Bne(k),
            Ret => Ret,
            Back(k) => Back(k),
            Beq(k) => Beq(k),
            Jump(k) => Jump(k),
            Repeat(k) => Repeat(k),
        }
    }
}

pub(super) fn assign(code: Vec<Insn<usize>>, loop_slots: usize) -> Result<Vec<Insn>, String> {
    use Insn::*;
    let mut live = vec![BTreeSet::new(); code.len() + 1];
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
        if let Some(d) = op.destination().filter(|&d| d >= 16) {
            let mut busy = [false; 16];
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
        let op = op.color(&reg);
        if !matches!(op,Mov(d,n) if d==n) {
            out.push((i, op));
        }
    }
    Ok(out
        .into_iter()
        .map(|(i, op)| {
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
