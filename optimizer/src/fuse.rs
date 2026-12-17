use super::{leaders, live, squeeze, temp, Ins};

enum Tree {
    Leaf(usize, bool),
    Not(Box<Tree>, usize),
    And(Box<Tree>, Box<Tree>, usize),
}

impl Tree {
    fn start(&self) -> usize {
        match self {
            Tree::Leaf(at, _) => *at,
            Tree::Not(inner, _) => inner.start(),
            Tree::And(left, _, _) => left.start(),
        }
    }

    fn plain(&self) -> bool {
        matches!(self, Tree::Leaf(..))
    }

    fn splits(&self) -> bool {
        match self {
            Tree::Leaf(..) => false,
            Tree::Not(inner, _) => inner.splits(),
            Tree::And(..) => true,
        }
    }
}

fn free(ins: &Ins) -> bool {
    !ins.fixed && !ins.mark
}

fn value(code: &[Ins], lead: &[bool], end: usize, reg: u128) -> Option<Tree> {
    let last = code.get(end)?;
    if !free(last) || !temp(reg) || last.a.first() != Some(&reg) {
        return None;
    }
    if last.op == "CsetLo" {
        return Some(Tree::Leaf(end, false));
    }
    if last.op != "CsetEq" {
        return None;
    }
    if end >= 3 {
        let cmp = &code[end - 1];
        let lit = &code[end - 2];
        let straight = !lead[end - 2..=end].contains(&true);
        if straight && free(cmp) && free(lit) && cmp.op == "Cmp" && lit.op == "Movz" && lit.a[0] != reg && temp(lit.a[0]) && cmp.a == [reg, lit.a[0]] {
            if lit.a[1] == 0 {
                if let Some(inner) = value(code, lead, end - 3, reg) {
                    return Some(Tree::Not(Box::new(inner), end));
                }
            }
            if lit.a[1] == 2 && end >= 5 && !lead[end - 3] {
                let sum = &code[end - 3];
                if free(sum) && sum.op == "Add" && sum.a[0] == reg && sum.a[1] == reg && sum.a[2] != reg {
                    if let Some(right) = value(code, lead, end - 4, sum.a[2]) {
                        let from = right.start();
                        let first = (0..from).rev().take_while(|&i| !lead[i + 1]).find(|&i| code[i].defs().contains(&reg));
                        if let Some(left) = first.and_then(|i| value(code, lead, i, reg)) {
                            let quiet = code[first? + 1..end - 3].iter().all(|ins| !ins.uses().contains(&reg));
                            if quiet {
                                return Some(Tree::And(Box::new(left), Box::new(right), end));
                            }
                        }
                    }
                }
            }
        }
    }
    Some(Tree::Leaf(end, true))
}

fn jump(equal: bool, sense: bool, to: usize) -> Ins {
    let op = match (equal, sense) {
        (true, true) => "Beq",
        (true, false) => "Bne",
        (false, true) => "Blo",
        (false, false) => "Bhs",
    };
    Ins { op: op.into(), a: vec![], to: Some(to), fixed: false, mark: false }
}

fn emit(tree: &Tree, sense: bool, to: usize, skip: usize, code: &mut [Ins], gone: &mut [bool]) {
    match tree {
        Tree::Leaf(at, equal) => code[*at] = jump(*equal, sense, to),
        Tree::Not(inner, end) => {
            gone[end - 2..=*end].fill(true);
            emit(inner, !sense, to, skip, code, gone);
        }
        Tree::And(left, right, end) => {
            gone[end - 3..=*end].fill(true);
            if sense {
                emit(left, false, skip, skip, code, gone);
                emit(right, true, to, skip, code, gone);
            } else {
                emit(left, false, to, skip, code, gone);
                emit(right, false, to, skip, code, gone);
            }
        }
    }
}

pub(super) fn flagged(code: &[Ins]) -> Vec<bool> {
    let reads = |ins: &Ins| free(ins) && matches!(ins.op.as_str(), "Beq" | "Bne" | "Blo" | "Bhs" | "CsetEq" | "CsetLo" | "Csel" | "Csinc" | "Cmpsel");
    let mut before = vec![false; code.len() + 1];
    let mut after = vec![false; code.len()];
    loop {
        let mut moved = false;
        for (i, ins) in code.iter().enumerate().rev() {
            let mut next = ins.to.is_some_and(|t| before[t]);
            if !matches!(ins.op.as_str(), "Branch" | "Ret") {
                next |= before[i + 1];
            }
            let now = reads(ins) || (next && !(free(ins) && ins.op == "Cmp"));
            moved |= now != before[i] || next != after[i];
            before[i] = now;
            after[i] = next;
        }
        if !moved {
            return after;
        }
    }
}

pub(super) fn fuse(code: &mut Vec<Ins>, split: bool) -> bool {
    let lead = leaders(code);
    let alive = live(code);
    let flags = flagged(code);
    let mut gone = vec![false; code.len()];
    let mut low = 0;
    for i in 1..code.len().saturating_sub(1) {
        let exit = code[i].clone();
        let Some(to) = exit.to else { continue };
        if !free(&exit) || exit.op != "Cbz" || lead[i] || flags[i] {
            continue;
        }
        let Some(tree) = value(code, &lead, i - 1, exit.a[0]) else { continue };
        let start = tree.start();
        if tree.plain() || (!split && tree.splits()) || start < low || lead[start + 1..=i].contains(&true) {
            continue;
        }
        let mut written = 0u8;
        let sound = code[start..i].iter().all(|ins| {
            let defs = ins.defs();
            written |= defs.iter().filter(|r| temp(**r)).fold(0, |m, r| m | 1 << (r - 10));
            free(ins) && defs.iter().all(|r| temp(*r)) && (ins.op == "Cmp" || ins.pure() && defs.len() == 1)
        });
        if !sound || alive[i] & written != 0 {
            continue;
        }
        emit(&tree, false, to, i + 1, code, &mut gone);
        gone[i] = true;
        low = i + 1;
    }
    squeeze(code, &gone)
}

#[cfg(test)]
mod tests {
    use super::super::{read, render};
    use super::fuse;

    fn run(text: &str) -> Option<String> {
        let mut code = read(&text.split("; ").map(str::to_owned).collect::<Vec<_>>()).unwrap();
        fuse(&mut code, true).then(|| render(&code, false).join("; "))
    }

    #[test]
    fn conjunction_of_negations_becomes_two_branches() {
        let got = run("Mov 10 1; Mov 11 0; Cmp 10 11; CsetLo 10; Movz 11 0; Cmp 10 11; CsetEq 10; Mov 11 1; Mov 12 3; Cmp 11 12; CsetLo 11; Movz 12 0; Cmp 11 12; CsetEq 11; Add 10 10 11; Movz 11 2; Cmp 10 11; CsetEq 10; Cbz 10 12; Movz 6 1; Ret; Movz 6 0; Ret");
        assert_eq!(got.as_deref(), Some("Mov 10 1; Mov 11 0; Cmp 10 11; Blo 28; Mov 11 1; Mov 12 3; Cmp 11 12; Blo 12; Movz 6 1; Ret; Movz 6 0; Ret"));
    }

    #[test]
    fn disjunction_skips_to_the_taken_side() {
        let got = run("Cmp 0 1; CsetLo 10; Movz 11 0; Cmp 10 11; CsetEq 10; Cmp 2 3; CsetLo 11; Movz 12 0; Cmp 11 12; CsetEq 11; Add 10 10 11; Movz 11 2; Cmp 10 11; CsetEq 10; Movz 11 0; Cmp 10 11; CsetEq 10; Cbz 10 12; Movz 6 1; Ret; Movz 6 0; Ret");
        assert_eq!(got.as_deref(), Some("Cmp 0 1; Blo 12; Cmp 2 3; Bhs 12; Movz 6 1; Ret; Movz 6 0; Ret"));
    }

    #[test]
    fn equality_uses_the_equal_branch() {
        let got = run("Cmp 0 1; CsetEq 10; Movz 11 0; Cmp 10 11; CsetEq 10; Cbz 10 12; Movz 6 1; Ret; Movz 6 0; Ret");
        assert_eq!(got.as_deref(), Some("Cmp 0 1; Ext (Bcond 0 12); Movz 6 1; Ret; Movz 6 0; Ret"));
    }

    #[test]
    fn a_live_temporary_or_a_store_blocks_the_rewrite() {
        assert_eq!(run("Cmp 0 1; CsetLo 10; Movz 11 0; Cmp 10 11; CsetEq 10; Cbz 10 12; Mov 6 11; Ret; Movz 6 0; Ret"), None);
        assert_eq!(run("Cmp 0 1; CsetLo 10; Cmp 2 3; Strq 2 0 1; CsetLo 11; Add 10 10 11; Movz 11 2; Cmp 10 11; CsetEq 10; Cbz 10 12; Movz 6 1; Ret; Movz 6 0; Ret"), None);
        assert_eq!(run("Cmp 0 1; CsetLo 10; Cbz 10 12; Movz 6 1; Ret; Movz 6 0; Ret"), None);
    }
}
