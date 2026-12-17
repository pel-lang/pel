use super::{shape, squeeze, Ins};

pub(super) fn omit(code: &mut Vec<Ins>) -> bool {
    let n = code.len();
    if n < 9 {
        return false;
    }
    let tail = n - 4;
    let expected = |i: usize, op: &str, a: &[u128]| code[i].op == op && code[i].a == a;
    if !expected(0, "Subsp", &[96])
        || !expected(1, "Strx", &[29, 0])
        || !expected(2, "Strx", &[30, 8])
        || !expected(3, "Adr", &[29])
        || code[3].to != Some(n)
        || !expected(tail, "Ldrx", &[29, 0])
        || !expected(tail + 1, "Ldrx", &[30, 8])
        || !expected(tail + 2, "Addsp", &[96])
        || !expected(tail + 3, "Ret", &[])
        || code[tail - 1].op != "Mov"
        || code[tail - 1].a.first() != Some(&0)
    {
        return false;
    }
    for (i, ins) in code.iter().enumerate().take(tail).skip(4) {
        let Some((defs, uses, _)) = shape(&ins.op) else {
            return false;
        };
        if ins.fixed && !ins.mark
            || matches!(ins.op.as_str(), "Ret" | "Fad" | "Fml" | "Fmd" | "Fmx")
            || ins.to.is_some_and(|target| target <= i || target >= tail)
            || defs.iter().chain(uses).any(|&p| ins.a[p] >= 16)
        {
            return false;
        }
    }
    let mut gone = vec![false; n];
    gone[..4].fill(true);
    gone[tail..n - 1].fill(true);
    squeeze(code, &gone)
}

pub(super) fn return_value(code: &mut Vec<Ins>) {
    let Some(last) = code.len().checked_sub(2) else {
        return;
    };
    if code[last + 1].op != "Ret"
        || code[last].op != "Mov"
        || code[last].fixed
        || code[last].a[0] != 0
    {
        return;
    }
    let source = code[last].a[1];
    let mut gone = vec![false; code.len()];
    if source != 0 {
        if last == 0 || source >= 16 || code.iter().any(|ins| ins.to == Some(last)) {
            return;
        }
        let prev = &mut code[last - 1];
        if prev.fixed
            || prev.a.first() != Some(&source)
            || !matches!(
                prev.op.as_str(),
                "Mov"
                    | "Movz"
                    | "Movwide"
                    | "Movnot"
                    | "Low"
                    | "Udiv"
                    | "Lsr8"
                    | "Lsri"
                    | "Lsli"
                    | "Add"
                    | "Addi"
                    | "Sub"
                    | "Subi"
                    | "Mul"
                    | "Andx"
                    | "Orr"
                    | "Eor"
                    | "Rev"
                    | "Packed"
                    | "Madd"
                    | "Csel" | "Csinc"
                    | "CsetEq"
                    | "CsetLo"
            )
        {
            return;
        }
        prev.a[0] = 0;
        gone[last - 1] = prev.op == "Mov" && prev.a[1] == 0;
    }
    gone[last] = true;
    squeeze(code, &gone);
}

pub(super) fn forward_result(code: &mut Vec<Ins>) {
    if !code.first().is_some_and(|i| i.op == "Subsp") || !code.last().is_some_and(|i| i.op == "Ret")
    {
        return;
    }
    let Some(last) = code
        .iter()
        .rposition(|i| !matches!(i.op.as_str(), "Ldrx" | "Addsp" | "Ret"))
    else {
        return;
    };
    if code[last].fixed || code[last].op != "Mov" || code[last].a[0] != 0 || code[last].a[1] >= 16 {
        return;
    }
    let leader = super::leaders(code);
    let mut gone = vec![false; code.len()];
    let mut source = code[last].a[1];
    for pc in (0..last).rev() {
        let op = &code[pc];
        if leader[pc + 1] || op.fixed || op.op != "Mov" || op.a[0] != source || op.a[1] >= 16 {
            break;
        }
        source = op.a[1];
        gone[pc] = true;
    }
    gone[last] = source == 0;
    code[last].a[1] = source;
    squeeze(code, &gone);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{read, render};

    fn rewrite(lines: &[&str]) -> Vec<String> {
        let mut code = read(&lines.iter().map(|x| x.to_string()).collect::<Vec<_>>()).unwrap();
        return_value(&mut code);
        render(&code, false)
    }

    #[test]
    fn shorten_live_result_copies_without_crossing_another_entry() {
        let test = |ops: &[&str]| {
            let mut code = read(&ops.iter().map(|x| x.to_string()).collect::<Vec<_>>()).unwrap();
            forward_result(&mut code);
            render(&code, false)
        };
        assert_eq!(
            test(&[
                "Subsp 96",
                "Blr 29",
                "Mov 2 0",
                "Mov 1 2",
                "Mov 0 1",
                "Ldrx 30 0",
                "Addsp 96",
                "Ret"
            ]),
            ["Subsp 96", "Blr 29", "Ldrx 30 0", "Addsp 96", "Ret"]
        );
        let ops = ["Subsp 96", "Bhs 8", "Mov 4 0", "Mov 0 4", "Addsp 96", "Ret"];
        assert_eq!(test(&ops), ops);
        let ops = ["Subsp 96", "Mov 19 0", "Mov 0 19", "Addsp 96", "Ret"];
        assert_eq!(test(&ops), ops);
        let ops = [
            "Subsp 96", "Mov 5 0", "Mov 4 1", "Mov 0 5", "Addsp 96", "Ret",
        ];
        assert_eq!(test(&ops), ops);
    }

    #[test]
    fn coalesce_return_values() {
        assert_eq!(rewrite(&["Mov 3 0", "Mov 0 3", "Ret"]), ["Ret"]);
        assert_eq!(rewrite(&["Mov 0 0", "Ret"]), ["Ret"]);
        assert_eq!(
            rewrite(&["Udiv 2 0 1", "Mov 0 2", "Ret"]),
            ["Udiv 0 0 1", "Ret"]
        );
        assert_eq!(
            rewrite(&["Movz 1 17", "Mov 0 1", "Ret"]),
            ["Movz 0 17", "Ret"]
        );
        for ops in [
            ["Bhs 8", "Movz 1 3", "Mov 0 1", "Ret"],
            ["Movz 1 2", "Movz 2 3", "Mov 0 1", "Ret"],
            ["Movz 1 2", "Ldrb 1 2 3", "Mov 0 1", "Ret"],
        ] {
            assert_eq!(rewrite(&ops), ops);
        }
    }
}
