use super::{sx, Sx};

struct Emit<'a> {
    text: &'a str,
    instructions: Vec<String>,
}

impl<'a> Emit<'a> {
    fn text(&self, n: &Sx) -> &'a str {
        &self.text[n.a..n.b]
    }

    fn number(&self, n: &Sx) -> Option<u16> {
        let s = self.text(n);
        s.bytes()
            .all(|c| c.is_ascii_digit())
            .then(|| s.parse().ok())?
    }

    fn register(&self, n: &Sx) -> Option<u16> {
        self.number(n).filter(|v| *v < 31)
    }

    fn emit(&mut self, operation: String) {
        self.instructions.push(operation);
    }

    fn value(&mut self, n: &Sx, k: u16) -> Option<()> {
        self.expression(n, k, false)
    }

    fn expression(&mut self, n: &Sx, k: u16, flag: bool) -> Option<()> {
        if k > 15 {
            return None;
        }
        let (head, args) = n.kids.split_first()?;
        let op = self.text(head);
        if matches!(op, "Not" | "And" | "Less" | "Equal") != flag {
            return None;
        }
        let j = k + 1;
        match (op, args) {
            ("Var", [x]) => self.emit(format!("Mov {k} {}", self.register(x)?)),
            ("Len", [x]) => self.emit(format!(
                "Mov {k} {}",
                1 + self.register(x).filter(|r| *r < 30)?
            )),
            ("Lit", [v]) => self.emit(format!("Movz {k} {}", self.number(v)?)),
            ("Read" | "Readq", [x, i]) => {
                self.value(i, k)?;
                let ins = if op == "Read" { "Ldrb" } else { "Ldrq" };
                self.emit(format!("{ins} {k} {} {k}", self.register(x)?));
            }
            ("Shr8", [a]) => {
                self.value(a, k)?;
                self.emit(format!("Lsr8 {k} {k}"));
            }
            ("Not", [a]) if j <= 15 => {
                self.flag(a, k)?;
                self.emit(format!("Movz {j} 0"));
                self.emit(format!("Cmp {k} {j}"));
                self.emit(format!("CsetEq {k}"));
            }
            ("And", [a, b]) => {
                self.flag(a, k)?;
                self.flag(b, j)?;
                self.emit(format!("Add {k} {k} {j}"));
                self.emit(format!("Movz {j} 2"));
                self.emit(format!("Cmp {k} {j}"));
                self.emit(format!("CsetEq {k}"));
            }
            (_, [a, b]) => {
                self.value(a, k)?;
                self.value(b, j)?;
                match op {
                    "Equal" | "Less" => {
                        self.emit(format!("Cmp {k} {j}"));
                        let ins = if op == "Less" { "CsetLo" } else { "CsetEq" };
                        self.emit(format!("{ins} {k}"));
                    }
                    "Fplus" | "Ftimes" => {
                        let op = if op == "Fplus" { "Fad" } else { "Fml" };
                        self.emit(format!("Fmd 0 {k}"));
                        self.emit(format!("Fmd 1 {j}"));
                        self.emit(format!("{op} 0 0 1"));
                        self.emit(format!("Fmx {k} 0"));
                    }
                    "Rem" if k + 2 <= 15 => {
                        let t = k + 2;
                        self.emit(format!("Udiv {t} {k} {j}"));
                        self.emit(format!("Mul {t} {t} {j}"));
                        self.emit(format!("Sub {k} {k} {t}"));
                    }
                    _ => {
                        let ins = match op {
                            "Plus" => "Add",
                            "Minus" => "Sub",
                            "Times" => "Mul",
                            "Quot" => "Udiv",
                            "Band" => "Andx",
                            "Bor" => "Orr",
                            "Bxor" => "Eor",
                            _ => return None,
                        };
                        self.emit(format!("{ins} {k} {k} {j}"));
                    }
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn flag(&mut self, n: &Sx, k: u16) -> Option<()> {
        self.expression(n, k, true)
    }

    fn call(&mut self, mut args: &Sx, dest: &Sx) -> Option<()> {
        let mut slots = [None; 8];
        while self.text(args) != "(\\j. 0)" {
            let [head, rest, index, register] = args.kids.as_slice() else {
                return None;
            };
            if self.text(head) != "UPDATE" {
                return None;
            }
            let slot = slots.get_mut(usize::from(self.number(index)?))?;
            slot.get_or_insert(self.register(register)?);
            args = rest;
        }
        for i in 0..10 {
            self.emit(format!("Mov {} {i}", i + 19));
        }
        for (i, slot) in slots.into_iter().enumerate() {
            let r = slot.unwrap_or(0);
            let src = if r < 10 { 19 + r } else { r };
            self.emit(format!("Mov {i} {src}"));
        }
        self.emit("Blr 29".into());
        self.emit("Mov 10 0".into());
        for i in 0..10 {
            self.emit(format!("Mov {i} {}", i + 19));
        }
        self.emit(format!("Mov {} 10", self.register(dest)?));
        Some(())
    }

    fn block(&mut self, n: &Sx) -> Option<()> {
        if self.text(n) == "Skip" {
            return Some(());
        }
        let (head, args) = n.kids.split_first()?;
        let op = self.text(head);
        match (op, args) {
            ("Run", [cmd]) => self.block(cmd)?,
            ("Seq" | "Then", [a, b]) => {
                self.block(a)?;
                self.block(b)?;
            }
            ("Assign", [v, e]) => {
                self.value(e, 10)?;
                self.emit(format!("Mov {} 10", self.register(v)?));
            }
            ("Write" | "Writeq", [v, i, e]) => {
                self.value(i, 10)?;
                self.value(e, 11)?;
                let ins = if op == "Write" { "Strb" } else { "Strq" };
                self.emit(format!("{ins} 11 {} 10", self.register(v)?));
            }
            ("Invoke", [_, regs, dest]) => self.call(regs, dest)?,
            ("Assert", [_]) => {}
            ("If" | "Choose", [cond, yes, no]) => {
                self.flag(cond, 10)?;
                let test = self.hole();
                self.block(yes)?;
                let skip = self.hole();
                self.instructions[test] = format!("Cbz 10 {}", self.distance(test));
                self.block(no)?;
                self.instructions[skip] = format!("Branch {}", self.distance(skip));
            }
            ("While" | "Loop", [cond, _, _, body]) => {
                let start = self.instructions.len();
                self.flag(cond, 10)?;
                let test = self.hole();
                self.block(body)?;
                self.emit(format!("Branch {}", self.distance(start).wrapping_neg()));
                self.instructions[test] = format!("Cbz 10 {}", self.distance(test));
            }
            ("BorrowShared" | "BorrowMut", [y, x, e, end, body]) => {
                let r = self.register(y).filter(|r| *r < 30)?;
                self.value(e, 10)?;
                self.value(end, 11)?;
                self.emit(format!("Add {r} {} 10", self.register(x)?));
                self.emit(format!("Mov {} 11", r + 1));
                self.block(body)?;
            }
            _ => return None,
        }
        Some(())
    }

    fn hole(&mut self) -> usize {
        let index = self.instructions.len();
        self.emit(String::new());
        index
    }

    fn distance(&self, start: usize) -> u64 {
        ((self.instructions.len() - start) as u64) * 4
    }

    fn entry(&mut self, term: &Sx, body: &Sx, expected: &str) -> Option<()> {
        let (op, fields) = term.kids.split_first()?;
        let (actual, result, frame) = match (self.text(op), fields) {
            ("func", [com, v]) => (com, v, None),
            ("pfunc", [prog, v]) => (prog, v, Some((0, None))),
            ("afunc", [seq, v, bytes]) => {
                let [cons, init, code] = seq.kids.as_slice() else {
                    return None;
                };
                let [sp, fb, offset] = init.kids.as_slice() else {
                    return None;
                };
                let [comp, prog] = code.kids.as_slice() else {
                    return None;
                };
                if self.text(cons) != "Cons"
                    || self.text(sp) != "Spadd"
                    || self.number(offset)? != 96
                    || self.text(comp) != "pcomp"
                {
                    return None;
                }
                (
                    prog,
                    v,
                    Some((self.number(bytes)?, Some(self.register(fb)?))),
                )
            }
            _ => return None,
        };
        if self.text(actual.kids.first().unwrap_or(actual)) != expected {
            return None;
        }
        let result = self.register(result)?;
        if let Some((extra, register)) = frame {
            let size = extra.checked_add(96)?;
            self.emit(format!("Subsp {size}"));
            for i in 0..12 {
                self.emit(format!("Strx {} {}", 19 + i, 8 * i));
            }
            let start = self.hole();
            if let Some(r) = register {
                self.emit(format!("Spadd {r} 96"));
            }
            self.block(body)?;
            self.instructions[start] = format!("Adr 29 {}", 64 + self.distance(start + 1));
            self.emit(format!("Mov 0 {result}"));
            for i in 0..12 {
                self.emit(format!("Ldrx {} {}", 19 + i, 8 * i));
            }
            self.emit(format!("Addsp {size}"));
        } else {
            self.block(body)?;
            self.emit(format!("Mov 0 {result}"));
        }
        self.emit("Ret".into());
        Some(())
    }
}

pub(crate) fn draft(code: &str, name: &str) -> Option<Vec<String>> {
    let base = format!("pel_{name}");
    let marker = format!("print {base}_marked;");
    let marked = code.lines().any(|l| l.trim() == marker);
    let kind = if marked { "marked" } else { "code" };
    let fact = if marked { "markedc" } else { "compiled" };
    let prefix = format!("evaluate {base}_{kind} {base}_{fact} = ");
    let mut rows = code
        .lines()
        .filter_map(|line| line.trim().strip_prefix(&prefix));
    let evaluation = rows.next()?;
    if rows.next().is_some() {
        return None;
    }
    let function = if evaluation.starts_with("func ") {
        "com"
    } else {
        "prog"
    };
    let command = format!("{base}_{}{function}", if marked { "m" } else { "" });
    let prefix = format!("define {command} ");
    let mut forms = code
        .split("\n\n")
        .filter_map(|s| s.trim().strip_prefix(&prefix));
    let (_, expression) = forms.next()?.split_once("=\n")?;
    if forms.next().is_some() {
        return None;
    }
    let expression = expression.strip_suffix(';')?;
    let text = format!("({evaluation}) {expression}");
    let mut i = 0;
    let entry = sx(&text, &mut i).ok()?;
    let cmd = sx(&text, &mut i).ok()?;
    if !text[i..].trim().is_empty() {
        return None;
    }
    let mut emit = Emit {
        text: &text,
        instructions: Vec::new(),
    };
    emit.entry(&entry, &cmd, &command)?;
    Some(emit.instructions)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaf(command: &str) -> String {
        format!("define pel_f_com (x:num) =\n  {command};\n\nevaluate pel_f_code pel_f_compiled = func (pel_f_com x) 1\n  [func_def, pel_f_com_def, back_diff, WORD_def];\n\nprint pel_f_code;")
    }

    #[test]
    fn nested_branches_and_back_edges_are_relative() {
        let text = leaf("(While (Less (Var 0) (Len 2)) inv variant (If (Equal (Read 2 (Var 0)) (Lit 0)) (Assign 1 (Lit 0)) (Write 2 (Var 0) (Var 1))))");
        let instructions = draft(&text, "f").unwrap();
        assert_eq!(instructions[4], "Cbz 10 56");
        assert_eq!(instructions[10], "Cbz 10 16");
        assert_eq!(instructions[13], "Branch 16");
        assert_eq!(instructions[17], format!("Branch {}", 68u64.wrapping_neg()));
        assert_eq!(instructions[18..], ["Mov 0 1", "Ret"]);
    }

    #[test]
    fn marked_statements_remain_visible_to_the_optimizer() {
        let original = leaf("(Seq (Assert P) (Assign 1 (Var 0)))");
        let marked = original
            .replace("pel_f_com ", "pel_f_mcom ")
            .replace("pel_f_compiled", "pel_f_markedc")
            .replace("pel_f_code", "pel_f_marked")
            .replace("(Assert P)", "(Assign 9 (Lit 64000))");
        let text = format!("{original}\n\n{marked}");
        assert_eq!(
            draft(&original, "f").unwrap(),
            ["Mov 10 0", "Mov 1 10", "Mov 0 1", "Ret"]
        );
        assert_eq!(
            draft(&text, "f").unwrap()[..2],
            ["Movz 10 64000", "Mov 9 10"]
        );
        assert!(draft(&text.replace("pel_f_mcom x", "unknown x"), "f").is_none());
    }

    #[test]
    fn frames_and_argument_registers_match_the_calling_convention() {
        let code = r"define pel_f_prog (x:num) =
  (Invoke P (UPDATE (UPDATE (UPDATE (\j. 0) 0 5) 1 10) 0 2) 4);

evaluate pel_f_code pel_f_compiled = afunc (Cons (Spadd 5 96) (pcomp (pel_f_prog x))) 4 64
  [afunc_def];

print pel_f_code;";
        let instructions = draft(code, "f").unwrap();
        assert_eq!(instructions.len(), 61);
        assert_eq!(instructions[..2], ["Subsp 160", "Strx 19 0"]);
        assert_eq!(
            instructions[12..16],
            ["Strx 30 88", "Adr 29 192", "Spadd 5 96", "Mov 19 0"]
        );
        assert_eq!(instructions[25..28], ["Mov 0 21", "Mov 1 10", "Mov 2 19"]);
        assert_eq!(instructions[33..35], ["Blr 29", "Mov 10 0"]);
        assert_eq!(instructions[45..48], ["Mov 4 10", "Mov 0 4", "Ldrx 19 0"]);
        assert_eq!(instructions[58..], ["Ldrx 30 88", "Addsp 160", "Ret"]);
        for broken in [
            code.replace("0 5", "8 5"),
            code.replace(" 96)", " 88)"),
            code.replace("\\j. 0", "\\j. 1"),
            code.replace(" (pcomp", " (unknown"),
        ] {
            assert!(draft(&broken, "f").is_none());
        }
    }

    #[test]
    fn unsupported_commands_and_ambiguous_theories_fall_back() {
        for cmd in ["", "(Seq Skip)", "Unsupported", "Skip Extra", "(Read 2 (Var 0))",
                    "(Assign 1 (Lit 65536))", "(Assign 1 (Read 31 (Lit 0)))", "(If (Var 0) Skip Skip)",
                    "(Assign 1 (Less (Var 2) (Lit 0)))", "(Assign 1 (Unknown (Lit 3)))",
                    "(Assign 0 (Plus (Lit 1) (Plus (Lit 1) (Plus (Lit 1) (Plus (Lit 1) (Rem (Lit 1) (Lit 1)))))))"] {
            assert!(draft(&leaf(cmd), "f").is_none(), "{cmd}");
        }
        let text = leaf("(Assign 1 (Rem (Var 0) (Lit 256)))");
        assert!(draft(&text, "other").is_none());
        assert!(draft(&format!("{text}\n\n{text}"), "f").is_none());
        assert!(draft(&text.replace(" (pel_f_com x)", " (pel_f_other x)"), "f").is_none());
        assert_eq!(
            draft(&text, "f").unwrap()[2..5],
            ["Udiv 12 10 11", "Mul 12 12 11", "Sub 10 10 12"]
        );
    }
}
