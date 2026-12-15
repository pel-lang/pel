use super::{sx, Sx};

struct Spill<'a> {
    text: &'a str,
    base: usize,
    count: usize,
}

impl Spill<'_> {
    fn raw(&self, node: &Sx) -> &str {
        &self.text[node.a..node.b]
    }

    fn number(&self, node: &Sx) -> Option<usize> {
        let text = self.raw(node);
        text.bytes().all(|b| b.is_ascii_digit()).then(|| text.parse().ok())?
    }

    fn scalar(&self, node: &Sx) -> Option<String> {
        let (op, args) = node.kids.split_first()?;
        let sub = |n| self.scalar(n);
        Some(match (self.raw(op), args) {
            ("Lit", [n]) => self.number(n)?.to_string(),
            ("Var", [n]) => format!("(s {})", self.number(n)?),
            ("Len", [n]) => format!("(r {})", self.number(n)?.checked_add(1)?),
            ("Readq", [b, i]) if self.number(b)? == self.base => {
                let [lit, k] = i.kids.as_slice() else { return None };
                let slot = self.number(k)?;
                if self.raw(lit) != "Lit" || slot >= self.count {
                    return None;
                }
                format!("((a {}) {slot})", self.base)
            }
            ("Shr8", [n]) => format!("(DIV {} 256)", sub(n)?),
            ("Plus", [a, b]) => format!("({} + {})", sub(a)?, sub(b)?),
            ("Times", [a, b]) => format!("({} * {})", sub(a)?, sub(b)?),
            (op, [a, b]) => {
                let f = match op {
                    "Minus" => "DIFF",
                    "Quot" => "DIV",
                    "Rem" => "MOD",
                    "Band" => "BAND",
                    "Bor" => "BOR",
                    "Bxor" => "BXOR",
                    _ => return None,
                };
                format!("({f} {} {})", sub(a)?, sub(b)?)
            }
            _ => return None,
        })
    }

    fn expand(&self, term: &Sx) -> Option<String> {
        let [op, expr, s, l, a] = term.kids.as_slice() else { return None };
        if [op, s, l, a].map(|n| self.raw(n)) != ["aval", "s", "l", "a"]
            || !self.raw(expr).contains(&format!("(Readq {} ", self.base))
        {
            return None;
        }
        self.scalar(expr)
    }
}

pub(crate) fn spill_values(text: &str, base: usize, count: usize) -> Option<String> {
    let context = Spill { text, base, count };
    let mut result = String::new();
    let mut copied = 0;
    let mut scan = 0;
    while let Some(next) = text[scan..].find("(aval ") {
        let start = scan + next;
        scan = start;
        let term = sx(text, &mut scan).ok()?;
        if let Some(value) = context.expand(&term) {
            result.push_str(&text[copied..start]);
            result.push_str(&value);
            copied = scan;
        }
    }
    if copied == 0 {
        return None;
    }
    result.push_str(&text[copied..]);
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::spill_values;

    #[test]
    fn only_lower_known_spill_slots_in_assertions() {
        let one = "(aval (Plus (Readq 40 (Lit 2)) (Lit 1)) s l a)";
        let two = "(aval (Minus (Len 2) (Readq 40 (Lit 3))) s l a)";
        let both = format!("({one} <= {two})");
        assert_eq!(
            spill_values(&both, 40, 4).unwrap(),
            "((((a 40) 2) + 1) <= (DIFF (r 3) ((a 40) 3)))"
        );
        assert_eq!(spill_values(&both, 40, 3).unwrap(), format!("((((a 40) 2) + 1) <= {two})"));
        for not_spilled in [
            one.replace("40", "41"),
            one.replace("Lit 2", "Lit 4"),
            one.replace("Lit 2", "Var 2"),
            one.replace(" s ", " r "),
            one.replace("Readq", "Read"),
            one.replace("Plus", "Other"),
            one.trim_end_matches(')').to_string(),
        ] {
            assert!(spill_values(&not_spilled, 40, 4).is_none());
        }
    }
}
