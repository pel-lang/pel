use super::Parser;

const STARTS: [&str; 16] = [
    "let",
    "defer",
    "if",
    "for",
    "while",
    "loop",
    "return",
    "break",
    "continue",
    "assert",
    "snapshot",
    "forall",
    "together",
    "induction",
    "invariant",
    "else",
];
const JOINS: [&str; 10] = ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"];

impl<'a> Parser<'a> {
    fn at(&self, k: usize) -> &'a str {
        self.tokens.get(k).map_or("", |t| t.1)
    }

    fn stop(&self, from: usize, ends: &[&str]) -> Option<usize> {
        let mut depth = 0usize;
        for k in from..self.tokens.len() {
            let t = self.at(k);
            if depth == 0 && ends.contains(&t) {
                return Some(k);
            }
            match t {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth = depth.checked_sub(1)?,
                _ => {}
            }
        }
        None
    }

    fn put(&mut self, at: usize, words: &[&'a str]) {
        let line = self.tokens[at.min(self.tokens.len() - 1)].0;
        let words = words.iter().map(|&w| (line, w)).collect::<Vec<_>>();
        self.tokens.splice(at..at, words);
    }

    fn adjacent(&self, k: usize) -> bool {
        let (a, b) = (self.at(k), self.at(k + 1));
        a.as_ptr() as usize + a.len() == b.as_ptr() as usize
    }

    pub(super) fn finished(&self) -> usize {
        let end = self.stop(self.pos, &["}"]);
        end.map_or(0, |end| self.tokens.len() - end)
    }

    pub(super) fn increased(&mut self) -> Result<(), String> {
        let from = self.pos;
        let ends = [";", "=", "}", ""];
        let Some(at) = self.stop(from, &ends).filter(|&k| self.at(k) == "=") else {
            return Ok(());
        };
        let join = at.wrapping_sub(1);
        if join <= from || !JOINS.contains(&self.at(join)) || !self.adjacent(join) {
            return Ok(());
        }
        let place = self.tokens[from..join].iter().map(|t| t.1);
        let place = place.collect::<Vec<_>>();
        let op = self.at(join);
        if place.contains(&"(") {
            return Err(format!("'{op}=' needs a place without a call"));
        }
        let end = self.stop(at + 1, &[";"]).ok_or("expected ';'")?;
        self.put(end, &[")"]);
        let mut words = place;
        words.extend([op, "("]);
        self.put(at + 1, &words);
        self.tokens.remove(join);
        Ok(())
    }

    pub(super) fn answered(&mut self) {
        let from = self.pos;
        if self.finish == 0 || STARTS.contains(&self.at(from)) {
            return;
        }
        let Some(mut at) = self.stop(from, &[";", "}"]).filter(|&k| self.at(k) == "}") else {
            return;
        };
        let end = at;
        let own = self.stop(from, &["=", ";", "}"]);
        if own != Some(end) {
            return;
        }
        let left = self.tokens.len() - self.finish;
        while at != left {
            at += 1;
            while self.at(at) == "else" {
                let Some(next) = self.stop(at, &["{"]).and_then(|k| self.stop(k + 1, &["}"]))
                else {
                    return;
                };
                at = next + 1;
            }
            if self.at(at) != "}" || at > left {
                return;
            }
        }
        self.put(end, &[";"]);
        self.put(from, &["return"]);
    }

    pub(super) fn chosen_inside(&mut self) -> Result<(), String> {
        let from = self.pos;
        let Some(end) = self.stop(from, &["}", ","]) else {
            return Ok(());
        };
        let Some(at) = (from + 1..end).find(|&k| self.at(k) == "if") else {
            return Ok(());
        };
        let wrong = "expected `if .. { .. } else { .. }` inside this expression";
        let open = self.stop(at + 1, &["{"]).ok_or(wrong)?;
        let shut = self.stop(open + 1, &["}"]).ok_or(wrong)?;
        if self.at(shut + 1) != "else" || shut >= end {
            return Err(wrong.into());
        }
        let last = match self.at(shut + 2) {
            "{" => self.stop(shut + 3, &["}"]).ok_or(wrong)?,
            "if" => {
                let mut k = shut + 1;
                loop {
                    let open = self.stop(k + 1, &["{"]).ok_or(wrong)?;
                    k = self.stop(open + 1, &["}"]).ok_or(wrong)? + 1;
                    if self.at(k) != "else" {
                        break k - 1;
                    }
                }
            }
            _ => return Err(wrong.into()),
        };
        let part = |a: usize, b: usize| self.tokens[a..b].to_vec();
        let (before, after) = (part(from, at), part(last + 1, end));
        let whole = |line: usize, inner: Vec<(usize, &'a str)>| {
            let mut out = vec![(line, "{")];
            out.extend(before.iter().copied());
            out.push((line, "("));
            out.extend(inner);
            out.push((line, ")"));
            out.extend(after.iter().copied());
            out.push((line, "}"));
            out
        };
        let line = self.tokens[at].0;
        let yes = whole(line, part(open + 1, shut));
        let no = match self.at(shut + 2) {
            "{" => part(shut + 3, last),
            _ => part(shut + 2, last + 1),
        };
        let no = whole(self.tokens[shut + 1].0, no);
        let mut out = part(at, open);
        out.extend(yes);
        out.push(self.tokens[shut + 1]);
        out.extend(no);
        if out.len() + self.tokens.len() > 1 << 20 {
            return Err("too many choices inside one expression".into());
        }
        self.tokens.splice(from..end, out);
        Ok(())
    }
}
