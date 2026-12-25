use std::collections::HashMap;
use std::sync::OnceLock;

const MODEL: &str = include_str!("../../../prover/theories/machine.thy");
const USED: [&str; 7] = [
    "sext",
    "wdecode",
    "decode",
    "names18_at",
    "names18_in",
    "names18",
    "understood",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Value {
    Num(u64),
    Truth(bool),
    Form(&'static str, Vec<Value>),
}

#[derive(Debug)]
enum Expr {
    Num(u64),
    Var(usize),
    Call(&'static str, Vec<Expr>),
    Two(&'static str, Box<[Expr; 2]>),
    Not(Box<Expr>),
    If(Box<[Expr; 3]>),
}

struct Rule {
    names: Vec<&'static str>,
    body: Expr,
}

struct Reader {
    words: Vec<&'static str>,
    at: usize,
    names: Vec<&'static str>,
}

const LEVELS: [&[&str]; 6] = [
    &["<=>"],
    &["\\/"],
    &["/\\"],
    &["=", "<", "<="],
    &["+"],
    &["*"],
];

fn words(text: &'static str) -> Vec<&'static str> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    while let Some(first) = rest.chars().next() {
        let named = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let len = match first {
            '(' | ')' | '~' | '+' | '*' | '=' => 1,
            '<' if rest.starts_with("<=>") => 3,
            '<' if !rest.starts_with("<=") => 1,
            c if named(c) => rest.find(|c| !named(c)).unwrap_or(rest.len()),
            _ => 2,
        };
        let (word, after) = rest.split_at(len);
        out.push(word);
        rest = after.trim_start();
    }
    out
}

impl Reader {
    fn peek(&self) -> &'static str {
        self.words.get(self.at).copied().unwrap_or("")
    }

    fn next(&mut self) -> &'static str {
        let word = self.peek();
        self.at += 1;
        word
    }

    fn expect(&mut self, word: &str) {
        assert_eq!(self.next(), word, "the text of the model");
    }

    fn whole(&mut self) -> Expr {
        if self.peek() != "if" {
            return self.level(0);
        }
        self.next();
        let test = self.whole();
        self.expect("then");
        let yes = self.whole();
        self.expect("else");
        let no = self.whole();
        Expr::If(Box::new([test, yes, no]))
    }

    fn level(&mut self, at: usize) -> Expr {
        let Some(signs) = LEVELS.get(at) else {
            return self.applied();
        };
        let mut left = self.level(at + 1);
        while let Some(sign) = signs.iter().find(|s| **s == self.peek()) {
            self.next();
            left = Expr::Two(sign, Box::new([left, self.level(at + 1)]));
        }
        left
    }

    fn applied(&mut self) -> Expr {
        let word = self.peek();
        if word == "~" {
            self.next();
            return Expr::Not(self.applied().into());
        }
        let named = word.starts_with(|c: char| c.is_ascii_alphabetic());
        if !named || self.names.contains(&word) {
            return self.atom();
        }
        self.next();
        let mut given = Vec::new();
        while self.starts() {
            given.push(self.atom());
        }
        Expr::Call(word, given)
    }

    fn starts(&self) -> bool {
        let word = self.peek();
        let named = word.starts_with(|c: char| c.is_ascii_alphanumeric());
        word == "(" || named && !["then", "else", "if"].contains(&word)
    }

    fn atom(&mut self) -> Expr {
        let word = self.next();
        if word == "(" {
            let inner = self.whole();
            self.expect(")");
            return inner;
        }
        if let Some(at) = self.names.iter().position(|n| *n == word) {
            return Expr::Var(at);
        }
        match word.parse() {
            Ok(n) => Expr::Num(n),
            Err(_) => Expr::Call(word, Vec::new()),
        }
    }
}

fn rules() -> &'static HashMap<&'static str, Rule> {
    static RULES: OnceLock<HashMap<&str, Rule>> = OnceLock::new();
    RULES.get_or_init(|| USED.iter().map(|name| (*name, rule(name))).collect())
}

fn rule(name: &str) -> Rule {
    let start = MODEL
        .match_indices("define ")
        .map(|(at, word)| &MODEL[at + word.len()..])
        .find(|text| text.split_whitespace().next() == Some(name));
    let start = start.expect("a definition of the model");
    let text = &start[..start.find(';').expect("the end of a definition")];
    let (head, body) = text.split_once('=').expect("the body of a definition");
    let mut reader = Reader {
        words: words(body),
        at: 0,
        names: head.split_whitespace().skip(1).collect(),
    };
    let body = reader.whole();
    assert_eq!(reader.at, reader.words.len(), "the end of a definition");
    Rule {
        names: reader.names,
        body,
    }
}

fn truth(value: Value) -> bool {
    match value {
        Value::Truth(x) => x,
        _ => unreachable!("a truth of the model"),
    }
}

fn number(value: Value) -> u64 {
    match value {
        Value::Num(n) => n,
        _ => unreachable!("a number of the model"),
    }
}

fn value(expr: &Expr, given: &[Value]) -> Value {
    use Value::*;
    match expr {
        Expr::Num(n) => Num(*n),
        Expr::Var(at) => given[*at].clone(),
        Expr::Not(x) => Truth(!truth(value(x, given))),
        Expr::If(parts) => {
            let [test, yes, no] = &**parts;
            let next = if truth(value(test, given)) { yes } else { no };
            value(next, given)
        }
        Expr::Two(sign, sides) => {
            let [a, b] = &**sides;
            let left = value(a, given);
            match *sign {
                "/\\" => return Truth(truth(left) && truth(value(b, given))),
                "\\/" => return Truth(truth(left) || truth(value(b, given))),
                "<=>" => return Truth(truth(left) == truth(value(b, given))),
                _ => {}
            }
            let (a, b) = (number(left), number(value(b, given)));
            match *sign {
                "=" => Truth(a == b),
                "<" => Truth(a < b),
                "<=" => Truth(a <= b),
                "+" => Num(a + b),
                _ => Num(a * b),
            }
        }
        Expr::Call(name, all) => {
            let all = all.iter().map(|x| value(x, given)).collect::<Vec<_>>();
            match (*name, rules().get(name)) {
                ("DIV", _) => Num(number(all[0].clone()) / number(all[1].clone())),
                ("MOD", _) => Num(number(all[0].clone()) % number(all[1].clone())),
                ("T", _) => Truth(true),
                ("F", _) => Truth(false),
                (_, Some(rule)) => {
                    assert_eq!(all.len(), rule.names.len(), "a call in the model");
                    value(&rule.body, &all)
                }
                _ => Form(name, all),
            }
        }
    }
}

pub(crate) fn meaning(word: u32) -> Option<Value> {
    let rule = &rules()["understood"];
    let made = value(&rule.body, &[Value::Num(word.into())]);
    (made != Value::Form("Undefined", Vec::new())).then_some(made)
}

impl Value {
    pub(crate) fn text(&self) -> String {
        match self {
            Value::Num(n) => n.to_string(),
            Value::Truth(x) => if *x { "T" } else { "F" }.into(),
            Value::Form(name, all) if all.is_empty() => name.to_string(),
            Value::Form(name, all) => {
                let all = all.iter().map(|x| match x {
                    Value::Form(_, inner) if !inner.is_empty() => format!(" ({})", x.text()),
                    x => format!(" {}", x.text()),
                });
                format!("{name}{}", all.collect::<String>())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arm::Insn;

    #[test]
    fn a_word_means_what_the_model_says() {
        for (word, text) in [
            (0x8b010000, "Add 0 0 1"),
            (0x0b010000, "Ext (AddR 0 0 0 0 0 0 1 0)"),
            (0x385ff409, "Ext (Ldst 0 1 9 0 2 18446744073709551615)"),
            (0x54000049, "Ext (Bcond 9 8)"),
            (0x4e211c41, "Vector (Vand 1 2 1)"),
            (0xd65f03c0, "Ret"),
        ] {
            assert_eq!(meaning(word).expect("a meaning").text(), text);
        }
        for word in [0, 0x8b120000] {
            assert_eq!(meaning(word), None);
        }
    }

    #[test]
    fn our_forms_say_what_the_model_says() {
        let words = [0xd2800008, 0xb40000e1, 0x38401409, 0x121a0529, 0x7102013f];
        for word in words
            .into_iter()
            .chain([0x9a880508, 0xf1000421, 0x54ffff61])
        {
            let op = Insn::read(word).expect("a reading");
            assert_eq!(meaning(word).expect("a meaning").text(), op.term());
        }
    }
}
