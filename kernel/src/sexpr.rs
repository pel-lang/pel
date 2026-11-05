use crate::Res;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sx {
    Atom(String),
    List(Vec<Sx>),
}

const MAX_DEPTH: usize = 20_000;

impl Sx {
    pub fn write(&self, out: &mut String) {
        match self {
            Sx::Atom(a) => out.push_str(a),
            Sx::List(items) => {
                out.push('(');
                for (i, x) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    x.write(out);
                }
                out.push(')');
            }
        }
    }

    pub fn parse(text: &str) -> Res<Sx> {
        let mut stack: Vec<Vec<Sx>> = vec![vec![]];
        let mut atom = String::new();
        for c in text.chars() {
            if !(c == '(' || c == ')' || c.is_ascii_whitespace()) {
                atom.push(c);
                continue;
            }
            if !atom.is_empty() {
                stack.last_mut().ok_or("unbalanced input")?.push(Sx::Atom(std::mem::take(&mut atom)));
            }
            if c == '(' {
                stack.push(vec![]);
                if stack.len() > MAX_DEPTH {
                    return Err("input is nested too deeply".into());
                }
            } else if c == ')' {
                let done = stack.pop().ok_or("unbalanced input")?;
                stack.last_mut().ok_or("unbalanced input")?.push(Sx::List(done));
            }
        }
        let mut top = stack.pop().ok_or("unbalanced input")?;
        match (stack.is_empty(), atom.is_empty(), top.len()) {
            (true, true, 1) => top.pop().ok_or_else(|| "empty input".into()),
            _ => Err("unbalanced input".into()),
        }
    }

    pub fn atom(&self) -> Res<&str> {
        match self {
            Sx::Atom(a) => Ok(a),
            _ => Err("expected an atom".into()),
        }
    }

    pub fn list(&self) -> Res<&[Sx]> {
        match self {
            Sx::List(l) => Ok(l),
            _ => Err("expected a list".into()),
        }
    }

    pub fn num<T: std::str::FromStr>(&self) -> Res<T> {
        let a = self.atom()?;
        a.parse().map_err(|_| format!("bad number {a}"))
    }
}
