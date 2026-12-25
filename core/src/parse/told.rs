use super::{Claim, Condition, Expr, Function, Op};
use crate::model::{Cmp, Part, Width};

fn operator(op: Op) -> Option<(&'static str, u8)> {
    Some(match op {
        Op::Div => ("/", 6),
        Op::Rem => ("%", 6),
        Op::Shl => ("<<", 4),
        Op::Shr => (">>", 4),
        Op::And => ("&", 3),
        Op::Xor => ("^", 2),
        Op::Or => ("|", 1),
        _ => return None,
    })
}

fn sign(op: Cmp) -> &'static str {
    match op {
        Cmp::Eq => "==",
        Cmp::Ne => "!=",
        Cmp::Lt => "<",
        Cmp::Le => "<=",
        Cmp::Gt => ">",
        Cmp::Ge => ">=",
    }
}

fn word(name: &str) -> Option<String> {
    (!name.contains('#')).then(|| name.to_string())
}

impl Function {
    pub(crate) fn told(&self, claim: &Claim) -> Option<String> {
        let mut claim = claim.clone();
        let mut out = String::new();
        if let Some((name, _, _)) = claim.range.clone() {
            if name.contains('#') {
                let used = claim.names();
                let mut fresh = ('i'..='z').map(String::from);
                let next = fresh.find(|n| !used.contains(n))?;
                claim.rename(&name, &next);
                claim.range.as_mut()?.0 = next;
            }
            let (name, low, high) = claim.range.as_ref()?;
            let (low, high) = (self.spoken(low, 0)?, self.spoken(high, 0)?);
            out = format!("forall {name} in {low}..{high}: ");
        }
        let guards = claim.guards.iter().map(|g| self.compared(g));
        let guards = guards.collect::<Option<Vec<_>>>()?;
        if !guards.is_empty() {
            out.push_str(&guards.join(" && "));
            out.push_str(" ==> ");
        }
        out.push_str(&self.compared(&claim.goal)?);
        Some(out)
    }

    fn compared(&self, Condition(a, op, b): &Condition) -> Option<String> {
        if let (Some([x, y]), Expr::Variant(_, n)) = (self.equated(a), b) {
            let sign = if *n == 1 { "==" } else { "!=" };
            return Some(format!(
                "{} {sign} {}",
                self.spoken(x, 0)?,
                self.spoken(y, 0)?
            ));
        }
        Some(format!(
            "{} {} {}",
            self.spoken(a, 0)?,
            sign(*op),
            self.spoken(b, 0)?
        ))
    }

    fn equated<'e>(&self, e: &'e Expr) -> Option<&'e [Expr; 2]> {
        let Expr::Spec(k, all) = e else {
            return None;
        };
        let own = self.specs.get(*k)?.name == super::equal::EQUAL;
        all.as_slice().try_into().ok().filter(|_| own)
    }

    fn listed(&self, all: &[Expr]) -> Option<String> {
        let all = all.iter().map(|e| self.spoken(e, 0));
        Some(all.collect::<Option<Vec<_>>>()?.join(", "))
    }

    fn paired(&self, text: &str, own: u8, outer: u8, a: &Expr, b: &Expr) -> Option<String> {
        let all = format!(
            "{} {text} {}",
            self.spoken(a, own)?,
            self.spoken(b, own + 1)?
        );
        Some(match own < outer {
            true => format!("({all})"),
            false => all,
        })
    }

    fn spoken(&self, e: &Expr, outer: u8) -> Option<String> {
        Some(match e {
            Expr::Num(n) => n.to_string(),
            Expr::Variant(Width::Bool, n) => (*n == 1).to_string(),
            Expr::Variant(Width::Enum(k), n) => {
                let own = self.enums.get(*k)?;
                format!(
                    "{}::{}",
                    own.name,
                    own.variants.get(usize::try_from(*n).ok()?)?
                )
            }
            Expr::Name(name) => word(name)?,
            Expr::Length(name) => format!("{}.len()", word(name)?),
            Expr::At(name, at, Part::Element) => {
                format!("{}[{}]", word(name)?, self.spoken(at, 0)?)
            }
            Expr::Slice(name, a, b) => {
                let (a, b) = (self.spoken(a, 0)?, self.spoken(b, 0)?);
                format!("{}[{a}..{b}]", word(name)?)
            }
            Expr::Old(a) => format!("old({})", self.spoken(a, 0)?),
            Expr::Spec(..) if self.equated(e).is_some() => {
                let [a, b] = self.equated(e)?;
                format!("({} == {})", self.spoken(a, 0)?, self.spoken(b, 0)?)
            }
            Expr::Spec(k, all) => {
                let own = self.specs.get(*k)?;
                match own.field(all) {
                    Some((field, _)) => {
                        let all = self.listed(&all[..all.len() - 1])?;
                        format!("{}({all}).{field}", own.name)
                    }
                    None => format!("{}({})", own.name, self.listed(all)?),
                }
            }
            Expr::Plus(a, b) => self.paired("+", 5, outer, a, b)?,
            Expr::Minus(a, b) => self.paired("-", 5, outer, a, b)?,
            Expr::Times(a, b) => self.paired("*", 6, outer, a, b)?,
            Expr::Binary(op @ (Op::Add | Op::Mul | Op::Minus), a, b) => {
                let name = match op {
                    Op::Add => "wrapping_add",
                    Op::Mul => "wrapping_mul",
                    _ => "wrapping_sub",
                };
                format!("{}.{name}({})", self.spoken(a, 9)?, self.spoken(b, 0)?)
            }
            Expr::Binary(Op::Flip, a, _) => match &**a {
                Expr::Num(n) => n.cast_signed().to_string(),
                a => self.spoken(a, outer)?,
            },
            Expr::Binary(Op::Signed, a, _) => self.spoken(a, outer)?,
            Expr::Binary(Op::Extend, a, _) if matches!(**a, Expr::At(..)) => {
                self.spoken(a, outer)?
            }
            Expr::Binary(Op::Natural, a, _) => {
                let mut a = a;
                while let Expr::Binary(Op::Natural, inner, _) = &**a {
                    a = inner;
                }
                format!("{} as u64", self.spoken(a, 9)?)
            }
            Expr::Binary(Op::Not, a, _) => {
                let all = format!("!{}", self.spoken(a, 9)?);
                match outer {
                    0 => all,
                    _ => format!("({all})"),
                }
            }
            Expr::Binary(op, a, b) => {
                let (text, own) = operator(*op)?;
                self.paired(text, own, outer, a, b)?
            }
            _ => return None,
        })
    }
}
