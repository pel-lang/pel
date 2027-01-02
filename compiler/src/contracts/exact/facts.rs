use super::{Expr, Node, Path, Result, Term};
use crate::contracts::same;
use crate::tree::{Binary::*, Type};
use std::rc::Rc;

const UNSUPPORTED: &str = "expected an unsigned scalar or comparison";

pub(super) fn formula(test: &Term) -> Result<Expr> {
    fn size(t: &Term) -> Result<usize> {
        Ok(1 + match &t.node {
            Node::Input(_) | Node::Literal(_) => 0,
            Node::Not(x) | Node::Length(x) => size(x)?,
            Node::Binary(And | Or | Eq | Ne | Lt | Gt | Le | Ge | Band | Bor | Xor, x, y) => {
                size(x)? + size(y)?
            }
            _ => return Err("unsupported predicate condition"),
        })
    }
    let size = size(test)?;
    if size > super::EXPRESSION_LIMIT {
        return Err(super::LIMIT);
    }
    Ok(Expr {
        size,
        term: Rc::new(test.clone()),
    })
}

fn length(t: &Term) -> usize {
    match &t.node {
        Node::Not(a) | Node::Length(a) => length(a) + 1,
        Node::Binary(_, a, b) | Node::Index(a, b) | Node::Packed(a, b, ..) => {
            1 + length(a) + length(b)
        }
        _ => 1,
    }
}

pub(super) fn assume(path: &mut Path, test: Expr, truth: bool) -> Result<()> {
    if let Node::Binary(op, a, b) = &test.term.node {
        if !truth && *op == Or {
            for t in [a, b] {
                assume(
                    path,
                    Expr {
                        term: Rc::new((**t).clone()),
                        size: length(t),
                    },
                    truth,
                )?;
            }
            return Ok(());
        }
    }
    path.enter(if truth { test } else { test.opposite() })
}

fn known(path: &Path, test: impl Fn(&Term) -> bool) -> bool {
    fn any(t: &Term, f: &impl Fn(&Term) -> bool) -> bool {
        if let Node::Binary(And, left, right) = &t.node {
            any(left, f) || any(right, f)
        } else {
            f(t)
        }
    }
    path.guard.as_ref().is_some_and(|g| any(&g.term, &test))
}

fn ordered(path: &Path, a: &Term, b: &Term) -> bool {
    same(a, b)
        || known(path, |t| match &t.node {
            Node::Binary(Lt | Le | Eq, x, y) if same(x, a) && same(y, b) => true,
            Node::Binary(Gt | Ge | Eq, x, y) if same(x, b) && same(y, a) => true,
            _ => false,
        })
}

pub(super) fn established(path: &Path, test: &Term) -> bool {
    if known(path, |t| same(t, test)) {
        return true;
    }
    let Node::Binary(op, a, b) = &test.node else {
        return false;
    };
    let (Ok((l, h)), Ok((r, u))) = (interval(path, a), interval(path, b)) else {
        return false;
    };
    match op {
        Le => h <= r || ordered(path, a, b),
        Ge => u <= l || ordered(path, b, a),
        Lt => h < r,
        Gt => u < l,
        Eq => l == h && r == u && l == r,
        Ne => h < r || u < l,
        _ => false,
    }
}

fn refine(t: &Term, input: &Term, low: &mut u64, high: &mut u64) {
    let Node::Binary(op, a, b) = &t.node else {
        return;
    };
    let (a, b) = if matches!(op, Eq | Ne) && matches!(a.node, Node::Literal(_)) {
        (b, a)
    } else {
        (a, b)
    };
    if *op == And {
        refine(a, input, low, high);
        refine(b, input, low, high);
    } else if same(a, input) {
        if let Node::Literal(n) = b.node {
            match op {
                Le | Eq => *high = (*high).min(n),
                Lt => *high = (*high).min(n.saturating_sub(1)),
                _ => {}
            }
            match op {
                Ge | Eq => *low = (*low).max(n),
                Gt => *low = (*low).max(n.saturating_add(1)),
                Ne if n == 0 => *low = (*low).max(1),
                _ => {}
            }
        }
    }
}

pub(super) fn interval(path: &Path, t: &Term) -> Result<(u64, u64)> {
    match &t.node {
        Node::Literal(n) => Ok((*n, *n)),
        Node::Input(_) | Node::Length(_) | Node::Index(..) | Node::Packed(..) => {
            let limit = match &t.node {
                Node::Packed(_, _, _, width) if (1..=8).contains(width) => {
                    u64::MAX >> (64 - 8 * width)
                }
                Node::Index(view, _) => match view.ty {
                    Type::View(unit, _) if unit.unsigned() => Type::Number(unit).maximum(),
                    _ => return Err(UNSUPPORTED),
                },
                _ => t.ty.maximum(),
            };
            let (mut low, mut high) = (0, limit);
            if let Some(g) = &path.guard {
                refine(&g.term, t, &mut low, &mut high);
            }
            if high < low {
                return Err("conflicting input bounds");
            }
            Ok((low, high))
        }
        Node::Binary(op, a, b) => {
            let (l, h) = interval(path, a)?;
            let (r, u) = interval(path, b)?;
            Ok(match op {
                Add => {
                    let top = h.checked_add(u).ok_or("addition may overflow")?;
                    (l + r, top)
                }
                Mul => {
                    let top = h.checked_mul(u).ok_or("multiplication may overflow")?;
                    (l * r, top)
                }
                Sub if l >= u || ordered(path, b, a) => (l.saturating_sub(u), h.saturating_sub(r)),
                Sub => return Err("subtraction may underflow"),
                Div | Mod if r == 0 => return Err("divisor may be zero"),
                Div => (l / u, h / r),
                Mod => (0, u - 1),
                Band => (0, h.min(u)),
                Bor | Xor => (0, u64::MAX),
                Eq | Ne | Lt | Le | Gt | Ge if t.ty == Type::Bool => (0, 1),
                _ => return Err(UNSUPPORTED),
            })
        }
        _ => Err(UNSUPPORTED),
    }
}
