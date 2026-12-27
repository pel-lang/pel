use super::relation::{comparisons, opposite, MAX_GOALS};
use super::{derive, premise, Atom, Condition, Form, MAX};
use crate::contracts::{Node, Term};
use crate::ir::{Graph, WORD};
use crate::tree::{
    Action, Binary, Effects, Expr, Kind, NumberSource, ResultType, Stmt, Type, Unit,
};

const MAX_VALUES: usize = 24;
const MAX_TESTS: usize = 16;
const MAX_BODIES: usize = 12;
const MAX_DEPTH: usize = 3;
const MAX_NODES: usize = 96;

enum Relation {
    Bound(Form),
    All(Box<Self>, Box<Self>),
    Either(Box<Self>, Box<Self>),
}

impl Relation {
    fn read(g: &Graph, t: &Term, yes: bool) -> Option<Self> {
        use Binary::*;
        match &t.node {
            Node::Not(inner) => return Self::read(g, inner, !yes),
            Node::Binary(And | Or, a, b) => {
                let x = Box::new(Self::read(g, a, yes)?);
                let y = Box::new(Self::read(g, b, yes)?);
                return Some(if matches!(&t.node, Node::Binary(And, ..)) == yes {
                    Self::All(x, y)
                } else {
                    Self::Either(x, y)
                });
            }
            _ => {}
        };
        let mut arms = None;
        for (guards, Condition(op, left, right)) in comparisons(g, t)? {
            let mut arm = Self::compare(op, &left, &right, yes)?;
            for guard in guards {
                arm = Self::All(Box::new(Self::Bound(guard)), Box::new(arm));
            }
            arms = Some(match arms {
                None => arm,
                Some(other) => Self::Either(Box::new(other), Box::new(arm)),
            });
        }
        arms
    }

    fn compare(op: Binary, left: &Form, right: &Form, yes: bool) -> Option<Self> {
        use Binary::*;
        let bound = match (op, yes) {
            (Eq, true) | (Ne, false) => {
                return Some(Self::All(
                    Box::new(Self::Bound(left.minus(right)?)),
                    Box::new(Self::Bound(right.minus(left)?)),
                ))
            }
            (Ne, true) | (Eq, false) => {
                return Some(Self::Either(
                    Box::new(Self::Bound(left.greater(right)?)),
                    Box::new(Self::Bound(right.greater(left)?)),
                ))
            }
            (Lt, true) | (Ge, false) => right.greater(left)?,
            (Le, true) | (Gt, false) => right.minus(left)?,
            (Gt, true) | (Le, false) => left.greater(right)?,
            (Ge, true) | (Lt, false) => left.minus(right)?,
            _ => return None,
        };
        Some(Self::Bound(bound))
    }

    fn visit(&self, f: &mut impl FnMut(&Form)) {
        match self {
            Self::Bound(goal) => f(goal),
            Self::All(l, r) | Self::Either(l, r) => {
                l.visit(f);
                r.visit(f);
            }
        }
    }

    fn accepts(&self, value: &Form, facts: &[Form]) -> bool {
        match self {
            Self::Bound(goal) => {
                substitute(goal, value).is_some_and(|f| derive(facts, &f).is_some())
            }
            Self::All(l, r) => l.accepts(value, facts) && r.accepts(value, facts),
            Self::Either(l, r) => l.accepts(value, facts) || r.accepts(value, facts),
        }
    }
}

fn substitute(f: &Form, value: &Form) -> Option<Form> {
    f.instantiate(value, |i| Some(Form::argument(Atom::Input(i))))
}

fn boundary(goal: &Form) -> Option<Form> {
    let mut bound = goal.clone();
    let k = bound.factors.remove(&Atom::Result)?;
    let divisor = k.checked_abs()?;
    if k > 0 {
        bound = bound.scale(-1)?;
    }
    for factor in bound.factors.values_mut() {
        if *factor % divisor != 0 {
            return None;
        }
        *factor /= divisor;
    }
    let round = i128::from(k > 0 && bound.constant.rem_euclid(divisor) != 0);
    bound.constant = bound.constant.div_euclid(divisor).checked_add(round)?;
    Some(bound)
}

fn insert<T: PartialEq>(xs: &mut Vec<T>, v: T, limit: usize) {
    if xs.len() < limit && !xs.contains(&v) {
        xs.push(v);
    }
}

fn predicates(bounds: &[Form], values: &[Form], facts: &[Form]) -> Vec<Form> {
    let mut tests = Vec::new();
    let mut add = |f: Form| {
        if f.factors.is_empty() || tests.len() >= MAX_TESTS || tests.contains(&f) {
            return;
        }
        let Some(other) = opposite(&f) else { return };
        if !tests.contains(&other) && derive(facts, &f).is_none() && derive(facts, &other).is_none()
        {
            tests.push(f);
        }
    };
    for g in bounds {
        if !g.factors.contains_key(&Atom::Result) {
            add(g.clone());
        }
    }
    for v in values {
        for g in bounds {
            if let Some(f) = substitute(g, v) {
                add(f);
            }
        }
    }
    tests
}

#[derive(PartialEq, Eq)]
enum Body {
    Return(Term),
    Branch(Term, Box<Self>, Box<Self>),
}

fn syntax(g: &Graph, term: &Term) -> Expr {
    let kind = match &term.node {
        Node::Input(i) => Kind::Name(g.contract.names[*i].clone()),
        Node::Literal(n) => Kind::Number(*n, Unit::WORD, NumberSource::Literal),
        Node::Length(a) => Kind::Length(Box::new(syntax(g, a))),
        Node::Binary(op, a, b) => Kind::Binary(*op, Box::new(syntax(g, a)), Box::new(syntax(g, b))),
        _ => unreachable!(),
    };
    Expr {
        line: term.line,
        kind,
    }
}

impl Body {
    fn finish(&self, g: &Graph, line: usize) -> (Stmt, String) {
        let (kind, text) = match self {
            Self::Return(t) => (
                Action::Return(vec![syntax(g, t)]),
                format!("return {};", t.display(&g.contract)),
            ),
            Self::Branch(t, a, b) => {
                let (x, l) = a.finish(g, line);
                let (y, r) = b.finish(g, line);
                (
                    Action::Branch(syntax(g, t), vec![x], vec![y]),
                    format!("if {} {{ {l} }} else {{ {r} }}", t.display(&g.contract)),
                )
            }
        };
        (Stmt { line, kind }, text)
    }
}

fn binary(op: Binary, left: Term, right: Term, ty: Type) -> Term {
    Term {
        ty,
        line: left.line,
        node: Node::Binary(op, Box::new(left), Box::new(right)),
    }
}

fn small(n: i128, line: usize) -> Option<Term> {
    Some(Term {
        ty: WORD,
        line,
        node: Node::Literal(n.try_into().ok()?),
    })
}

fn safe(f: &Form, facts: &[Form]) -> bool {
    derive(facts, f).is_some()
        && f.fits(MAX)
            .is_some_and(|limit| derive(facts, &limit).is_some())
}

struct Search<'a> {
    graph: &'a Graph,
    line: usize,
    relations: Vec<Relation>,
    values: Vec<Form>,
    tests: Vec<Form>,
    left: usize,
}
impl Search<'_> {
    fn value(&self, f: &Form, facts: &[Form]) -> Option<Term> {
        let mut parts = Vec::new();
        for (&atom, &k) in &f.factors {
            let Atom::Input(i) = atom else { return None };
            let ty = self.graph.sig.inputs[i];
            let mut x = Term {
                ty,
                line: self.line,
                node: Node::Input(i),
            };
            if matches!(ty, Type::View(..)) {
                x = Term {
                    ty: WORD,
                    line: self.line,
                    node: Node::Length(Box::new(x)),
                };
            }
            let scale = k.checked_abs()?;
            let amount = Form::argument(atom).scale(scale)?;
            if scale > 1 {
                if !safe(&amount, facts) {
                    return None;
                }
                x = binary(Binary::Mul, x, small(scale, self.line)?, WORD);
            }
            parts.push((k < 0, amount, x));
        }
        if f.constant != 0 {
            let n = f.constant.checked_abs()?;
            parts.push((f.constant < 0, Form::lit(n), small(n, self.line)?));
        }
        parts.sort_by_key(|(minus, ..)| !*minus);
        let mut current = Form::lit(0);
        let mut expression = None;
        while !parts.is_empty() {
            let (i, next) = parts.iter().enumerate().find_map(|(i, (minus, v, _))| {
                let next = if *minus {
                    current.minus(v)?
                } else {
                    current.plus(v)?
                };
                safe(&next, facts).then_some((i, next))
            })?;
            let (minus, _, x) = parts.remove(i);
            current = next;
            expression = Some(match (expression, minus) {
                (None, false) => x,
                (Some(y), false) => binary(Binary::Add, y, x, WORD),
                (y, true) => binary(Binary::Sub, y.unwrap_or(small(0, self.line)?), x, WORD),
            });
        }
        expression.or_else(|| small(0, self.line))
    }

    fn test(&self, f: &Form, facts: &[Form]) -> Option<Term> {
        let mut left = Form::lit(f.constant.max(0));
        let mut right = Form::lit(f.constant.min(0).checked_neg()?);
        let op = if right.constant == 1 {
            right.constant = 0;
            Binary::Gt
        } else {
            Binary::Ge
        };
        for (&v, &k) in &f.factors {
            if k > 0 {
                left.factors.insert(v, k);
            } else {
                right.factors.insert(v, k.checked_neg()?);
            }
        }
        Some(binary(
            op,
            self.value(&left, facts)?,
            self.value(&right, facts)?,
            Type::Bool,
        ))
    }

    fn search(&mut self, facts: &[Form], depth: usize) -> Vec<Body> {
        if self.left == 0 {
            return Vec::new();
        }
        self.left -= 1;
        let limit = if depth == 0 { MAX_BODIES } else { 1 };
        let mut options = Vec::new();
        for v in &self.values {
            if self.relations.iter().all(|r| r.accepts(v, facts)) {
                if let Some(value) = self.value(v, facts) {
                    options.push(Body::Return(value));
                    if options.len() == limit {
                        break;
                    }
                }
            }
        }
        if depth >= MAX_DEPTH || !options.is_empty() {
            return options;
        }
        for i in 0..self.tests.len() {
            if self.left == 0 || options.len() == limit {
                break;
            }
            let goal = &self.tests[i];
            let Some(other) = opposite(goal) else {
                continue;
            };
            if derive(facts, goal).is_some() || derive(facts, &other).is_some() {
                continue;
            }
            let Some(condition) = self.test(goal, facts) else {
                continue;
            };
            let mut local = facts.to_vec();
            local.push(goal.clone());
            let Some(yes) = self.search(&local, depth + 1).pop() else {
                continue;
            };
            *local.last_mut().unwrap() = other;
            let Some(no) = self.search(&local, depth + 1).pop() else {
                continue;
            };
            options.push(if yes == no {
                yes
            } else {
                Body::Branch(condition, Box::new(yes), Box::new(no))
            });
        }
        options
    }
}

pub(crate) fn choices(g: &Graph, line: usize) -> Result<Vec<(Stmt, String)>, String> {
    let error = |msg: &str| format!("line {line}: {msg}");
    if g.sig.effects != Effects::Pure
        || g.sig.result != ResultType::Value(WORD)
        || g.sig.cleanup.is_some()
        || g.interface.is_some()
        || !g.sig.parameters.iter().all(|p| {
            p.ty == WORD
                || matches!(p.ty,Type::View(u,false) if u.layers==0 && u.base_record().is_none())
        })
    {
        return Err(error(
            "choose requires a pure usize result with usize or read-only slice parameters",
        ));
    }
    let mut facts = Vec::new();
    for t in &g.contract.pre {
        premise(g, t, true, &mut facts);
    }
    let mut relations = Vec::new();
    let mut bounds = Vec::new();
    for t in &g.contract.post {
        let relation = Relation::read(g, t, true)
            .ok_or_else(|| error("choose expects comparisons of affine expressions"))?;
        relation.visit(&mut |bound| bounds.push(bound.clone()));
        relations.push(relation);
    }
    if !bounds.iter().any(|f| f.factors.contains_key(&Atom::Result)) {
        return Err(error("choose requires a postcondition on the result"));
    }
    if bounds.len() > MAX_GOALS || facts.len() > MAX_GOALS {
        return Err(error("too many constraints for choose"));
    }
    let mut values = Vec::new();
    for goal in &bounds {
        if let Some(v) = boundary(goal) {
            insert(&mut values, v, MAX_VALUES);
        }
    }
    insert(&mut values, Form::lit(0), MAX_VALUES);
    for i in 0..g.sig.inputs.len() {
        insert(&mut values, Form::argument(Atom::Input(i)), MAX_VALUES);
    }
    let tests = predicates(&bounds, &values, &facts);
    let mut search = Search {
        graph: g,
        line,
        relations,
        values,
        tests,
        left: MAX_NODES,
    };
    let options = search.search(&facts, 0);
    if options.is_empty() {
        return Err(error(
            "choose found no implementation within its search limits",
        ));
    }
    Ok(options
        .into_iter()
        .map(|body| body.finish(g, line))
        .collect())
}
