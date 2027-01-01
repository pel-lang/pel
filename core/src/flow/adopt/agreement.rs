use super::*;
use crate::model::{Access, Part as Selection, Unit};
use crate::parse::{self, Body, Kind, Lemma, Op, Spec};

#[derive(Clone, Copy)]
pub(super) struct Agreement {
    over: usize,
    yes: usize,
    no: usize,
}

fn at(value: &Expr, input: &str, from: &Expr, i: &str) -> Option<Expr> {
    match value {
        Expr::At(name, p, Selection::Element) if name == input && **p == *from => Some(Expr::At(
            input.into(),
            Box::new(Expr::Name(i.into())),
            Selection::Element,
        )),
        Expr::Binary(op @ (Op::And | Op::Or | Op::Xor), a, b)
            if matches!(**b, Expr::Num(0..=255)) =>
        {
            Some(Expr::Binary(
                *op,
                Box::new(at(a, input, from, i)?),
                b.clone(),
            ))
        }
        _ => None,
    }
}

fn induction(spec: &Spec, line: usize) -> Option<[Lemma; 2]> {
    let [(x, Kind::Slice(Unit::BYTE)), (y, Kind::Slice(Unit::BYTE)), (n, Kind::Scalar(Width::Word))] =
        spec.params.as_slice()
    else {
        return None;
    };
    let Body::If(Guard::Test(_, base), empty, more) = &spec.body else {
        return None;
    };
    let Body::If(Guard::And(prior, test), good, bad) = &**more else {
        return None;
    };
    let Guard::Test(_, prefix) = &**prior else {
        return None;
    };
    let Guard::Test(_, Condition(l, cmp, r)) = &**test else {
        return None;
    };
    let (count, zero) = (Expr::Name(n.clone()), Expr::Num(0));
    let previous = Expr::Minus(Box::new(count.clone()), Box::new(Expr::Num(1)));
    let call = |k: Expr| Expr::Spec(0, vec![Expr::Name(x.clone()), Expr::Name(y.clone()), k]);
    let yes = Expr::Variant(Width::Bool, 1);
    let no = Expr::Variant(Width::Bool, 0);
    if *base != Condition(count.clone(), Cmp::Eq, zero.clone())
        || **empty != Body::Leaf(yes.clone())
        || *prefix != Condition(call(previous.clone()), Cmp::Eq, yes.clone())
        || **good != Body::Leaf(yes.clone())
        || **bad != Body::Leaf(no.clone())
    {
        return None;
    }
    let i = "$index";
    let left = at(l, x, &previous, i)?;
    let right = at(r, y, &previous, i)?;
    let clause = |range, guards, goal| {
        vec![(
            line,
            parse::Claim {
                range,
                guards,
                goal,
            },
        )]
    };
    let all = Lemma {
        name: "all_positions".into(),
        params: spec.params.clone(),
        requires: clause(
            Some((i.into(), zero, count.clone())),
            vec![],
            Condition(left.clone(), *cmp, right.clone()),
        ),
        ensures: clause(None, vec![], Condition(call(count.clone()), Cmp::Eq, yes)),
        induction: Some(n.clone()),
        steps: Vec::new(),
        rule: None,
        keeps: None,
        joins: None,
        line,
    };
    let guards = vec![
        Condition(Expr::Name(i.into()), Cmp::Lt, count.clone()),
        Condition(left, cmp.invert(), right),
    ];
    let mut one = Lemma {
        name: "one_difference".into(),
        requires: vec![],
        ensures: clause(None, guards, Condition(call(count), Cmp::Eq, no)),
        ..all.clone()
    };
    one.params.insert(2, (i.into(), Kind::Scalar(Width::Word)));
    Some([all, one])
}

impl Agreement {
    pub(super) fn plan(flow: &mut Flow, f: &Function) -> Result<Option<Self>, String> {
        let [spec] = f.specs.as_slice() else {
            return Ok(None);
        };
        if f.result != Width::Bool
            || !flow.lemmas.is_empty()
            || flow.answers != 1
            || f.signature.buffers.len() != 2
            || f.signature
                .buffers
                .iter()
                .any(|b| b.access != Access::Read || b.unit != Unit::BYTE)
            || f.effects
            || !f.signature.scalars.is_empty()
            || !spec.rules.is_empty()
        {
            return Ok(None);
        }
        let Some([all, one]) = induction(spec, f.line) else {
            return Ok(None);
        };
        let over = flow.ensures.iter().find_map(|claim| {
            let Fact(lhs, Cmp::Eq, rhs) = claim.goal else {
                return None;
            };
            let (Node::Answer(0), Node::Spec(0, list)) = (flow.node(lhs), flow.node(rhs)) else {
                return None;
            };
            match flow.lists[list].as_slice() {
                [Actual::Slice(..), Actual::Slice(..), Actual::Scalar(_)] => Some(list),
                _ => None,
            }
        });
        let Some(over) = over else { return Ok(None) };
        let yes = flow.lemmas.len();
        flow.prove(&all, false)?;
        let no = flow.lemmas.len();
        flow.prove(&one, false)?;
        Ok(Some(Self { over, yes, no }))
    }

    pub(super) fn prefix(&self, flow: &mut Flow, cursor: Term) -> Claim {
        let mut args = flow.lists[self.over].clone();
        args[2] = Actual::Scalar(cursor);
        let list = flow.list(args);
        let lemma = flow.lemmas[self.yes].clone();
        flow.rebase_claim(&lemma.requires[0], list, None)
    }

    pub(super) fn finish(&self, flow: &mut Flow, k: usize, result: Term, terms: &[Term]) {
        let line = flow.blocks[k].line;
        let apply = |flow: &mut Flow, which: usize, list: usize| {
            let lemma = flow.lemmas[which].clone();
            for req in &lemma.requires {
                let claim = flow.rebase_claim(req, list, None);
                flow.blocks[k]
                    .items
                    .push(Item::Need(line, Reason::Precondition, claim));
            }
            let claim = flow.rebase_claim(&lemma.ensures[0], list, None);
            flow.blocks[k]
                .items
                .push(Item::Learned(claim, which, list, 0));
        };
        match flow.number(result) {
            Some(1) => apply(flow, self.yes, self.over),
            Some(0) => {
                let indices = terms
                    .iter()
                    .filter_map(|&t| match flow.node(t) {
                        Node::Load(_, _, i, Size::Byte) => Some(i),
                        _ => None,
                    })
                    .collect::<BTreeSet<_>>();
                for index in indices {
                    let mut args = flow.lists[self.over].clone();
                    args.insert(2, Actual::Scalar(index));
                    let list = flow.list(args);
                    apply(flow, self.no, list);
                }
            }
            _ => {}
        }
    }
}
