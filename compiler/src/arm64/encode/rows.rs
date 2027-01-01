use super::super::machine::*;
use crate::range::{scan::Mapping, score::Score};
use std::collections::BTreeMap;

struct Window {
    latch: Label,
    tally: usize,
    plan: Score,
    next: Label,
}

fn copies(block: &Block) -> bool {
    block
        .ops
        .iter()
        .all(|op| matches!(op, Inst::Set(_, Expr::Copy(_))))
}

fn window(body: &Body, incoming: &[usize], head: Label, wide: bool) -> Option<Window> {
    let header = &body.blocks[head];
    let Exit::If(_, latch, next) = header.end else {
        return None;
    };
    if head == 0 || incoming[head] != 2 || !copies(header) || latch == 0 || incoming[latch] != 1 {
        return None;
    }
    let block = &body.blocks[latch];
    if block.end != Exit::Jump(head) {
        return None;
    }
    let mut found = None;
    for (i, op) in block.ops.iter().enumerate() {
        match *op {
            Inst::Set(
                _,
                Expr::Tally {
                    test: ByteTest::Class(Mapping::Score(plan)),
                    wide: width,
                    ..
                },
            ) if width == wide && plan.rows > 0 && found.is_none() => {
                found = Some(Window {
                    latch,
                    tally: i,
                    plan,
                    next,
                });
            }
            Inst::Set(_, Expr::Copy(_) | Expr::Math(..) | Expr::Pointer(_)) => {}
            _ => return None,
        }
    }
    found
}

fn pair(body: &Body, incoming: &[usize], entry: Label) -> Option<[Window; 2]> {
    let Exit::Jump(head) = body.blocks[entry].end else {
        return None;
    };
    let full = window(body, incoming, head, true)?;
    if full.latch == entry {
        return None;
    }
    let mut small = full.next;
    let bridge = &body.blocks[small];
    if let Exit::Jump(to) = bridge.end {
        if small == 0 || incoming[small] != 1 || !copies(bridge) {
            return None;
        }
        small = to;
    }
    let tail = window(body, incoming, small, false)?;
    (tail.plan == full.plan).then_some([full, tail])
}

pub(super) fn place(
    body: &mut Body,
    order: &[Label],
    incoming: &[usize],
) -> BTreeMap<Label, Score> {
    let mut setups = BTreeMap::new();
    for &entry in order {
        let Some(windows) = pair(body, incoming, entry) else {
            continue;
        };
        setups.insert(entry, windows[0].plan);
        for w in windows {
            let Inst::Set(_, Expr::Tally { test, .. }) = &mut body.blocks[w.latch].ops[w.tally]
            else {
                unreachable!()
            };
            *test = ByteTest::Prepared(w.plan);
        }
    }
    setups
}

#[test]
fn every_entry_must_pass_the_setup_without_clobbering_the_rows() {
    fn placements(mut body: Body) -> BTreeMap<Label, Score> {
        let order = body.order();
        let mut incoming = vec![0; body.blocks.len()];
        for &i in &order {
            for j in body.blocks[i].end.targets() {
                incoming[j] += 1;
            }
        }
        place(&mut body, &order, &incoming)
    }

    let score = |amount| {
        Score::select(&std::array::from_fn(|i| {
            if i < 16 && i % 2 == 0 {
                amount
            } else {
                0
            }
        }))
        .unwrap()
    };
    let mut body = Body::new("tables", false);
    body.blocks.resize(8, Block::default());
    let test = Test(Cc::Ne, body.argument(), Num(0));
    let plan = score(2);
    for (head, wide) in [(2, true), (5, false)] {
        body.blocks[head - 1].end = Exit::Jump(head);
        body.blocks[head].end = Exit::If(test, head + 1, head + 2);
        body.at = head + 1;
        body.value(Expr::Tally {
            base: test.1,
            test: ByteTest::Class(Mapping::Score(plan)),
            wide,
        });
        body.end(Exit::Jump(head));
    }
    body.blocks[0].end = Exit::Jump(1);
    body.at = 1;
    body.call("prior", vec![], &[]);
    let expected = BTreeMap::from([(1, plan)]);
    assert_eq!(placements(body.clone()), expected);

    let mut direct = body.clone();
    direct.blocks[2].end = Exit::If(test, 3, 5);
    assert_eq!(placements(direct), expected);

    for label in 2..=6 {
        let mut bypass = body.clone();
        bypass.blocks[0].end = Exit::If(test, 1, label);
        assert!(placements(bypass).is_empty());

        let mut clobbered = body.clone();
        clobbered.at = label;
        clobbered.call("replace", vec![], &[]);
        assert!(placements(clobbered).is_empty());
    }
    let Inst::Set(_, Expr::Tally { test, .. }) = &mut body.blocks[6].ops[0] else {
        unreachable!()
    };
    *test = ByteTest::Class(Mapping::Score(score(3)));
    assert!(placements(body).is_empty());
}
