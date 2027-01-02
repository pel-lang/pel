use super::*;
use crate::calling::{Abi, Moves};
use std::collections::{BTreeSet, VecDeque};

fn inspect(module: &Module, index: usize, abi: Abi) -> (usize, usize, usize) {
    let m = &module.memory;
    let g = &module.graphs[index];
    let params = module
        .graphs
        .iter()
        .map(|g| Parameters::new(&g.sig, m, abi))
        .collect::<Vec<_>>();
    let mut plan = Plan::new(module, index, &params, abi).unwrap();
    let boundary = &params[index];
    let cleanup = Cleanup::new(g, m, boundary, &mut plan);
    let moves = Moves::plan(g, m, boundary, &mut plan);
    let physical = |mut p: Slot| {
        while let Some(q) = moves.from(p) {
            assert!(q < p);
            p = q;
        }
        if let Some(out) = moves.out(p) {
            if let Some(id) = boundary.output {
                return (0, 0, m.frames[id].fields[out].2);
            }
            return (1, out, 0);
        }
        match location(boundary, &plan, p) {
            Location::Frame(root, off) => {
                assert!(plan.storage.contains_key(&root));
                (2, root, off)
            }
            Location::Formal(arg, off) => (3, arg, off),
            Location::Local => (4, p, 0),
        }
    };
    let check = |span: Range<Slot>| {
        assert!(!span.is_empty());
        let (tag, base, offset) = physical(span.start);
        let action = |p: Slot| {
            let Type::Buffer(unit) = g.places[p].ty else {
                panic!()
            };
            m.managed(unit)
        };
        for p in span.clone() {
            assert_eq!(action(p), action(span.start));
            assert_eq!(
                physical(p),
                (tag, base, offset + DESCRIPTOR * (p - span.start))
            );
        }
        span.rev()
    };
    let verify = |expected: &[Slot], actual: &[Slot], remaining: &[Slot]| {
        let mut touched = BTreeSet::new();
        let mut present = Vec::new();
        for &p in actual {
            let here = physical(p);
            assert!(touched.insert(here));
            assert!(remaining.iter().all(|&other| physical(other) != here));
            if expected.contains(&p) {
                present.push(p);
            } else {
                assert!(g.obligations.conditional.contains(p));
                assert_eq!(moves.from(p), None);
                assert_eq!(moves.out(p), None);
            }
        }
        assert_eq!(expected, present);
    };
    let mut queue = VecDeque::from([(0, Vec::<Slot>::new())]);
    let mut seen = BTreeSet::new();
    let mut paths = 0;
    while let Some((b, mut live)) = queue.pop_front() {
        if !seen.insert((b, live.clone())) {
            continue;
        }
        let block = &g.blocks[b];
        let mut owed = Vec::new();
        let mut actual = Vec::new();
        for (j, s) in block.steps.iter().enumerate() {
            if let Some(runs) = cleanup.locals.get(&(b, j)) {
                assert!(matches!(s.op, Op::Release(_)));
                actual.extend(runs.iter().rev().cloned().flat_map(check));
                paths += 1;
            }
            if !matches!(s.op, Op::Release(_)) {
                verify(&owed, &actual, &live);
                owed.clear();
                actual.clear();
            }
            match &s.op {
                Op::New(p) | Op::Adopt(p) | Op::Take(_, p) => live.push(*p),
                Op::Move(p, q) => {
                    live.retain(|x| x != p);
                    live.push(*q);
                }
                Op::Drop(p) | Op::Install(_, p) => live.retain(|x| x != p),
                Op::Release(p) => {
                    if live.contains(p) {
                        owed.push(*p);
                        live.retain(|x| x != p);
                    }
                }
                Op::Call(_, args) => {
                    for arg in args {
                        if let Actual::Transfer(p) = arg {
                            live.retain(|x| x != p);
                        }
                    }
                }
                Op::Publish(fields) => {
                    for field in fields {
                        if let Payload::Owner(p) = field {
                            live.retain(|x| x != p);
                        }
                    }
                }
                _ => {}
            }
            assert_eq!(
                live.iter()
                    .map(|&p| physical(p))
                    .collect::<BTreeSet<_>>()
                    .len(),
                live.len()
            );
        }
        verify(&owed, &actual, &live);
        match block.end {
            End::Jump(y) => queue.push_back((y, live)),
            End::Branch(_, y, n) => {
                queue.push_back((y, live.clone()));
                queue.push_back((n, live));
            }
            End::Return(..) | End::Fail(_) => {
                let mut edge = cleanup.exits.get(&b).copied();
                let mut actions = Vec::new();
                while let Some(to) = edge {
                    let tail = &cleanup.tails[to.id];
                    actions.extend(check(tail.first..tail.first + to.count));
                    assert!(tail.next.is_none_or(|x| x.id < to.id));
                    edge = tail.next;
                }
                live.reverse();
                verify(&live, &actions, &[]);
                paths += 1;
            }
            End::Open => panic!(),
        }
    }
    let indices = 0..g.places.len();
    let aliases = indices.clone().filter(|&p| moves.from(p).is_some()).count();
    let destinations = indices.filter(|&p| moves.out(p).is_some()).count();
    (paths, aliases, destinations)
}

#[test]
fn every_exit_expands_to_the_original_order() {
    let programs=[
        include_str!("../../../tests/scoped.pel").to_owned(),
        [include_str!("../../../programs/vector.pel"),include_str!("../../../tests/transfer.pel")].join("\n"),
        r#"
        struct Inner { children:Buffer[Inner] }
        struct Pack { a: Buffer[Inner], b:Buffer[Inner], c:Buffer[u8], d:Buffer[u32] }
        fn bundle(n:usize)->(Pack,error) with alloc {
            let v=Pack{a:allocate[Inner](n)?,b:allocate[Inner](1)?,c:allocate[u8](4)?,d:allocate[u32](2)?};
            if n==17 { fail 2; }
            return (move(v),0);
        }
        pub fn use_pack(n:usize)->(usize,error) with alloc {
            let p=bundle(n)?;
            let q=move(p);
            let x=move(q.b);
            if n==3 { fail 9; }
            return (x.len()+q.c.len(),0);
        }
        "#.to_owned(),
    ];
    for program in programs {
        let m = crate::build(&program).unwrap();
        for abi in [Abi::Fields, Abi::Mixed, Abi::Indirect] {
            let mut exits = 0;
            for id in 0..m.graphs.len() {
                let (n, aliases, reused) = inspect(&m, id, abi);
                exits += n;
                if m.graphs[id].symbol() == "pel_local.bundle" {
                    assert_eq!(aliases, 4);
                    assert_eq!(reused, if abi == Abi::Fields { 0 } else { 4 });
                }
            }
            assert!(exits >= 5);
        }
    }
}
