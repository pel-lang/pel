use pel_logic::{Diagram, Id, Node, Op, Projection, FULL, ZERO};

fn evaluate(d: &Diagram, mut id: Id, values: &[u64]) -> u64 {
    let mut active = u64::MAX;
    let mut result = 0;
    loop {
        match d.node(id) {
            Node::Mask(m) => return result | (m & active),
            Node::Branch { var, no, yes } => {
                let select = values[var];
                result |= active & !select & evaluate(d, no, values);
                active &= select;
                id = yes;
            }
        }
    }
}

#[test]
fn equivalent_terms_share_decisions_and_project_over_remaining_support() {
    let mut d = Diagram::new(1024);
    let [a, b, c] = [0, 1, 2].map(|i| d.input(i).unwrap());
    let ab = d.apply(Op::And, a, b).unwrap();
    let ac = d.apply(Op::And, a, c).unwrap();
    let xy = d.apply(Op::Xor, ab, ac).unwrap();
    let bc = d.apply(Op::Xor, b, c).unwrap();
    assert_eq!(d.apply(Op::And, a, bc), Some(xy));
    assert_eq!(d.support(xy), 7);
    assert_eq!(d.project(xy, 1, Projection::Any), Some(bc));
    assert_eq!(d.project(xy, 1, Projection::All), Some(ZERO));
    assert_eq!(d.project(xy, 1, Projection::Clear), Some(ZERO));
    assert_eq!(d.project(xy, 6, Projection::Any), Some(a));
    assert_eq!(d.project(xy, 7, Projection::Any), Some(FULL));
    assert_eq!(d.project(xy, 4, Projection::Clear), Some(ab));
}

#[test]
fn diagram_steps_and_masked_projection_agree_with_all_valuations() {
    let mut d = Diagram::new(65536);
    let inputs = [0, 1, 2, 3].map(|i| d.input(i).unwrap());
    let mut root = d.mask(0x9249_2492_4924_9249).unwrap();
    for i in 0..12 {
        root = d
            .apply([Op::And, Op::Or, Op::Xor][i % 3], root, inputs[i % 4])
            .unwrap();
    }
    let mut values = (0..16)
        .map(|k| {
            inputs.map(|id| {
                if k & (1 << d.top(id)) != 0 {
                    u64::MAX
                } else {
                    0
                }
            })
        })
        .collect::<Vec<_>>();
    for mask in 0u64..16 {
        let any = d.project(root, mask, Projection::Any).unwrap();
        let all = d.project(root, mask, Projection::All).unwrap();
        let clear = d.project(root, mask, Projection::Clear).unwrap();
        for (i, row) in values.iter().enumerate() {
            let free = (0..16)
                .filter(|j| (i ^ j) & !(mask as usize) == 0)
                .map(|j| evaluate(&d, root, &values[j]));
            assert_eq!(evaluate(&d, any, row), free.clone().fold(0, |a, b| a | b));
            assert_eq!(evaluate(&d, all, row), free.fold(u64::MAX, |a, b| a & b));
            assert_eq!(
                evaluate(&d, clear, row),
                evaluate(&d, root, &values[i & !(mask as usize)])
            );
        }
    }
    values.push([13, 65422, 0x70102123456789, 31]);
    for row in values {
        for step in d.steps() {
            let (x, y) = (evaluate(&d, step.x, &row), evaluate(&d, step.y, &row));
            let expected = match step.op {
                Op::And => x & y,
                Op::Or => x | y,
                Op::Xor => x ^ y,
            };
            assert_eq!(evaluate(&d, step.result, &row), expected);
        }
    }
}

#[test]
fn budget_exhaustion_cannot_alias_existing_nodes() {
    let mut d = Diagram::new(4);
    let x = d.input(63).unwrap();
    let y = d.input(0).unwrap();
    assert_eq!(d.input(64), None);
    assert_eq!(d.input(62), None);
    assert_eq!(d.apply(Op::And, x, y), None);
    assert_eq!(d.size(), 4);
    assert_eq!(d.input(63), Some(x));
    assert_eq!(d.support(x), 1 << 63);
}
