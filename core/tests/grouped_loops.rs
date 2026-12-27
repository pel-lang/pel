use pel_core::flow::adopt;
use pel_core::{parse, route, Goal, Route};

#[test]
fn one_memory_cut_covers_a_compiler_unroll_and_its_tail() {
    let source = "fn transfer(a: &[u8], b: &mut [u8]) -> usize
        requires a.len() <= b.len()
        changes b[0..a.len()]
        ensures result == a.len(), forall j in 0..a.len(): b[j] == a[j]
    {
        for i in 0..a.len()
            invariant forall j in 0..i: b[j] == a[j],
                forall j in i..b.len(): b[j] == old(b[j])
        {
            b[i] = a[i];
        }
        return a.len();
    }";
    let words = [
        0xb4000421, 0x92400428, 0xf100103f, 0x54000082, 0xd280000a, 0xb50002c8, 0x1400001b,
        0xd2800009, 0x927ef42a, 0xcb0a03ea, 0x9100044b, 0x9100040c, 0x385ff18d, 0x381ff16d,
        0x3940018d, 0x3900016d, 0x3940058d, 0x3900056d, 0x3940098d, 0x3900096d, 0xd1001129,
        0x9100116b, 0x9100118c, 0xeb09015f, 0x54fffe81, 0xcb0903ea, 0xb40000e8, 0x8b0a0049,
        0x8b0a000a, 0x3840154b, 0x3800152b, 0xf1000508, 0x54ffffa1, 0xaa0103e0, 0xd65f03c0,
    ];
    let image = words
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    adopt::give(image.clone());
    let function = parse::parse(source).unwrap();
    let draft = adopt::shapes(&function)
        .find_map(|shape| {
            adopt::turn(shape);
            match route(source, Goal::Proof) {
                Ok(Route::Graph(unit)) if unit.whole() => Some(unit),
                _ => None,
            }
        })
        .expect("a plan for both loops");
    assert_eq!(draft.image, image);
    let plans = draft.candidate.split("have group \"chunk ").skip(1);
    let counts = plans
        .map(|part| {
            let stores = part.split_once("apply chunk_start").unwrap().0;
            stores.matches("apply chunk_put").count()
        })
        .collect::<Vec<_>>();
    assert!(counts.contains(&4));
    assert!(counts.contains(&1));
    assert!(draft.candidate.contains("apply chunk_equal"));
}
