use pel_core::arm::{bytes, Gate, Insn::*};
use pel_core::flow::adopt;
use pel_core::model::Size;
use pel_core::{route, Goal, Route};

#[test]
fn a_masked_word_compares_the_original_bytes_at_a_variable_offset() {
    let image = bytes(&[
        Load(0, 0, 2, Size::Word),
        Masked(Gate::And, 0, 0, 0xdfdfdfdfdfdfdfdf),
        Movz(13, 0x4950),
        Movk(13, 1, 0x474e),
        Cmp(0, 13),
        Select(0, 31, 31, 1, true),
        Ret,
    ]);
    adopt::give(image.clone());
    adopt::turn(adopt::SHAPES[0]);
    let src = "spec fn matches(s: &[u8], p: usize) -> bool {
        (s[p] & 0xdf) == 80 && (s[p+1] & 0xdf) == 73 &&
        (s[p+2] & 0xdf) == 78 && (s[p+3] & 0xdf) == 71
    }
    fn test(s: &[u8], p: usize) -> bool
        requires p <= s.len(), s.len() - p >= 4
        ensures result == matches(s, p)
    { return false; }";
    let proves = |src: &str| matches!(route(src, Goal::Proof), Ok(Route::Graph(unit)) if unit.image == image && unit.whole());
    assert!(proves(src));
    assert!(!proves(&src.replacen("0xdf", "0xde", 1)));
    assert!(!proves(&src.replace("p+3", "p+2")));
    let fields = "fn test(s: &[u8], p: usize) -> bool
        requires p <= s.len(), s.len() - p >= 4
        ensures (s[p: le u32] & 0xdfdfdfdfdfdfdfdf) == 0x474e4950 ==> result == true,
                (s[p: le u32] & 0xdfdfdfdfdfdfdfdf) != 0x474e4950 ==> result == false
    { return false; }";
    assert!(proves(fields));
    assert!(!proves(&fields.replace("0x474e4950", "0x474e4951")));
}
