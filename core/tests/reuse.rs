use pel_core::flow::{fits, Entry};

const SOURCE: &str = r#"spec fn low(n: usize) -> bool { n >= 3 }
lemma first(n: usize) ensures n == n {}
fn count(s: &[u8]) -> usize { return s.len(); }
fn label() -> usize { return count(b"proof"); }
spec fn enough(n: usize) -> bool { low(n) }
lemma next(n: usize) ensures n == n { first(n); }
fn run(args: &[u8], tape: &mut [u8]) -> usize stack 512
    requires enough(tape.len()) == true
{
    return label();
}
"#;

#[test]
fn entry_revalidates_both_sides_of_the_text_table() {
    let mut previous = None;
    for (from, to, minimum) in [
        ("proof", "proof", 3),
        ("proof", "changed bytes", 3),
        (">= 3", ">= 5", 5),
        ("low(n)", "n >= 7", 7),
        ("first(n);", "first(true);", 0),
        ("n == n {}", "n == true {}", 0),
        ("proof", "proof", 3),
        ("enough(tape.len()) == true", "tape.len() >= 6", 6),
    ] {
        let source = SOURCE.replace(from, to);
        let entry = Entry::parse(&source, previous).unwrap();
        for room in [3, 6, 7] {
            let fresh = fits(&source, &[room]);
            let resumed = entry.fits(&[room]);
            assert_eq!(fresh, resumed, "{to}, room {room}");
            assert_eq!(resumed.is_ok(), minimum > 0 && room >= minimum);
        }
        previous = Some(entry);
    }
}
