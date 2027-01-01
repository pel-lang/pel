use pel_compiler::{build, contracts, ir::Op, proposal};

fn project(src: &str) -> Result<String, String> {
    let m = build(src).unwrap();
    contracts::exact_result(&m.graphs[m.find("apply").unwrap()], 0)
}

const SOURCE: &str = "pub fn apply(a: &[usize], dst: &mut [usize], n: usize, j: usize) -> usize
    requires n <= a.len(), dst.len() >= n
    ensures result <= a.len()
{
    for i in 0..n { let v = a[i]; dst[i] = v ^ j; }
    return n;
}";

#[test]
fn an_entry_constraint_cannot_replace_a_postcondition() {
    let source = "pub fn apply(dst:&mut[u64], n:usize)->usize
        requires n <= dst.len(), forall j in 0..n: dst[j] == 0
        { for i in 0..n {dst[i]=0;} return n; }";
    let prefix = "forall j in 0..n: dst[j] == 0";
    let page = project(source).unwrap();
    let (entry, exit) = page.split_once("ensures").unwrap();
    assert!(entry.contains(prefix), "{page}");
    assert!(exit.contains(prefix), "{page}");
    assert!(exit.contains("forall j in n..dst.len(): dst[j] == old(dst[j])"));
    assert!(proposal::from_policy(&page)
        .unwrap()
        .contains("dst[i] = 0;"));
    let stated = source.replace("{ for", &format!("ensures {prefix} {{ for"));
    assert_eq!(project(&stated).unwrap().matches(prefix).count(), 2);
    let changed = project(&source.replace("dst[i]=0", "dst[i]=1")).unwrap();
    let (before, after) = changed.split_once("ensures").unwrap();
    assert_eq!(before, entry);
    assert!(!after.contains(prefix));
    assert!(after.contains("forall j in 0..n: dst[j] == 1"));
}

#[test]
fn repeated_reads_share_only_their_postcondition() {
    let page = project(
        "pub fn apply(a:&[u8], i:usize)->usize
        requires i < a.len() { return a[i] | a[i]; }",
    )
    .unwrap();
    let (entry, exit) = page.split_once("ensures").unwrap();
    assert_eq!(entry.matches("i < a.len()").count(), 1);
    assert_eq!(exit.matches("i < a.len()").count(), 1);
    assert!(exit.contains("result == a[i] | a[i]"));
    let tested = project(
        "pub fn apply(a:&[u8], i:usize)->usize
         requires a[i] > 0 { return i; }",
    )
    .unwrap();
    let (entry, exit) = tested.split_once("ensures").unwrap();
    assert!(entry.contains("a[i] > 0"));
    assert!(!exit.contains("a[i] > 0"));
    assert!(exit.contains("i < a.len()"));
}

#[test]
fn preserve_the_declared_bounds_and_all_unwritten_cells() {
    let page = project(SOURCE).unwrap();
    assert!(page.contains("requires n <= a.len(), dst.len() >= n\n"));
    assert!(page.contains("ensures result <= a.len(), result == n,"));
    assert!(page.contains("forall jj in 0..n: dst[jj] == a[jj] ^ j,"));
    assert!(page.contains("forall jj in n..dst.len(): dst[jj] == old(dst[jj]);"));
    let guide = proposal::from_policy(&page).unwrap();
    for text in [
        "ensures result <= a.len()",
        "forall jj in n..dst.len(): dst[jj] == old(dst[jj])",
        "forall j_ in 0..i: dst[j_] == a[j_] ^ j",
        "forall j_ in i..dst.len(): dst[j_] == old(dst[j_])",
        "dst[i] = a[i] ^ j;",
    ] {
        assert!(guide.contains(text), "{guide}");
    }
    let changed = SOURCE.replace("v ^ j", "v | j");
    assert_ne!(project(&changed).unwrap(), page);
    let plain = SOURCE.replace("ensures result <= a.len()", "");
    assert_eq!(
        project(&plain).unwrap(),
        page.replace("result <= a.len(), ", "")
    );
}

#[test]
fn only_the_original_element_is_visible_on_the_right() {
    let src = SOURCE.replace("v ^ j", "(dst[i] ^ v).wrapping_add(j)");
    let page = project(&src).unwrap();
    assert!(page.contains("dst[jj] == (old(dst[jj]) ^ a[jj]).wrapping_add(j)"));
    let guide = proposal::from_policy(&page).unwrap();
    assert!(guide.contains("dst[i] = (dst[i] ^ a[i]).wrapping_add(j);"));
    assert!(guide.contains("dst[j_] == (old(dst[j_]) ^ a[j_]).wrapping_add(j)"));
    for (from, to) in [
        ("old(dst[jj]) ^", "old(dst[0]) ^"),
        ("old(dst[jj]) ^", "dst[jj] ^"),
        ("in n..dst.len()", "in n+1..dst.len()"),
        ("in 0..n", "in 1..n"),
        ("result == n", "result <= n"),
    ] {
        assert!(
            proposal::from_policy(&page.replace(from, to)).is_err(),
            "{to}"
        );
    }
}

#[test]
fn full_extent_fills_and_checked_lane_widths() {
    for bits in [8, 16, 32, 64] {
        let source = format!(
            "pub fn apply(dst:&mut[u{bits}])->usize {{
            for i in 0..dst.len() {{dst[i]=23;}}
            return dst.len();
        }}"
        );
        let page = project(&source).unwrap();
        assert!(page.contains("forall j in 0..dst.len(): dst[j] == 23"));
        assert!(page.contains("forall j in dst.len()..dst.len(): dst[j] == old(dst[j])"));
        assert!(!page.contains("requires"));
    }
    let src = "pub fn apply(x:&[u8], out:&mut[u8])->usize requires x.len() <= out.len() {
        for i in 0..x.len() {out[i]=x[i]^31;} return x.len();
    }";
    assert!(project(src).unwrap().contains("out[j] == x[j] ^ 31"));
    assert!(project(&src.replace("^31", "^256")).is_err());
    let masked = src.replace("x:&[u8]", "x:&[u64]").replace("^31", "&255");
    assert!(project(&masked).unwrap().contains("out[j] == x[j] & 255"));
    assert!(project(&masked.replace("&255", "")).is_err());
}

#[test]
fn a_runtime_fill_tracks_its_element_input_and_full_frame() {
    let source = "pub fn apply(j:u8, dst:&mut[u8], n:usize)->usize
        requires n <= dst.len()
        { for i in 0..n {let sample = j; dst[i]=sample;} return n; }";
    for kind in ["u8", "u16", "u32"] {
        let page = project(&source.replace("u8", kind)).unwrap();
        let expected = format!(
            "fn apply(j: {kind}, dst: &mut [{kind}], n: usize) -> usize
    stack 0
    requires n <= dst.len()
    ensures result == n,
        forall jj in 0..n: dst[jj] == j,
        forall jj in n..dst.len(): dst[jj] == old(dst[jj]);
"
        );
        assert_eq!(page, expected);
        let witness = proposal::from_policy(&page).unwrap();
        assert!(witness.contains("dst[i] = j;"), "{witness}");
    }
    for (from, to) in [
        ("requires n <= dst.len()", ""),
        ("return n", "return dst.len()"),
        ("dst[i]=sample", "dst[i]=sample; dst[i]=0"),
        ("j:u8", "j:u16"),
        ("0..n", "1..n"),
    ] {
        let changed = source.replace(from, to);
        assert!(project(&changed).is_err(), "{changed}");
    }
}

const SHIFT: &str = "const BASE: usize = 91;
pub fn apply(samples: &mut [u8]) -> usize
    requires forall p in 0..samples.len(): samples[p] >= BASE
{
    for k in 0..samples.len() { samples[k] = samples[k] - BASE; }
    return samples.len();
}";

#[test]
fn a_bounded_byte_update_keeps_the_declared_domain() {
    let expected = "fn apply(samples: &mut [u8]) -> usize
    stack 0
    requires forall p in 0..samples.len(): samples[p] >= 91
    ensures result == samples.len(),
        forall j in 0..samples.len(): samples[j] == old(samples[j]) - 91;
";
    let module = build(SHIFT).unwrap();
    let id = module.find("apply").unwrap();
    assert!(contracts::page(&module.graphs[id], 0).is_err());
    assert!(contracts::entry(&module, id, "another", true).is_err());
    assert_eq!(contracts::program_page(&module, id, 0).unwrap(), expected);
    assert_eq!(project(SHIFT).unwrap(), expected);
    let local = SHIFT.replace(
        "samples[k] = samples[k] - BASE",
        "let before = samples[k]; samples[k] = before - BASE",
    );
    assert_eq!(project(&local).unwrap(), expected);
    for (test, rhs, goal) in [
        (
            "samples[p] <= 164",
            "samples[k] + BASE",
            "old(samples[j]) + 91",
        ),
        (
            "165 > samples[p]",
            "91 + samples[k]",
            "91 + old(samples[j])",
        ),
        ("90 < samples[p]", "samples[k] - 40", "old(samples[j]) - 40"),
        (
            "samples[p] == 0",
            "samples[k] + 255",
            "old(samples[j]) + 255",
        ),
        (
            "samples[p] == 255",
            "samples[k] - 255",
            "old(samples[j]) - 255",
        ),
    ] {
        let source = SHIFT
            .replace("samples[p] >= BASE", test)
            .replace("samples[k] - BASE", rhs);
        assert_eq!(
            project(&source).unwrap(),
            expected
                .replace("samples[p] >= 91", test)
                .replace("old(samples[j]) - 91", goal)
        );
    }
}

#[test]
fn a_byte_bound_must_cover_every_access_and_exclude_every_trap() {
    for (from, to) in [
        (
            "requires forall p in 0..samples.len(): samples[p] >= BASE",
            "",
        ),
        ("0..samples.len():", "1..samples.len():"),
        ("0..samples.len():", "0..1:"),
        ("samples[p]", "samples[0]"),
        (">= BASE", ">= 90"),
        (">= BASE", "<= 91"),
        (">= BASE", ">= 256"),
        (">= BASE", ">= BASE || samples[p] == 0"),
        ("samples[k] - BASE", "samples[0] - BASE"),
        ("samples[k] - BASE", "samples[k] - 92"),
        ("samples[k] - BASE", "BASE - samples[k]"),
        ("samples[k] - BASE", "samples[k] + BASE"),
        ("samples[k] - BASE", "samples[k] + 256"),
        (
            "samples[k] =",
            "let ignored = samples[k] - 92; samples[k] =",
        ),
        ("samples[k] =", "samples[k] = 0; samples[k] ="),
        ("return samples.len();", "return 0;"),
    ] {
        let changed = SHIFT.replace(from, to);
        assert!(project(&changed).is_err(), "{changed}");
    }
    let overflow = SHIFT
        .replace(">= BASE", "<= 165")
        .replace("- BASE", "+ BASE");
    assert!(project(&overflow).is_err());
    assert!(project(&overflow.replace("<= 165", "< 165")).is_ok());
}

#[test]
fn no_unaccounted_access_or_effect_is_projected() {
    for (from, to) in [
        ("dst.len() >= n", "dst.len() >= 0"),
        ("n <= a.len()", "n >= a.len()"),
        ("n <= a.len()", "n <= a.len() || n == 5"),
        ("a[i]", "a[0]"),
        ("a[i]", "a[i + 1]"),
        ("a[i]", "dst[n]"),
        ("a[i]", "a[i..][0]"),
        ("a[i]", "a[i] / j"),
        ("a[i]", "a[i] + j"),
        ("dst[i]", "dst[j]"),
        ("dst[i]", "dst[i+1]"),
        ("let v", "let ignored=a[n]; let v"),
        ("let v", "let ignored=j+1; let v"),
        ("let v", "if i == j {break;} let v"),
        ("let v", "if i == j {continue;} let v"),
        ("let v", "if i == j {return i;} let v"),
        ("let v", "dst[i]=0; let v"),
        ("0..n", "1..n"),
        ("for i", "dst[0]=0; for i"),
        (
            "for i in 0..n {",
            "let mut prefix=0; for i in 0..n {prefix=i;",
        ),
        ("return n;", "dst[0]=0; return n;"),
        ("return n;", "return a.len();"),
        ("return n;", "for k in 0..n { dst[k]=k; } return n;"),
        ("a: &[usize]", "a: &mut [usize]"),
        ("let v = a[i]; dst[i] = v ^ j;", "let ignored = a[i];"),
    ] {
        let updated = SOURCE.replace(from, to);
        assert!(project(&updated).is_err(), "{updated}");
    }
    let call = format!(
        "fn mix(v:usize)->usize {{return v;}} {}",
        SOURCE.replace("v ^ j", "mix(v)")
    );
    assert!(project(&call).is_err());
}

#[test]
fn the_written_lane_must_match_the_checked_cell() {
    for edit in 0..3 {
        let mut module = build(SOURCE).unwrap();
        let g = &mut module.graphs[0];
        for step in g.blocks.iter_mut().flat_map(|b| &mut b.steps) {
            match &mut step.op {
                Op::Write(_, lane, _) if edit == 0 => lane.offset = 1,
                Op::Locate(_, _, access) if edit == 1 && access.write => access.extent = 2,
                Op::Write(cell, _, _) if edit == 2 => *cell = 0,
                _ => {}
            }
        }
        assert!(contracts::exact_result(g, 0).is_err());
    }
}

const FORWARD: &str = "pub fn apply(dst: &mut [u8], base: usize, n: usize) -> usize
    requires base <= dst.len(), n <= dst.len() - base
{
    for i in 0..n { dst[i] = dst[base + i]; }
    return n;
}";

#[test]
fn a_bounded_forward_read_is_in_the_untouched_suffix() {
    for (expr, expected) in [("base + i", "base + j"), ("i + base", "j + base")] {
        let page = project(&FORWARD.replace("base + i", expr)).unwrap();
        assert!(
            page.contains(&format!("dst[j] == old(dst[{expected}])")),
            "{page}"
        );
        assert!(
            page.contains("forall j in n..dst.len(): dst[j] == old(dst[j])"),
            "{page}"
        );
        let guide = proposal::from_policy(&page).unwrap();
        assert!(guide.contains(&format!("dst[i] = dst[{expr}];")), "{guide}");
        assert!(guide.contains("old(dst["), "{guide}");
    }
    let direct = FORWARD.replace(
        "base <= dst.len(), n <= dst.len() - base",
        "base + n <= dst.len()",
    );
    assert!(project(&direct).is_ok());
    let separate = "pub fn apply(src:&[u8], dst:&mut [u8], base:usize, n:usize)->usize
       requires n <= dst.len(), base <= src.len(), n <= src.len() - base
       {for i in 0..n {dst[i] = src[base + i];} return n;}";
    assert!(project(separate)
        .unwrap()
        .contains("dst[j] == src[base + j]"));
    assert!(project(&separate.replace("src.len()", "dst.len()")).is_err());
    assert!(project(&separate.replace("n <= dst.len(), ", "")).is_err());
}

#[test]
fn offset_updates_must_cover_all_accesses_and_preserve_the_written_prefix() {
    for (from, to) in [
        ("base <= dst.len(), ", ""),
        ("n <= dst.len() - base", "n <= dst.len()"),
        (
            "n <= dst.len() - base",
            "n == base || n <= dst.len() - base",
        ),
        ("base + i", "base.wrapping_add(i)"),
        ("base + i", "i - base"),
        ("base + i", "base - i"),
        ("base + i", "i + i"),
        ("dst[i] =", "dst[base+i] ="),
        ("dst[i] =", "dst[0] = 0; dst[i] ="),
    ] {
        let changed = FORWARD.replace(from, to);
        assert!(project(&changed).is_err(), "{changed}");
    }
    let page = project(FORWARD).unwrap();
    for other in ["dst[base + j]", "old(dst[base])", "old(dst[j-base])"] {
        assert!(
            proposal::from_policy(&page.replace("old(dst[base + j])", other)).is_err(),
            "{other}"
        );
    }
}
