use pel_core::{parse::module::select, route, Goal, Route};

const PAGE: &str = "layout Page {
    check: u32, number: u32, stamp: u32,
    kind: u8, level: u8, count: u16,
    top: u16, skip: u16 at 20,
    child: u64 at 24,
}
";

fn image(src: &str) -> Result<Vec<u8>, String> {
    match route(src, Goal::Image)? {
        Route::Tree(model) => Ok(pel_core::arm::bytes(&pel_core::arm::compile(&model)?)),
        Route::Graph(unit) => Ok(unit.image.clone()),
    }
}

fn wrong(src: &str) -> String {
    image(&format!("{PAGE}{src}")).unwrap_err()
}

#[test]
fn a_field_is_the_read_at_its_offset() {
    let named = "fn bump(p: &mut [u8], at: usize, n: usize) -> usize
        requires at + Page::SIZE <= p.len(), p.len() <= 1000000
        ensures Page::at(p, at).child == old(Page::at(p, at).child)
    {
        let page = Page::at(p, at);
        let mut i = 0;
        while i < n
            invariant i <= n, page.child == old(p.read_u64_le(at + Page::child))
        {
            if page.count > 9 { return page.stamp; }
            page.count = page.count + 1;
            page.level = 3;
            Page::at(p, at).skip = 7;
            i = i + 1;
        }
        return Page::at(p, 0).kind;
    }";
    let plain = "fn bump(p: &mut [u8], at: usize, n: usize) -> usize
        requires at + 32 <= p.len(), p.len() <= 1000000
        ensures p.read_u64_le(at + 24) == old(p.read_u64_le(at + 24))
    {
        let mut i = 0;
        while i < n
            invariant i <= n, p.read_u64_le(at + 24) == old(p.read_u64_le(at + 24))
        {
            if p.read_u16_le(at + 14) > 9 { return p.read_u32_le(at + 8); }
            p.write_u16_le(at + 14, p.read_u16_le(at + 14) + 1);
            p[at + 13] = 3;
            p.write_u16_le(at + 20, 7);
            i = i + 1;
        }
        return p[12];
    }";
    assert_eq!(
        image(&format!("{PAGE}{named}")).unwrap(),
        image(plain).unwrap()
    );
}

#[test]
fn layouts_refuse_overlap() {
    for (fields, message) in [
        (
            "a: u32, b: u16 at 2",
            "'L.b' at 2 overlaps 'L.a', which ends at 4",
        ),
        ("a: u8, a: u8", "duplicate field 'a'"),
        ("", "'L' has no field"),
        ("at: u8", "cannot be named 'at'"),
        ("a: usize", "cannot have the type 'usize'"),
        ("a: u8 at 4294967296", "'L' is too large"),
    ] {
        let src = format!("layout L {{ {fields} }} fn f(p: &[u8]) -> usize {{ return 0; }}");
        let found = image(&src).unwrap_err();
        assert!(found.contains(message), "{fields}: {found}");
    }
    assert!(wrong("struct Page { a: u8 } fn f() -> usize { return 0; }")
        .contains("duplicate type 'Page'"));
}

#[test]
fn views_name_their_faults() {
    for (body, message) in [
        ("return Page::at(p).size;", "'Page' has no field 'size'"),
        ("return Page::size;", "'Page' has no field 'size'"),
        ("return Page::at(p, 0);", "name a field of 'Page'"),
        (
            "let h = Page::at(p, 0); return h;",
            "name a field of 'Page'",
        ),
        (
            "let mut h = Page::at(p, 0); return h.kind;",
            "write 'let h'",
        ),
        (
            "return Page::at(w, 0).kind;",
            "needs a slice of bytes, found 'w'",
        ),
        (
            "return Page::at(q, 0).kind;",
            "needs a slice of bytes, found 'q'",
        ),
        ("Page::at(p, 0).kind = 1; return 0;", "not a writable range"),
    ] {
        let found = wrong(&format!(
            "fn f(p: &[u8], w: &[u64]) -> usize requires p.len() > 99 {{ {body} }}"
        ));
        assert!(found.contains(message), "{body}: {found}");
    }
}

#[test]
fn a_view_keeps_its_place() {
    let head = "fn f(p: &[u8], n: usize) -> usize requires p.len() > 99, n < 9 {";
    let moved = format!(
        "{PAGE}{head} let mut a = n; let h = Page::at(p, a); a = a + 8; return h.kind + a; }}"
    );
    let plain = format!("{head} let mut a = n; let b = a; a = a + 8; return p[b + 12] + a; }}");
    assert_eq!(image(&moved).unwrap(), image(&plain).unwrap());
}

#[test]
fn names_of_layouts_do_not_meet_functions() {
    let store = format!(
        "{PAGE}fn at(x: usize) -> usize {{ return x; }}
        fn kind(p: &[u8]) -> usize requires p.len() > 99 {{ return Page::at(p, at(1)).kind; }}"
    );
    let main = "use store;
        fn at(x: usize) -> usize { return x + 1; }
        pub fn f(p: &[u8]) -> usize requires p.len() > 99 { return kind(p) + at(0) + Page::level; }";
    let chosen = select(main, "f", &[&store]).unwrap();
    assert!(
        chosen.contains("Page::at(p, at_in_store(1)).kind"),
        "{chosen}"
    );
    image(&chosen).unwrap();
}

#[test]
fn a_layout_names_cells() {
    let named = "layout State: u32 { size, room, held: [5], last, free at 12 }
    const CELLS: usize = State::SIZE;
    fn f(t: &mut [u32], c: usize, i: usize) -> usize
        requires c <= 1000, c + CELLS <= t.len(), i < 5
        ensures State::at(t, c).size == old(State::at(t, c).size)
    {
        let state = State::at(t, c);
        state.last = 1;
        t[c + State::held + i] = 2;
        while state.room > 9 { state.room = state.room - 1; }
        return state.free;
    }";
    let plain = "fn f(t: &mut [u32], c: usize, i: usize) -> usize
        requires c <= 1000, c + 13 <= t.len(), i < 5
        ensures t[c] == old(t[c])
    {
        t[c + 7] = 1;
        t[c + 2 + i] = 2;
        while t[c + 1] > 9 { t[c + 1] = t[c + 1] - 1; }
        return t[c + 12];
    }";
    assert_eq!(image(named).unwrap(), image(plain).unwrap());
    for (old, new, message) in [
        (
            "state.last",
            "state.held",
            "'State.held' has several parts, its place is 'State::held'",
        ),
        (
            "&mut [u32]",
            "&mut [u64]",
            "needs a slice of u32, found 't'",
        ),
        ("[5]", "[0]", "cannot be empty"),
        (
            "at 12",
            "at 7",
            "'State.free' at 7 overlaps 'State.last', which ends at 8",
        ),
    ] {
        let found = image(&named.replace(old, new)).unwrap_err();
        assert!(found.contains(message), "{found}");
    }
}

#[test]
fn an_inner_view_may_repeat_a_name() {
    let named = "fn f(p: &mut [u8], a: usize, b: usize) -> usize
        requires a <= 1000, b <= 1000, a + 32 <= p.len(), b + 32 <= p.len()
    {
        let page = Page::at(p, a);
        if page.kind == 1 {
            let page = Page::at(p, b);
            page.level = 2;
        }
        if page.level == 3 { let page = 7; return page; }
        return page.count;
    }";
    let plain = "fn f(p: &mut [u8], a: usize, b: usize) -> usize
        requires a <= 1000, b <= 1000, a + 32 <= p.len(), b + 32 <= p.len()
    {
        if p[a + 12] == 1 { p[b + 13] = 2; }
        if p[a + 13] == 3 { return 7; }
        return p.read_u16_le(a + 14);
    }";
    let named = image(&format!("{PAGE}{named}")).unwrap();
    assert_eq!(named, image(plain).unwrap());
}

#[test]
fn a_layout_may_stand_after_its_use() {
    let source = "const ROOM: usize = 2 * Pair::SIZE;
    fn f(p: &mut [u8]) -> usize requires p.len() >= ROOM { return Pair::at(p, 6).right; }
    layout Pair { left: u16, right: u32 }";
    let plain = "fn f(p: &mut [u8]) -> usize requires p.len() >= 12 { return p.read_u32_le(8); }";
    let chosen = select(&source.replace("fn f", "pub fn f"), "f", &[]).unwrap();
    assert_eq!(image(&chosen).unwrap(), image(plain).unwrap());
}

#[test]
fn a_field_in_the_order_of_the_wire() {
    let head =
        "layout Segment { source: u16be, target: u16be, position: u32be, stamp: u64be, sum: u16 }";
    let named = "fn f(p: &mut [u8], at: usize, n: usize) -> usize
        requires at <= 1000, at + Segment::SIZE <= p.len(), n < 65536
    {
        let s = Segment::at(p, at);
        s.target = n;
        s.source = 80;
        s.stamp = s.stamp;
        return s.position + s.source + s.sum;
    }";
    let plain = "fn f(p: &mut [u8], at: usize, n: usize) -> usize
        requires at <= 1000, at + 18 <= p.len(), n < 65536
    {
        p.write_u16_le(at + 2, n.swap_bytes() >> 48);
        p.write_u16_le(at, 20480);
        p.write_u64_le(at + 8, p.read_u64_le(at + 8).swap_bytes().swap_bytes());
        return (p.read_u32_le(at + 4).swap_bytes() >> 32) + (p.read_u16_le(at).swap_bytes() >> 48) + p.read_u16_le(at + 16);
    }";
    assert_eq!(
        image(&format!("{head}{named}")).unwrap(),
        image(plain).unwrap()
    );
}
