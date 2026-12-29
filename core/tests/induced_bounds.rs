use pel_core::{behavior, route, Goal, Route};

fn accepted(src: &str) -> String {
    proved_against(src, src)
}

fn proved_against(src: &str, original: &str) -> String {
    let source = behavior(original).unwrap();
    let Route::Graph(ordinary) = route(original, Goal::Image).unwrap() else {
        panic!("expected an ordinary graph");
    };
    let Route::Graph(proof) = route(src, Goal::Execution).unwrap() else {
        panic!("expected an execution proof");
    };
    assert_eq!(proof.image, ordinary.image);
    assert_eq!(proof.reference, source.reference);
    assert_eq!(proof.demands, source.demands);
    assert!(proof.whole(), "{:?}", proof.lacking);
    proof.found
}

fn refused(src: &str, reason: &str) {
    behavior(src).unwrap();
    route(src, Goal::Image).unwrap();
    match route(src, Goal::Execution) {
        Ok(Route::Graph(unit)) => {
            assert!(!unit.whole());
            assert!(
                unit.lacking.iter().any(|(_, t)| t.contains(reason)),
                "{:?}",
                unit.lacking
            );
        }
        Err(e) => assert!(e.contains("cannot prove") && e.contains(reason), "{e}"),
        _ => panic!("expected an execution proof attempt"),
    }
}

#[test]
fn a_nonzero_residue_does_not_allow_a_partial_last_write() {
    let src = "fn offset(d: &mut [u8]) -> usize {
        if d.len() < 131 { return 0; }
        let mut i = 3;
        while i < 131 {
            d.write_u64_le(i, 42);
            i = i + 8;
        }
        return i;
    }";
    assert!(accepted(src).contains("i % 8 == 3"));
    refused(
        &src.replace("d.len() < 131", "d.len() < 130"),
        "i + 8 <= d.len()",
    );
}

#[test]
fn all_back_edges_must_preserve_alignment() {
    let src = "fn alternate(d: &mut [u8]) -> usize {
        if d.len() < 64 { return 0; }
        let mut i = 0;
        while i < 64 {
            let v = d.read_u64_le(i);
            if v == 0 {
                d[i] = 7;
                i = i + 8;
            }
            i = i + 8;
        }
        return i;
    }";
    assert!(accepted(src).contains("i % 8 == 0"));
    refused(&src.replacen("i + 8", "i + 7", 1), "i + 8 <= d.len()");
}

#[test]
fn output_rate_uses_the_longest_branch() {
    let src = "fn expand(s: &[u8], d: &mut [u8]) -> usize {
        if s.len() > d.len() / 2 { return 0; }
        let mut o = 0;
        for i in 0..s.len() {
            let x = s[i];
            d[o] = x;
            o = o + 1;
            if x == 10 { d[o] = 13; o = o + 1; }
        }
        return o;
    }";
    assert!(accepted(src).contains("o <= 2 * i"));
    refused(&src.replace("d.len() / 2", "d.len()"), "o + 1 < d.len()");
}

#[test]
fn opposing_counters_conserve_available_space() {
    let src = "fn back(d: &mut [u8]) -> usize {
        let mut left = d.len();
        let mut n = 0;
        while left > 0 {
            d[n] = 8;
            left = left - 1;
            n = n + 1;
        }
        return n;
    }";
    assert!(accepted(src).contains("n + left <= d.len()"));
    refused(&src.replace("n + 1", "n + 2"), "n < d.len()");
}

#[test]
fn a_byte_sum_needs_enough_arithmetic_headroom() {
    let check = "if s.len() > 65536 { return (0, 0); }";
    let src = "fn bucket(s: &[u8], stop: usize) -> (usize, usize) {
        if s.len() > 65536 { return (0, 0); }
        let mut i = 0;
        let mut total = 0;
        while i < s.len() {
            if s[i] == stop { return (total, i); }
            total = total + s[i];
            i = i + 1;
        }
        return (total, i);
    }";
    assert!(accepted(src).contains("total <= 255 * i"));
    refused(&src.replace(check, ""), "total + s[i]");
}

#[test]
fn a_chunk_loop_bounds_the_next_loops_shift_distance() {
    let src = "fn carry(data: &[u8]) -> (usize, usize) {
        let mut left = 0;
        let mut at = 0;
        while at + 4 <= data.len() {
            left = left ^ data.read_u32_le(at);
            at = at + 4;
        }
        let mut by = 0;
        let mut tail = 0;
        while at < data.len() {
            tail = tail | data[at] << by;
            by = by + 16;
            at = at + 1;
        }
        return (left, tail);
    }";
    assert!(accepted(src).contains("by + 16 * data.len() <= 16 * (at + 3)"));
    refused(&src.replace("by + 16", "by + 32"), "by <= 63");
}

#[test]
fn a_mask_can_bound_the_value_of_a_shift() {
    let src = "fn weights(s: &[u8], stop: usize) -> (usize, usize) {
        if s.len() > 1000000 { return (0, 0); }
        let mut i = 0;
        let mut v = 0;
        while i < s.len() {
            let b = s[i];
            if b == stop { return (v, i); }
            v = v + (1 << (b & 15) >> 1);
            i = i + 1;
        }
        return (v, i);
    }";
    assert!(accepted(src).contains("v <= 16384 * i"));
    refused(&src.replace("b & 15", "b & 127"), "s[i] % 128 <= 63");
}

#[test]
fn a_bounded_first_item_can_seed_a_sum() {
    let src = "fn seeded(s: &[u8], at: usize) -> (usize, usize) {
        if at >= s.len() || s.len() > 10000 { return (0, at); }
        let mut i = at;
        let mut sum = 17;
        let mut b = s[i];
        i = i + 1;
        sum = sum + b;
        while i < s.len() && b == 255 {
            b = s[i];
            i = i + 1;
            sum = sum + b;
        }
        return (sum, i);
    }";
    assert!(accepted(src).contains("sum <= 272 + 255 * i"));
    refused(&src.replace(" || s.len() > 10000", ""), "sum + s[i]");
}

#[test]
fn a_local_read_keeps_its_width_across_a_guard() {
    let src = "fn aliases(text: &[u16], end: usize) -> (usize, usize) {
        if end > 1000000 || end > text.len() { return (0, 0); }
        let mut where = 0;
        let mut score = 1;
        while where < end {
            let value = text[where];
            if value == 0 { return (score, where); }
            score = score + value;
            where = where + 1;
        }
        return (score, where);
    }";
    assert!(accepted(src).contains("score <= 1 + 65535 * where"));
    refused(&src.replace("end > 1000000 || ", ""), "score + text[where]");
}

#[test]
fn compression_loops_keep_their_claims_without_local_bounds() {
    let lz4 = include_str!("../examples/lz4.pel");
    let zstd = include_str!("../examples/zstd.pel");
    let bounds = |module, name, imports: &[&str]| {
        let src = pel_core::parse::module::project(module, name, imports).unwrap();
        let plain = src
            .split_inclusive('\n')
            .map(|line| {
                if line.trim_start().starts_with("invariant ") {
                    "\n"
                } else {
                    line
                }
            })
            .collect::<String>();
        assert_ne!(src, plain);
        proved_against(&plain, &src)
    };
    let found = bounds(lz4, "rush", &[]);
    assert!(found.contains("run <= 270 + 255 * p"));
    assert!(found.contains("size <= 274 + 255 * p"));
    assert!(bounds(zstd, "rank", &[lz4]).contains("sum <= 16384 * k"));
}

#[test]
fn restores_the_pending_byte_after_every_other_write() {
    let src = r"fn pair(data: &mut [u8]) -> usize {
        let mut have = false;
        let mut saved = 0;
        let mut out = 0;
        for i in 0..data.len() {
            let current = data[i];
            if have {
                data[out] = current;
                out += 1;
                data[out] = saved;
                out += 1;
                have = false;
            } else {
                saved = current;
                have = true;
            }
        }
        return out;
    }";
    assert!(accepted(src).contains("have == true ==> out < i"));
    refused(&src.replace("    have = false;", ""), "out < data.len()");
}

#[test]
fn keeps_the_output_bound_through_a_numeric_state() {
    let src = r"fn fold(data: &mut [u8]) -> usize {
        let mut pos = 0;
        let mut used = 0;
        let mut mode = 0;
        while pos < data.len() {
            let next = data[pos];
            if mode == 7 {
                data[used] = b' ';
                used += 1;
                mode = 0;
            }
            if next == b'\t' {
                mode = 7;
            } else {
                data[used] = next;
                used += 1;
            }
            pos += 1;
        }
        return used;
    }";
    assert!(accepted(src).contains("mode == 7 ==> used < pos"));
}

#[test]
fn charges_an_explicit_continue_before_the_next_read() {
    let src = r"fn scan(data: &mut [u8]) -> usize {
        let mut escaped = false;
        let mut written = 0;
        for cursor in 0..data.len() {
            let byte = data[cursor];
            if escaped {
                if byte != b'/' {
                    data[written] = b'%';
                    written += 1;
                }
                data[written] = byte;
                written += 1;
                escaped = false;
                continue;
            }
            if byte == b'%' {
                escaped = true;
            } else {
                data[written] = byte;
                written += 1;
            }
        }
        return written;
    }";
    assert!(accepted(src).contains("escaped == true ==> written < cursor"));
}
