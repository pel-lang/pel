include!(env!("PEL_BINDINGS"));

const SPACE: usize = 80;

fn main() {
    let mut seed = 0xbb67_ae85_84ca_a73busize;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..65_536 {
        let offset = 1 + draw() % 12;
        let cap = draw() % 65;
        let wide = draw() % 65;
        let mut a = draw() % (cap + 1);
        let mut b = draw() % (wide + 1);
        let mut cut = draw();
        let stamp = draw() as u64;
        let mut bytes = [draw() as u8; SPACE];
        let mut words = [draw() as u64; SPACE];
        let mut pad = [draw() as u8; SPACE];
        let mut text = bytes;
        let mut data = words;
        let saved = pad;
        let bp = bytes[offset..].as_mut_ptr();
        let wp = words[offset..].as_mut_ptr();
        let mut x = PelRecordLine {
            field_text: PelBufferU8 { data: bp, len: a, cap },
            field_cut: cut,
        };
        let mut h = PelRecordHistory {
            field_cut: stamp,
            field_text: PelBufferU64 { data: wp, len: b, cap: wide },
        };
        for _ in 0..16 {
            let v = draw();
            let n = draw() % 67;
            unsafe {
                match draw() % 10 {
                    0 => {
                        assert_eq!(fields_line_push(&mut x, v & 255), usize::from(a < cap));
                        if a < cap {
                            text[offset + a] = v as u8;
                            a += 1;
                        }
                    }
                    1 => {
                        assert_eq!(fields_history_push(&mut h, v), usize::from(b < wide));
                        if b < wide {
                            data[offset + b] = v as u64;
                            b += 1;
                        }
                    }
                    2 | 3 => {
                        let src: [u8; SPACE] = std::array::from_fn(|_| draw() as u8);
                        let append = if v & 1 == 0 { fields_line_append } else { fields_line_extend };
                        if n <= cap - a {
                            text[offset + a..offset + a + n].copy_from_slice(&src[..n]);
                            a += n;
                        }
                        assert_eq!(append(&mut x, src.as_ptr(), n), a);
                    }
                    4 | 5 => {
                        let src: [u64; SPACE] = std::array::from_fn(|_| draw() as u64);
                        let append = if v & 1 == 0 { fields_history_append } else { fields_history_extend };
                        if n <= wide - b {
                            data[offset + b..offset + b + n].copy_from_slice(&src[..n]);
                            b += n;
                        }
                        assert_eq!(append(&mut h, src.as_ptr(), n), b);
                    }
                    6 => {
                        assert_eq!(fields_line_clear(&mut x), a);
                        cut = a;
                        a = 0;
                    }
                    7 => {
                        if a < cap {
                            text[offset + a] = v as u8;
                            a += 1;
                        }
                        assert_eq!(fields_line_flush(&mut x, v & 255), a);
                        cut = a;
                        a = 0;
                    }
                    8 => {
                        let mut y = PelRecordLine {
                            field_text: PelBufferU8 { data: pad.as_mut_ptr(), len: n, cap: SPACE },
                            field_cut: v,
                        };
                        assert_eq!(fields_exchange(&mut x, &mut y), a);
                        assert_eq!(y.field_cut, cut);
                        assert_eq!((y.field_text.data, y.field_text.len, y.field_text.cap), (pad.as_mut_ptr(), n, SPACE));
                        cut = v;
                    }
                    _ if a > 0 => assert_eq!(fields_line_get(&mut x, v % a), text[offset + v % a] as usize),
                    _ => assert_eq!(fields_line_len(&mut x), 0),
                }
            }
            assert_eq!((x.field_text.data, x.field_text.len, x.field_text.cap, x.field_cut), (bp, a, cap, cut));
            assert_eq!((h.field_text.data, h.field_text.len, h.field_text.cap, h.field_cut), (wp, b, wide, stamp));
            assert_eq!(bytes, text);
            assert_eq!(words, data);
            assert_eq!(pad, saved);
        }
        let mut pair = PelRecordPair { field_low: x.field_text, field_high: h.field_text };
        unsafe {
            assert_eq!(fields_pair_len(&mut pair), a);
            assert_eq!(fields_pair_reset(&mut pair), a);
        }
        assert_eq!((pair.field_low.data, pair.field_low.len, pair.field_low.cap), (bp, 0, cap));
        assert_eq!((pair.field_high.data, pair.field_high.len, pair.field_high.cap), (wp, 0, wide));
        assert_eq!(bytes, text);
        assert_eq!(words, data);
    }
}
