#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod cpu {
    use std::arch::asm;
    use std::ffi::c_void;

    const SIZE: usize = 4 << 20;
    const ADR_X17: u32 = 0x10000011;
    const RET: u32 = 0xD65F03C0;
    const Z: u64 = 1 << 30;
    const C: u64 = 1 << 29;
    const N: u64 = 1 << 31;
    const V: u64 = 1 << 28;
    const KINDS: u64 = 35;
    const VECTOR_KINDS: u64 = 23;
    const PAGE: usize = 1 << 14;

    unsafe extern "C" {
        fn mmap(
            addr: *mut c_void,
            len: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            off: i64,
        ) -> *mut c_void;
        fn mprotect(addr: *mut c_void, len: usize, prot: i32) -> i32;
        fn pthread_jit_write_protect_np(enabled: i32);
        fn sys_icache_invalidate(start: *mut c_void, len: usize);
    }

    #[repr(C)]
    #[derive(Clone)]
    struct State {
        regs: [u64; 16],
        flags: u64,
        pc: u64,
        vectors: [[u8; 16]; 8],
    }

    struct Code(*mut u32);

    impl Code {
        fn new() -> Result<Code, String> {
            let p = unsafe { mmap(std::ptr::null_mut(), SIZE, 7, 0x1802, -1, 0) };
            if p as isize == -1 {
                return Err("cannot map executable memory".into());
            }
            Ok(Code(p.cast()))
        }

        fn write(&self, at: usize, words: &[u32]) {
            assert!(at + words.len() <= SIZE / 4);
            unsafe {
                pthread_jit_write_protect_np(0);
                for (i, w) in words.iter().enumerate() {
                    self.0.add(at + i).write(*w);
                }
                pthread_jit_write_protect_np(1);
                sys_icache_invalidate(self.0.add(at).cast(), words.len() * 4);
            }
        }

        fn call(&self, at: usize, s: &mut State) {
            unsafe {
                asm!(
                    "add x16, x20, #144",
                    "ldp q0, q1, [x16]",
                    "ldp q2, q3, [x16, #32]",
                    "ldp q4, q5, [x16, #64]",
                    "ldp q6, q7, [x16, #96]",
                    "ldr x16, [x20, #128]",
                    "msr nzcv, x16",
                    "ldp x0, x1, [x20]",
                    "ldp x2, x3, [x20, #16]",
                    "ldp x4, x5, [x20, #32]",
                    "ldp x6, x7, [x20, #48]",
                    "ldp x8, x9, [x20, #64]",
                    "ldp x10, x11, [x20, #80]",
                    "ldp x12, x13, [x20, #96]",
                    "ldp x14, x15, [x20, #112]",
                    "blr x21",
                    "stp x0, x1, [x20]",
                    "stp x2, x3, [x20, #16]",
                    "stp x4, x5, [x20, #32]",
                    "stp x6, x7, [x20, #48]",
                    "stp x8, x9, [x20, #64]",
                    "stp x10, x11, [x20, #80]",
                    "stp x12, x13, [x20, #96]",
                    "stp x14, x15, [x20, #112]",
                    "mrs x16, nzcv",
                    "str x16, [x20, #128]",
                    "str x17, [x20, #136]",
                    "add x16, x20, #144",
                    "stp q0, q1, [x16]",
                    "stp q2, q3, [x16, #32]",
                    "stp q4, q5, [x16, #64]",
                    "stp q6, q7, [x16, #96]",
                    in("x20") s as *mut State,
                    in("x21") self.0.add(at),
                    clobber_abi("C"),
                );
            }
        }
    }

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, n: u64) -> u64 {
            (self.next() >> 8) % n
        }

        fn value(&mut self) -> u64 {
            match self.below(6) {
                0 => 0,
                1 => self.below(3),
                2 => u64::MAX - self.below(3),
                3 => (1 << 63) - 1 + self.below(3),
                _ => self.next(),
            }
        }

        fn offset(&mut self, near: u64) -> i64 {
            let k = match self.below(4) {
                0 => near - 1,
                1 => self.below(4),
                _ => self.below(near),
            } as i64;
            if self.below(2) == 0 {
                4 + 8 * k
            } else {
                -8 * (k + 1)
            }
        }
    }

    fn instruction(kind: u64, r: &mut Rng) -> u32 {
        let (d, n, m) = (r.below(16) as u32, r.below(16) as u32, r.below(16) as u32);
        match kind {
            0 => 0xD2800000 | (r.next() as u32 & 0xFFFF) << 5 | d,
            1 => 0xAA0003E0 | m << 16 | d,
            2 => 0x8B000000 | m << 16 | n << 5 | d,
            3 => 0xEB00001F | m << 16 | n << 5,
            4 => 0x9A9F17E0 | d,
            5 => 0x9A9F27E0 | d,
            6 => 0xD348FC00 | n << 5 | d,
            7 => 0x38606800 | m << 16 | n << 5 | d,
            8 => 0x38206800 | m << 16 | n << 5 | d,
            9 => 0xB4000000 | ((r.offset(1 << 17) / 4) as u32 & 0x7FFFF) << 5 | d,
            10 => 0x91000000 | (r.next() as u32 & 0xFFF) << 10 | n << 5 | d,
            11 => 0xD1000000 | (r.next() as u32 & 0xFFF) << 10 | n << 5 | d,
            12 => 0x54000001 | ((r.offset(1 << 17) / 4) as u32 & 0x7FFFF) << 5,
            13 => 0x54000003 | ((r.offset(1 << 17) / 4) as u32 & 0x7FFFF) << 5,
            14 => 0x9B007C00 | m << 16 | n << 5 | d,
            15 => 0xCB000000 | m << 16 | n << 5 | d,
            16 => 0x9AC00800 | m << 16 | n << 5 | d,
            17 => 0x8A000000 | m << 16 | n << 5 | d,
            18 => 0xAA000000 | m << 16 | n << 5 | d,
            19 => 0xCA000000 | m << 16 | n << 5 | d,
            20 => 0xD3400000 | (r.below(63) as u32) << 10 | n << 5 | d,
            21 => 0xD340FC00 | (r.below(63) as u32 + 1) << 16 | n << 5 | d,
            22 => {
                let k = r.below(63) as u32 + 1;
                0xD3400000 | (64 - k) << 16 | (63 - k) << 10 | n << 5 | d
            }
            23 => 0x0B000000 | m << 16 | n << 5 | d,
            24 => 0x9BC07C00 | m << 16 | n << 5 | d,
            25 => 0xDAC00000 | n << 5 | d,
            26 => 0x14000000 | ((r.offset(1 << 17) / 4) as u32 & 0x3FFFFFF),
            27 => 0xAA1F03E0 | d,
            28 => 0xCB0003E0 | m << 16 | d,
            29 => 0xD503201F,
            30 => {
                0xEB00001F
                    | if r.below(2) == 0 {
                        m << 16 | 31 << 5
                    } else {
                        31 << 16 | n << 5
                    }
            }
            31 => 0xB400001F | ((r.offset(1 << 17) / 4) as u32 & 0x7FFFF) << 5,
            _ => {
                let forms = [
                    0x8A000000, 0xAA000000, 0xCA000000, 0xCB000000, 0x8B000000, 0x9B007C00,
                    0x9AC00800, 0xD348FC00,
                ];
                let form = r.below(8) as usize;
                let fields = [
                    31 | n << 5 | m << 16,
                    d | 31 << 5 | m << 16,
                    d | n << 5 | 31 << 16,
                ];
                let kept = if form == 7 { 0xFFFF } else { u32::MAX };
                forms[form]
                    | fields[kind as usize - 32 - usize::from(form == 7 && kind == 34)] & kept
            }
        }
    }

    fn samples(each: u64) -> Result<String, String> {
        let code = Code::new()?;
        let pads: Vec<u32> = (0..SIZE / 4)
            .map(|i| if i % 2 == 0 { ADR_X17 } else { RET })
            .collect();
        code.write(0, &pads);
        let middle = SIZE / 8;
        code.write(middle + 1, &pads[..SIZE / 4 - middle - 1]);
        let base = code.0 as u64 + middle as u64 * 4;
        let mut r = Rng(0x9E3779B97F4A7C15);
        let mut out = "primrec after:\n  (!r z c p h nf vf (Q:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool -> bool -> bool).\n    after (Mach r z c p h nf vf) Q <=> Q r z c p h nf vf);\n\ntheorem arev_num: !k b x a. 0 < k ==> arev k b x a = arev (DIFF k 1) b (DIV x b) (a * b + MOD x b)\nproof intro; have d \"1 <= k\" { arith }; have e \"SUC (DIFF k 1) = k\" { note m diff_spec \"k\" \"1\"; rewrite [arith_suc_add]; arith }; have g \"arev k b x a = arev (SUC (DIFF k 1)) b x a\" { rewrite [e] }; rewrite [g, arev_def] qed\n\n".to_string();
        let bit = |b: bool| if b { "T" } else { "F" };
        for i in 0..KINDS * each {
            let kind = i % KINDS;
            let mut word = instruction(kind, &mut r);
            while matches!(kind, 7 | 8) && word >> 16 & 31 == word >> 5 & 31 {
                word = instruction(kind, &mut r);
            }
            let mut s = State {
                regs: [0; 16],
                flags: (r.next() & 15) << 28,
                pc: 0,
                vectors: [[0; 16]; 8],
            };
            s.regs.iter_mut().for_each(|v| *v = r.value());
            if kind == 3 && i % 3 == 0 {
                s.regs = [s.regs[0]; 16];
            }
            if kind == 16 && i % 3 == 0 {
                s.regs[(word >> 16 & 31) as usize] = 0;
            }
            if kind == 16 && i % 3 == 1 {
                s.regs[(word >> 16 & 31) as usize] = r.below(20) + 1;
            }
            let mut data = [0u8; 8];
            data.iter_mut().for_each(|b| *b = r.next() as u8);
            let start = data.as_mut_ptr() as u64;
            let old = data;
            if matches!(kind, 7 | 8) {
                let (n, m) = (word as usize >> 5 & 31, word as usize >> 16 & 31);
                s.regs[m] = r.value();
                s.regs[n] = (start + r.below(8)).wrapping_sub(s.regs[m]);
            }
            let before = s.clone();
            code.write(middle, &[word]);
            code.call(middle, &mut s);
            let data = unsafe { std::ptr::read_volatile(&data) };
            let heap = (0..8).fold("(\\n. 0)".to_string(), |t, k| {
                format!("(UPDATE {t} {} {})", start + k as u64, old[k])
            });
            let regs = (0..16).fold("(\\n. 0)".to_string(), |t, k| {
                format!("(UPDATE {t} {k} {})", before.regs[k])
            });
            let after: Vec<String> = (0..16)
                .map(|k| format!("m {k} = {}", s.regs[k]))
                .chain((0..8).map(|k| format!("g {} = {}", start + k as u64, data[k])))
                .collect();
            out += &format!(
                "theorem cpu_{i}: after (go (decode {word}) (\\q. T) (\\q. T)\n  {regs}\n  {} {} {base}\n  {heap} {} {})\n  (\\m z c p g nf vf. (z <=> {}) /\\ (c <=> {}) /\\ (nf <=> {}) /\\ (vf <=> {}) /\\ p = {} /\\\n  {})\nproof simp [decode_def, reg_def, sext_def, UPDATE_def, WADD_def, WSUB_def, WMUL_def, WDIV_def, alogic_def, alog_def, atwo_def, WORD_def, BAND_def, BOR_def, BXOR_def, bitw_num, and_bit_def, or_bit_def, xor_bit_def, aneg_def, asum_def, aov_def, anot_def, alim_def, ago_def, abfm_def, abfk_def, abfpos_def, abfsrc_def, afield_def, ains_def, abits_def, aget_def, aput_def, aadd_def, ashift_def, adp3_def, aone_def, arev_num, arev_def, pow2_num] qed\n\n",
                bit(before.flags & Z != 0),
                bit(before.flags & C != 0),
                bit(before.flags & N != 0),
                bit(before.flags & V != 0),
                bit(s.flags & Z != 0),
                bit(s.flags & C != 0),
                bit(s.flags & N != 0),
                bit(s.flags & V != 0),
                s.pc,
                after.join(" /\\ "),
            );
        }
        for i in 0..VECTOR_KINDS * each {
            out += &vector_sample(&code, middle, base, i, &mut r)?;
        }
        out += &stack_lemmas();
        for i in 0..WIDE_KINDS * each {
            out += &wide_sample(&code, middle, base, i, &mut r)?;
        }
        out += &many_lemmas();
        for i in 0..MANY_KINDS * each {
            out += &many_sample(&code, middle, base, i, &mut r)?;
        }
        for i in 0..STACK_KINDS * each {
            out += &stack_sample(&code, middle, base, i, &mut r)?;
        }
        Ok(out)
    }

    fn double(r: &mut Rng) -> u64 {
        const INF: u64 = 2047 << 52;
        let sign = r.below(2) << 63;
        let frac = r.next() >> 12;
        match r.below(10) {
            0 => [
                0,
                1 << 63,
                INF,
                INF | 1 << 63,
                INF | 1 << 51,
                INF + 1,
                INF + 5 | 1 << 63,
                INF | 1 << 51 | 7,
                1,
                1 << 52,
                (1 << 52) - 1,
                INF - 1,
            ][r.below(12) as usize],
            1 => sign | r.below(3) << 52 | frac,
            2 => sign | (1020 + r.below(10)) << 52 | frac,
            3 => sign | (2040 + r.below(8)) << 52 | frac,
            4 => sign | (1020 + r.below(10)) << 52 | r.below(256) << r.below(45),
            5 => sign | (480 + r.below(80)) << 52 | frac,
            _ => r.next(),
        }
    }

    fn vector_sample(
        code: &Code,
        at: usize,
        base: u64,
        i: u64,
        r: &mut Rng,
    ) -> Result<String, String> {
        let kind = i % VECTOR_KINDS;
        let (d, n, m) = (
            r.below(8) as usize,
            r.below(8) as usize,
            r.below(8) as usize,
        );
        let more = r.below(4) as usize;
        let n = if kind == 22 { n % (8 - more) } else { n };
        let fields = (m << 16 | n << 5 | d) as u32;
        let (word, width) = match kind {
            0 => (0x3C606800 | fields, 1),
            1 => (0xBC606800 | fields, 4),
            2 => (0xFC606800 | fields, 8),
            3 => (0x3CE06800 | fields, 16),
            4 => (0x6E208C00 | fields, 0),
            5 => (0x6E206C00 | fields, 0),
            6 => (0x6E31A800 | fields & 0xFFFF, 0),
            7 => (0x0E013C00 | fields & 0xFFFF, 0),
            8 => (0x1E602800 | fields, 0),
            9 => (0x1E600800 | fields, 0),
            10 => (0x9E670000 | fields & 0xFFFF, 0),
            11 => (0x9E660000 | fields & 0xFFFF, 0),
            12 => (0x4EA08400 | fields, 0),
            13 => (0x6E201C00 | fields, 0),
            14 => (0x4F205400 | (r.below(32) as u32) << 16 | fields & 0xFFFF, 0),
            15 => (0x6F204400 | (r.below(32) as u32) << 16 | fields & 0xFFFF, 0),
            16 => (0x6E000000 | (r.below(16) as u32) << 11 | fields, 0),
            17 => (0x4E181C00 | fields & 0xFFFF, 0),
            18 => (0x4E183C00 | fields & 0xFFFF, 0),
            19 => (0x4E201C00 | fields, 0),
            20 => (0x6E203400 | fields, 0),
            21 => (0x0F0C8400 | fields & 0xFFFF, 0),
            _ => (0x4E000000 | (more as u32) << 13 | fields, 0),
        };
        if width > 0 && n == m {
            return vector_sample(code, at, base, i, r);
        }
        let mut s = State {
            regs: [0; 16],
            flags: 0,
            pc: 0,
            vectors: [[0; 16]; 8],
        };
        s.regs.iter_mut().for_each(|v| *v = r.value());
        let few = r.below(2) == 0;
        let floor = if r.below(2) == 0 { 0 } else { 1 };
        for lane in s.vectors.iter_mut().flatten() {
            let byte = r.next() as u8;
            *lane = if few { byte & 1 } else { byte.max(floor) };
        }
        if kind == 22 {
            let places = 16 * more as u64 + 24;
            for place in &mut s.vectors[m] {
                if r.below(8) > 0 {
                    *place = r.below(places) as u8;
                }
            }
        }
        if matches!(kind, 20 | 21) {
            for k in 0..16 {
                let edges = [0, 1, 15, 16, 127, 128, 240, 255];
                if r.below(2) == 0 {
                    s.vectors[n][k] = edges[r.below(8) as usize];
                }
                match r.below(6) {
                    0 => s.vectors[m][k] = s.vectors[n][k],
                    1 => s.vectors[m][k] = s.vectors[n][k].wrapping_add(1),
                    2 => s.vectors[m][k] = edges[r.below(8) as usize],
                    _ => {}
                }
            }
        }
        if kind == 8 || kind == 9 {
            let a = double(r);
            let mut b = double(r);
            if r.below(4) == 0 {
                b = a ^ (r.below(2) << 63) ^ (r.below(8) << r.below(52));
            }
            if r.below(4) == 0 {
                let e = ((a >> 52 & 2047) as i64 + r.below(129) as i64 - 64).clamp(0, 2047) as u64;
                b = b & !(2047 << 52) | e << 52;
            }
            s.vectors[n][..8].copy_from_slice(&a.to_le_bytes());
            if n != m {
                s.vectors[m][..8].copy_from_slice(&b.to_le_bytes());
            }
        }
        if kind == 10 {
            s.regs[n] = double(r);
        }
        if kind == 11 {
            let a = double(r);
            s.vectors[n][..8].copy_from_slice(&a.to_le_bytes());
        }
        let mut data = [0u8; 48];
        data.iter_mut().for_each(|b| *b = r.next() as u8);
        let data = std::hint::black_box(data);
        let start = data.as_ptr() as u64 + r.below(32);
        let mut regs = "(\\n. 0)".to_string();
        if width > 0 {
            s.regs[n] = start.wrapping_sub(s.regs[m]);
            regs = format!(
                "(UPDATE (UPDATE {regs} {n} {}) {m} {})",
                s.regs[n], s.regs[m]
            );
        } else if kind == 10 {
            regs = format!("(UPDATE {regs} {n} {})", s.regs[n]);
        } else {
            if kind == 17 {
                regs = format!("(UPDATE {regs} {n} {})", s.regs[n]);
            }
            let two = kind < 6
                || kind == 8
                || kind == 9
                || kind == 12
                || kind == 13
                || kind == 16
                || kind == 19
                || kind == 20;
            let read = if kind == 22 {
                let mut all = (n..=n + more).collect::<Vec<_>>();
                all.extend((!all.contains(&m)).then_some(m));
                all
            } else if kind == 17 {
                vec![d]
            } else if kind == 15 && n != d {
                vec![n, d]
            } else if two && n != m {
                vec![n, m]
            } else {
                vec![n]
            };
            for v in read {
                for (k, x) in s.vectors[v].iter().enumerate() {
                    regs = format!("(UPDATE {regs} {} {x})", 64 + 16 * v + k);
                }
            }
        }
        let first = (start - data.as_ptr() as u64) as usize;
        let heap = (0..width).fold("(\\n. 0)".to_string(), |t, k| {
            format!("(UPDATE {t} {} {})", start + k as u64, data[first + k])
        });
        let before = s.clone();
        code.write(at, &[word]);
        code.call(at, &mut s);
        let mut rest = s.clone();
        let goals: Vec<String> = if kind == 7 || kind == 11 || kind == 18 {
            rest.regs[d] = before.regs[d];
            vec![format!("m {d} = {}", s.regs[d])]
        } else {
            rest.vectors[d] = before.vectors[d];
            (0..16)
                .map(|k| format!("m {} = {}", 64 + 16 * d + k, s.vectors[d][k]))
                .collect()
        };
        if rest.regs != before.regs || rest.vectors != before.vectors || s.flags != before.flags {
            return Err(format!("{word:#x} changed another register"));
        }
        Ok(format!(
            "theorem cpu_v{i}: after (go (decode {word}) (\\q. T) (\\q. T)\n  {regs} F F {base} {heap} F F)\n  (\\m z c p g nf vf. p = {} /\\ {})\nproof simp [decode_def, wdecode_def, wgo_def, wset_def, reg_def, sext_def, setv_def, lanes_def, splice_def, slice_def, MINV_def, MIN_def, UPDATE_def, WADD_def, WORD_def, dget_def, dput_def, fadd_def, fmul_def, fnan_def, fsnan_def, fquiet_def, fnans_def, fexp_def, ffrac_def, fsign_def, fmag_def, fman_def, fpos_def, fpk_def, fpex_def, fpq_def, frne_def, fhi_def, flo_def, fbig_def, fsmall_def, fbits_num, fbits_zero, pow2_num, vw4_def, vb4_def, hget_def, BXOR_def, BAND_def, bitw_num, xor_bit_def, and_bit_def] qed\n\n",
            s.pc,
            goals.join(" /\\ "),
        ))
    }

    const WIDE_KINDS: u64 = 18;

    fn half_word(r: &mut Rng, group: u64) -> u32 {
        let (u, size) = ((r.below(2) as u32) << 29, r.below(3) as u32);
        let e = size << 22;
        match group {
            0 => {
                let (o, u) = match r.below(9) {
                    0 => (16, u),
                    1 => (17, 1 << 29),
                    2 => (6, u),
                    3 => (7, u),
                    4 => (18, u),
                    5 => (19, 0),
                    6 => (12, u),
                    7 => (13, u),
                    _ => (16, u),
                };
                0x0E20_0400 | u | e | o << 11
            }
            1 => 0x0E20_1C00 | u | (r.below(4) as u32) << 22,
            2 => 0x2E20_5800,
            3 => 0x0E20_5800,
            4 => match r.below(3) {
                0 => 0x0E20_0800 | e,
                1 => 0x2E20_0800 | (r.below(2) as u32) << 22,
                _ => 0x0E20_1800,
            },
            5 => 0x0E20_B800 | u | e,
            _ => {
                let (o, u) = [(0, u), (2, u), (8, 1 << 29), (10, u)][r.below(4) as usize];
                0x0F00_0400 | u | (8 + r.below(56) as u32) << 16 | o << 11
            }
        }
    }

    fn wide_sample(
        code: &Code,
        at: usize,
        base: u64,
        i: u64,
        r: &mut Rng,
    ) -> Result<String, String> {
        let kind = i % WIDE_KINDS;
        let round = (i / WIDE_KINDS) as u32;
        let (d, n, m) = (
            r.below(8) as usize,
            r.below(8) as usize,
            r.below(8) as usize,
        );
        let fields = (m << 16 | n << 5 | d) as u32;
        let (load, before) = (r.below(2) as u32, r.below(2) as u32);
        let word = match kind {
            0 | 1 => half_word(r, kind) | fields,
            2..=6 => half_word(r, kind) | fields & 0xFFFF,
            7 | 8 => {
                let c = [0, 2, 4, 6, 8, 10, 12, 13, 14, 15][r.below(10) as usize];
                let op = r.below(2) as u32;
                let q = if c == 15 && op == 1 {
                    1
                } else {
                    r.below(2) as u32
                };
                0x0F00_0400
                    | q << 30
                    | op << 29
                    | (r.below(8) as u32) << 16
                    | c << 12
                    | (r.below(32) as u32) << 5
                    | d as u32
            }
            9 => 0x5EF1_B800 | fields & 0xFFFF,
            10 | 11 => {
                let size = [0, 1, 2, 3, 0x0200_0000][r.below(5) as usize];
                let size = if size > 3 { 1 << 23 } else { size << 30 };
                0x3C00_0400
                    | size
                    | load << 22
                    | (r.below(512) as u32) << 12
                    | before << 11
                    | fields & 0xFFFF
            }
            12 => {
                let i = (r.below(128) as u32) << 15;
                0x2C80_0000
                    | (r.below(3) as u32) << 30
                    | before << 24
                    | load << 22
                    | i
                    | (m as u32) << 10
                    | fields & 0xFFFF
            }
            13 => 0x4E20_BC00 | (round % 4) << 22 | fields,
            14 => {
                let mode = 1 + 2 * (round % 6);
                0x4F00_0400
                    | (r.below(8) as u32) << 16
                    | mode << 12
                    | (r.below(32) as u32) << 5
                    | d as u32
            }
            15 => 0x6E20_4400 | (round % 4) << 22 | fields,
            16 => 0x4E20_5800 | fields & 0x3FF,
            _ => {
                let bits = 8 << (round / 2 % 3);
                let by = bits + 1 + r.below(bits - 1);
                0x2F00_A400 | (round % 2) << 30 | (by as u32) << 16 | fields & 0x3FF
            }
        };
        if kind == 12 && d == m {
            return wide_sample(code, at, base, i, r);
        }
        let pair = kind == 12;
        let width = match kind {
            10 | 11 if word >> 23 & 1 == 1 => 16,
            10 | 11 => 1 << (word >> 30),
            12 => 4 << (word >> 30),
            _ => 0,
        };
        let step = match kind {
            10 | 11 => i64::from((word << 11) as i32 >> 23),
            _ => i64::from((word << 10) as i32 >> 25) * width as i64,
        };
        let mut s = State {
            regs: [0; 16],
            flags: 0,
            pc: 0,
            vectors: [[0; 16]; 8],
        };
        s.regs.iter_mut().for_each(|v| *v = r.value());
        let few = r.below(3) == 0;
        for lane in s.vectors.iter_mut().flatten() {
            let byte = r.next() as u8;
            *lane = if few {
                [0, 1, 127, 128, 255][usize::from(byte) % 5]
            } else {
                byte
            };
        }
        if r.below(3) == 0 && n != m {
            let k = r.below(8) as usize;
            let part = s.vectors[n];
            s.vectors[m][k..].copy_from_slice(&part[k..]);
        }
        if kind == 15 {
            let bytes = 1 << (round % 4);
            let b = 8 * bytes as i8;
            let shifts = [0, -1, b - 1, 1 - b, b, -b, 127, -128, 1, -2];
            for (j, lane) in s.vectors[m].chunks_mut(bytes).enumerate() {
                lane[0] = shifts[(round as usize / 4 * 2 + j) % shifts.len()] as u8;
            }
        }
        let mut data = [0u8; 48];
        data.iter_mut().for_each(|b| *b = r.next() as u8);
        let mut data = std::hint::black_box(data);
        let first = r.below(16) as usize;
        let start = data.as_mut_ptr() as u64 + first as u64;
        let moves = kind == 10 || kind == 11 || pair;
        let mut regs = "(\\n. 0)".to_string();
        let all = if pair { 2 * width } else { width };
        if moves {
            s.regs[n] = if before == 1 {
                start.wrapping_sub(step as u64)
            } else {
                start
            };
            regs = format!("(UPDATE {regs} {n} {})", s.regs[n]);
        }
        let read: &[usize] = if matches!(kind, 0 | 1 | 13 | 15) && n != m {
            &[n, m, d]
        } else {
            &[n, d]
        };
        let read: Vec<usize> = match kind {
            7 | 8 => vec![],
            10..=12 if load == 1 => vec![],
            10 | 11 | 14 => vec![d],
            12 => vec![d, m],
            _ => read
                .iter()
                .copied()
                .enumerate()
                .filter(|&(k, v)| !read[..k].contains(&v))
                .map(|(_, v)| v)
                .collect(),
        };
        for v in read {
            for (k, x) in s.vectors[v].iter().enumerate() {
                regs = format!("(UPDATE {regs} {} {x})", 64 + 16 * v + k);
            }
        }
        let heap = (0..all).fold("(\\n. 0)".to_string(), |t, k| {
            format!("(UPDATE {t} {} {})", start + k as u64, data[first + k])
        });
        let old = s.clone();
        code.write(at, &[word]);
        code.call(at, &mut s);
        let data = std::hint::black_box(&mut data);
        let mut rest = s.clone();
        let mut goals = Vec::new();
        if moves {
            rest.regs[n] = old.regs[n];
            goals.push(format!("m {n} = {}", s.regs[n]));
        }
        if moves && load == 0 {
            goals.extend((0..all).map(|k| format!("g {} = {}", start + k as u64, data[first + k])));
        } else {
            let both = [d, m];
            for &v in &both[..if pair { 2 } else { 1 }] {
                rest.vectors[v] = old.vectors[v];
                goals.extend(
                    (0..16).map(|k| format!("m {} = {}", 64 + 16 * v + k, s.vectors[v][k])),
                );
            }
        }
        if rest.regs != old.regs || rest.vectors != old.vectors || s.flags != old.flags {
            return Err(format!("{word:#x} changed another register"));
        }
        let counts = (1..17)
            .map(|k| format!("load_{k}, store_{k}"))
            .collect::<Vec<_>>()
            .join(", ");
        let first = format!("simp [decode_def, wdecode_def, wgo_def, wset_def, wconst_def, wkind_def, wgroup_def, wmoved_def, wpaired_def, wput_def, wlane_def, wbyte_def, wsize_def, wthree_def, waddp_def, wushl_def, wmask_def, wless_def, wup_def, wlogic_def, wbits_def, wrev_def, wtop_def, wsx_def, wex_def, wshift_def, wshr_def, wsign_def, aok_def, reg_def, sext_def, setv_def, lanes_def, splice_def, slice_def, UPDATE_def, WADD_def, WORD_def, dput_def, pow2_num, load_def, store_def, {counts}]");
        let bits = "bitw_num, xor_bit_def, and_bit_def, or_bit_def]";
        let (inner, outer) = (
            format!("simp [BAND_def, {bits}"),
            format!("simp [BOR_def, BXOR_def, {bits}"),
        );
        let proof = match kind {
            1 => format!(
                "{{ {first}; {inner} }} | {{ {first}; {outer} }} | {{ {first}; {inner}; {outer} }}"
            ),
            6 | 14 => format!("{{ {first} }} | {{ {first}; {outer} }}"),
            _ => first,
        };
        Ok(format!(
            "theorem cpu_w{i}: after (go (decode {word}) (\\q. T) (\\q. T)\n  {regs} F F {base} {heap} F F)\n  (\\m z c p g nf vf. p = {} /\\ {})\nproof {proof} qed\n\n",
            s.pc,
            goals.join(" /\\ "),
        ))
    }

    const BY_BYTE: &str = r#"theorem put_exists: ?g. (!(h:num -> num) (a:num) (x:num -> num) (j:num). g 0 h a x j = h) /\
  (!n h a x j. g (SUC n) h a x j = g n (UPDATE h a (x j)) (a + 1) x (j + 1))
proof
  use num_rec "\(h:num -> num) (a:num) (x:num -> num) (j:num). h" "\(g:(num -> num) -> num -> (num -> num) -> num -> num -> num) (n:num) h a x j. g (UPDATE h a (x j)) (a + 1) x (j + 1)"
  exists "g"; split >> intro >> simp
qed

specify put_each_def put_each put_exists;

theorem store_each: !n (h:num -> num) a (x:num -> num) j. (!q. x q < 256) ==> store n h a (load n x j) = put_each n h a x j
proof
  apply num_induct
  { intro; rewrite [store_def, put_each_def] }
  { intro; have small "x j < 256" { apply h2 }
    have low "MOD (x j + 256 * load n x (j + 1)) 256 = x j" { apply arith_mod "x j + 256 * load n x (j + 1)" "256" "load n x (j + 1)" "x j" >> arith }
    have high "DIV (x j + 256 * load n x (j + 1)) 256 = load n x (j + 1)" { apply arith_div "x j + 256 * load n x (j + 1)" "256" "load n x (j + 1)" "x j" >> arith }
    rewrite [load_def, store_def, put_each_def, low, high]; apply h1; assumption }
qed

theorem put_gather: !n h a b g k z t (r:num -> num). store n h a (load n (wgather b g k z t r) 0) = put_each n h a (wgather b g k z t r) 0
proof intro; apply store_each; intro; unfold [wgather_def]; cases "b = 1" { simp; arith } { simp; arith } qed

theorem put_blend: !n h a g k t (r:num -> num). store n h a (load n (wblend g k t r) 0) = put_each n h a (wblend g k t r) 0
proof intro; apply store_each; intro; unfold [wblend_def]; arith qed

theorem put_next: !n m h a (x:num -> num) j. m = n + 1 ==> put_each m h a x j = put_each n (UPDATE h a (x j)) (a + 1) x (j + 1)
proof intro; have e "m = SUC n" { arith }; rewrite [e, put_each_def] qed

"#;

    fn many_lemmas() -> String {
        let each = (1..65).map(|k| {
            let less = k - 1;
            format!("theorem put_{k}: !h a (x:num -> num) j. put_each {k} h a x j = put_each {less} (UPDATE h a (x j)) (a + 1) x (j + 1)\nproof intro; apply put_next; simp qed\n\n")
        });
        BY_BYTE.to_string() + &each.collect::<String>()
    }

    const MANY_KINDS: u64 = 3;

    fn many_sample(
        code: &Code,
        at: usize,
        base: u64,
        i: u64,
        r: &mut Rng,
    ) -> Result<String, String> {
        let kind = i % MANY_KINDS;
        let (d, n, m) = (
            r.below(8) as usize,
            r.below(8) as usize,
            r.below(8) as usize,
        );
        let (whole, size) = (r.below(2) as u32, r.below(4) as u32);
        let mut s = State {
            regs: [0; 16],
            flags: 0,
            pc: 0,
            vectors: [[0; 16]; 8],
        };
        s.regs.iter_mut().for_each(|v| *v = r.value());
        for lane in s.vectors.iter_mut().flatten() {
            let byte = r.next() as u8;
            *lane = [byte, byte, 0, 255, 127, 128][r.below(6) as usize];
        }
        let mut data = [0u8; 80];
        data.iter_mut().for_each(|b| *b = r.next() as u8);
        let mut data = std::hint::black_box(data);
        let first = r.below(16) as usize;
        let start = data.as_mut_ptr() as u64 + first as u64;
        let (word, count) = if kind == 2 {
            let op = 4 + 2 * r.below(2) as u32;
            let turned = (r.below(2) as u32) << 29;
            let fields = (m << 16 | n << 5 | d) as u32;
            let size = (size % 3) << 22;
            (
                0x0E20_0000 | whole << 30 | turned | size | op << 12 | fields,
                0,
            )
        } else {
            let (op, count) =
                [(0, 4), (2, 4), (4, 3), (6, 3), (7, 1), (8, 2), (10, 2)][r.below(7) as usize];
            if d + count > 8 || size == 3 && whole == 0 && op % 4 == 0 {
                return many_sample(code, at, base, i, r);
            }
            let moved = r.below(3) as u32;
            let by = match moved {
                0 => 0,
                1 => 31,
                _ if m == n => return many_sample(code, at, base, i, r),
                _ => m as u32,
            };
            let load = (kind as u32) << 22;
            let moved = moved.min(1) << 23;
            let fields = (n << 5 | d) as u32;
            (
                0x0C00_0000
                    | whole << 30
                    | moved
                    | load
                    | by << 16
                    | op << 12
                    | size << 10
                    | fields,
                count,
            )
        };
        let all = count * (8 << whole);
        let mut regs = "(\\n. 0)".to_string();
        let read = match kind {
            0 => (d..d + count).collect(),
            1 => vec![],
            _ if n == m && n == d => vec![n],
            _ if n == m => vec![n, d],
            _ if n == d || m == d => vec![n, m],
            _ => vec![n, m, d],
        };
        if kind < 2 {
            s.regs[n] = start;
            regs = format!("(UPDATE (UPDATE {regs} {m} {}) {n} {start})", s.regs[m]);
        }
        for v in read {
            for (k, x) in s.vectors[v].iter().enumerate() {
                regs = format!("(UPDATE {regs} {} {x})", 64 + 16 * v + k);
            }
        }
        let heap = (0..all).fold("(\\n. 0)".to_string(), |t, k| {
            format!("(UPDATE {t} {} {})", start + k as u64, data[first + k])
        });
        let old = s.clone();
        code.write(at, &[word]);
        code.call(at, &mut s);
        let data = std::hint::black_box(&mut data);
        let mut rest = s.clone();
        let mut goals = Vec::new();
        if kind < 2 {
            rest.regs[n] = old.regs[n];
            goals.push(format!("m {n} = {}", s.regs[n]));
        }
        if kind == 0 {
            goals.extend((0..all).map(|k| format!("g {} = {}", start + k as u64, data[first + k])));
        }
        let made = match kind {
            0 => d..d,
            1 => d..d + count,
            _ => d..d + 1,
        };
        for v in made {
            rest.vectors[v] = old.vectors[v];
            goals.extend((0..16).map(|k| format!("m {} = {}", 64 + 16 * v + k, s.vectors[v][k])));
        }
        if rest.regs != old.regs || rest.vectors != old.vectors || s.flags != old.flags {
            return Err(format!("{word:#x} changed another register"));
        }
        let name = |k| match kind {
            0 => format!("put_{k}"),
            _ => format!("load_{k}, store_{k}"),
        };
        let most = if kind == 0 { 65 } else { 17 };
        let counts = (1..most).map(name).collect::<Vec<_>>().join(", ");
        let rest = format!("wfill_def, wpick_def, wblend_def, wspot_def, wdealt_def, wdeal_def, wgather_def, setv_def, lanes_def, splice_def, slice_def, UPDATE_def, {counts}, load_def, store_def, put_each_def, pow2_num]");
        let open = "simp [decode_def, wdecode_def, wgo_def, wset_def, wmany_def, wregs_def, wmore_def, wcount_def, wmixed_def, wround_def, whalf_def, wput_def, wlane_def, wbyte_def, aok_def, reg_def, WADD_def, WORD_def";
        let proof = match kind {
            0 => format!("{open}, put_gather, put_blend]; simp [after_def, {rest}"),
            _ => format!("{open}, {rest}"),
        };
        Ok(format!(
            "theorem cpu_m{i}: after (go (decode {word}) (\\q. T) (\\q. T)\n  {regs} F F {base} {heap} F F)\n  (\\m z c p g nf vf. p = {} /\\ {})\nproof {proof} qed\n\n",
            s.pc,
            goals.join(" /\\ "),
        ))
    }

    const STACK_KINDS: u64 = 15;

    const LEAVE: [u32; 3] = [0x10000010, 0xAA1E03F1, 0xD61F01E0];

    fn stack_lemmas() -> String {
        let mut out = "theorem store_next: !n m h a v. m = n + 1 ==>\n  store m h a v = store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)\nproof intro; have e \"m = SUC n\" { arith }; rewrite [e, store_def] qed\n\ntheorem load_next: !n m h a. m = n + 1 ==> load m h a = h a + 256 * load n h (a + 1)\nproof intro; have e \"m = SUC n\" { arith }; rewrite [e, load_def] qed\n\n".to_string();
        for k in 1..65 {
            let less = k - 1;
            out += &format!(
                "theorem store_{k}: !h a v. store {k} h a v = store {less} (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)\nproof intro; apply store_next; simp qed\n\ntheorem load_{k}: !h a. load {k} h a = h a + 256 * load {less} h (a + 1)\nproof intro; apply load_next; simp qed\n\n"
            );
        }
        out
    }

    fn stack_sample(
        code: &Code,
        at: usize,
        base: u64,
        i: u64,
        r: &mut Rng,
    ) -> Result<String, String> {
        let kind = i % STACK_KINDS;
        let page = Fenced::new()?;
        let t = r.below(8) as u32;
        let slot = r.below(64);
        let amount = 16 * r.below(8);
        let n = r.below(8) as u32;
        let m = (n + 1 + r.below(7) as u32) % 8;
        let index = r.below(1000);
        let word = match kind {
            0 => 0xD10003FF | (amount as u32) << 10,
            1 => 0x910003FF | (amount as u32) << 10,
            2 => 0xF90003E0 | (slot as u32) << 10 | t,
            3 => 0xF94003E0 | (slot as u32) << 10 | t,
            4 => {
                let off = (r.offset(1 << 20) as u32) & 0x1FFFFC;
                0x10000000 | (off >> 2) << 5 | t
            }
            5 => 0xD63F0000 | t << 5,
            7 => 0xF8607800 | m << 16 | n << 5 | t,
            8 => 0xF8207800 | m << 16 | n << 5 | t,
            9 => 0xF90003FF | (slot as u32) << 10,
            10 => 0xF94003FF | (slot as u32) << 10,
            11 => 0xF820781F | m << 16 | n << 5,
            12 => 0x3820681F | m << 16 | n << 5,
            13 => 0x9100001F | (amount as u32) << 10 | n << 5,
            14 => 0xD10003E0 | (r.next() as u32 & 0xFFF) << 10 | t,
            _ => 0x910003E0 | (r.next() as u32 & 0xFFF) << 10 | t,
        };
        let sp = page.0 as u64 + 1024 + 16 * r.below(64);
        let target = at + 64 + 4 * r.below(8) as usize;
        let mut data = [0u64; 11];
        data[..9].iter_mut().for_each(|v| *v = r.value());
        if kind == 5 {
            data[t as usize] = code.0 as u64 + 4 * target as u64;
        }
        let place = sp + 8 * slot;
        if matches!(kind, 7 | 8 | 11) {
            data[n as usize] = place - 8 * index;
            data[m as usize] = index;
        }
        if kind == 12 {
            data[n as usize] = place - index;
            data[m as usize] = index;
        }
        if kind == 13 {
            data[n as usize] = sp;
        }
        let spot = (place - page.0 as u64) as usize;
        unsafe { *page.0.add(spot).cast::<[u8; 8]>() = r.next().to_le_bytes() };
        let old = page.page();
        let before = data;
        code.write(at, &[word]);
        code.write(at + 1, &LEAVE);
        code.write(target, &LEAVE);
        unsafe { pel_step(code.0.add(at), data.as_mut_ptr(), sp as *mut u8) };
        let new = page.page();
        let changed = (0..PAGE)
            .filter(|k| old[*k] != new[*k])
            .all(|k| (spot..spot + 8).contains(&k));
        expect(changed, "a stack instruction wrote outside its slot")?;
        let numbers: Vec<u64> = (0..8).chain([30]).collect();
        let mut regs = format!("(UPDATE (\\n. 0) 31 {sp})");
        for (k, n) in numbers.iter().enumerate() {
            regs = format!("(UPDATE {regs} {n} {})", before[k]);
        }
        let heap = (0..8).fold("(\\n. 0)".to_string(), |h, k| {
            format!("(UPDATE {h} {} {})", place + k as u64, old[spot + k])
        });
        let goals: Vec<String> = numbers
            .iter()
            .enumerate()
            .map(|(k, n)| format!("m {n} = {}", data[k]))
            .chain([format!("m 31 = {}", data[9])])
            .chain((0..8).map(|k| format!("g {} = {}", place + k as u64, new[spot + k])))
            .collect();
        let lemmas: String = (1..9).map(|k| format!("store_{k}, load_{k}, ")).collect();
        Ok(format!(
            "theorem cpu_s{i}: after (go (decode {word}) (\\q. T) (\\q. T)\n  {regs} F F {base}\n  {heap} F F)\n  (\\m z c p g nf vf. p = {} /\\ {})\nproof simp [decode_def, reg_def, sext_def, {lemmas}store_def, load_def, UPDATE_def, WADD_def, WSUB_def, WORD_def, ago_def, aadd_def, aputsp_def, agetsp_def, asum_def, anot_def, alim_def, amem_def, aaddr_def, awb_def, aldv_def, aget_def, aput_def, aext_def, aok_def, pow2_num] qed\n\n",
            data[10],
            goals.join(" /\\ "),
        ))
    }

    struct Fenced(*mut u8);

    impl Fenced {
        fn new() -> Result<Fenced, String> {
            unsafe {
                let p = mmap(std::ptr::null_mut(), 3 * PAGE, 3, 0x1002, -1, 0).cast::<u8>();
                let ok = p as isize != -1
                    && mprotect(p.cast(), PAGE, 0) == 0
                    && mprotect(p.add(2 * PAGE).cast(), PAGE, 0) == 0;
                if ok {
                    Ok(Fenced(p.add(PAGE)))
                } else {
                    Err("cannot map test memory".into())
                }
            }
        }

        fn place(&self, bytes: &[u8], at_end: bool) -> *mut u8 {
            assert!(bytes.len() <= PAGE);
            unsafe {
                let p = self.0.add(if at_end { PAGE - bytes.len() } else { 0 });
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), p, bytes.len());
                p
            }
        }

        fn page(&self) -> Vec<u8> {
            unsafe { std::slice::from_raw_parts(self.0, PAGE) }.to_vec()
        }
    }

    fn load(path: &str) -> Result<Code, String> {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        if bytes.is_empty() || bytes.len() % 4 != 0 || bytes.len() > SIZE {
            return Err(format!("{path}: bad code size {}", bytes.len()));
        }
        let words: Vec<u32> = bytes
            .chunks(4)
            .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
            .collect();
        let code = Code::new()?;
        code.write(0, &words);
        Ok(code)
    }

    fn expect(ok: bool, what: &str) -> Result<(), String> {
        if ok {
            Ok(())
        } else {
            Err(format!("wrong result: {what}"))
        }
    }

    fn run_add(path: &str) -> Result<u64, String> {
        let code = load(path)?;
        let f: extern "C" fn(u64, u64) -> u64 = unsafe { std::mem::transmute(code.0) };
        let cases = [
            (0, 0),
            (1, 2),
            (20, 22),
            (12345, 678),
            (u64::MAX, 0),
            (u64::MAX - 615, 615),
        ];
        for (a, b) in cases {
            expect(f(a, b) == a + b, &format!("{a} + {b}"))?;
        }
        Ok(cases.len() as u64)
    }

    fn run_same(path: &str) -> Result<u64, String> {
        type Same = extern "C" fn(*const u8, u64, *const u8, u64) -> u64;
        let code = load(path)?;
        let f: Same = unsafe { std::mem::transmute(code.0) };
        let (left, right) = (Fenced::new()?, Fenced::new()?);
        let mut r = Rng(0x2545F4914F6CDD1D);
        let mut count = 0;
        for len in (0..200).chain([255, 256, 257, 1000, PAGE - 1, PAGE]) {
            for at_end in [false, true] {
                for change in 0..4 {
                    let a: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                    let mut b = a.clone();
                    match change {
                        1 if len > 0 => b[r.below(len as u64) as usize] ^= 1 << r.below(8),
                        2 if len > 0 => b[len - 1] ^= 128,
                        3 => drop(b.pop()),
                        _ => {}
                    }
                    let (p, q) = (left.place(&a, at_end), right.place(&b, at_end));
                    let before = (left.page(), right.page());
                    let got = f(p, a.len() as u64, q, b.len() as u64);
                    expect(got == (a == b) as u64, &format!("same, length {len}"))?;
                    expect(before == (left.page(), right.page()), "same changed memory")?;
                    count += 1;
                }
                let a: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                let (p, q) = (left.place(&a, at_end), right.place(&a, !at_end));
                for k in 0..len.min(300) {
                    let mask = 1 << r.below(8);
                    unsafe { *q.add(k) ^= mask };
                    expect(
                        f(p, len as u64, q, len as u64) == 0,
                        &format!("byte {k} of {len}"),
                    )?;
                    unsafe { *q.add(k) ^= mask };
                    count += 1;
                }
                expect(
                    f(p, len as u64, q, len as u64) == 1,
                    &format!("same, length {len}"),
                )?;
                count += 1;
            }
            let a: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
            let p = left.place(&a, true);
            expect(
                f(p, len as u64, p, len as u64) == 1,
                "same on one shared slice",
            )?;
            count += 1;
        }
        Ok(count)
    }

    fn run_prefix(path: &str) -> Result<u64, String> {
        type Prefix = extern "C" fn(*const u8, u64, *const u8, u64) -> u64;
        let code = load(path)?;
        let f: Prefix = unsafe { std::mem::transmute(code.0) };
        let (left, right) = (Fenced::new()?, Fenced::new()?);
        let mut r = Rng(0x2545F4914F6CDD1D);
        let mut count = 0;
        for n in 0..48 {
            for m in 0..48 {
                for at_end in [false, true] {
                    let a: Vec<u8> = (0..n).map(|_| r.below(256) as u8).collect();
                    let mut b: Vec<u8> = (0..m).map(|i| a.get(i).copied().unwrap_or(7)).collect();
                    if m > 0 && r.below(3) > 0 {
                        b[r.below(m as u64) as usize] ^= 1 << r.below(8);
                    }
                    let want = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
                    let (p, q) = (left.place(&a, at_end), right.place(&b, at_end));
                    let before = (left.page(), right.page());
                    let got = f(p, n as u64, q, m as u64);
                    expect(
                        got == want as u64,
                        &format!("common_prefix, lengths {n} and {m}"),
                    )?;
                    expect(
                        before == (left.page(), right.page()),
                        "common_prefix changed memory",
                    )?;
                    count += 1;
                }
            }
        }
        Ok(count)
    }

    fn run_starts(path: &str) -> Result<u64, String> {
        type Starts = extern "C" fn(*const u8, u64, u64, *const u8, u64) -> u64;
        let code = load(path)?;
        let f: Starts = unsafe { std::mem::transmute(code.0) };
        let (left, right) = (Fenced::new()?, Fenced::new()?);
        let mut r = Rng(0x9E3779B97F4A7C15);
        let mut count = 0;
        for n in 0..32 {
            for at in 0..=n {
                for m in 0..=n - at {
                    for at_end in [false, true] {
                        let a: Vec<u8> = (0..n).map(|_| r.below(256) as u8).collect();
                        let mut b = a[at..at + m].to_vec();
                        if m > 0 && r.below(2) > 0 {
                            b[r.below(m as u64) as usize] ^= 1 << r.below(8);
                        }
                        let (p, q) = (left.place(&a, at_end), right.place(&b, at_end));
                        let before = (left.page(), right.page());
                        let got = f(p, n as u64, at as u64, q, m as u64);
                        let what = format!("starts_at, lengths {n} and {m} at {at}");
                        expect(got == (a[at..at + m] == b[..]) as u64, &what)?;
                        expect(
                            before == (left.page(), right.page()),
                            "starts_at changed memory",
                        )?;
                        count += 1;
                    }
                }
            }
        }
        Ok(count)
    }

    fn run_get(path: &str) -> Result<u64, String> {
        type Get = extern "C" fn(*const u8, u64, u64) -> u64;
        let code = load(path)?;
        let f: Get = unsafe { std::mem::transmute(code.0) };
        let memory = Fenced::new()?;
        let mut r = Rng(0x2545F4914F6CDD1D);
        let mut count = 0;
        for len in (4..40).chain([256, PAGE]) {
            for at_end in [false, true] {
                for at in (0..=len - 4).take(40).chain([len - 4]) {
                    let a: Vec<u8> = (0..len)
                        .map(|_| [0, 255, r.next() as u8][r.below(3) as usize])
                        .collect();
                    let want = u32::from_be_bytes([a[at], a[at + 1], a[at + 2], a[at + 3]]);
                    let p = memory.place(&a, at_end);
                    let before = memory.page();
                    let got = f(p, len as u64, at as u64);
                    expect(
                        got == want as u64,
                        &format!("get_u32, length {len} at {at}"),
                    )?;
                    expect(before == memory.page(), "get_u32 changed memory")?;
                    count += 1;
                }
            }
        }
        Ok(count)
    }

    fn run_trip(path: &str) -> Result<u64, String> {
        type Trip = extern "C" fn(*mut u8, u64, u64, u64) -> u64;
        let code = load(path)?;
        let f: Trip = unsafe { std::mem::transmute(code.0) };
        let memory = Fenced::new()?;
        let mut r = Rng(0x9E3779B97F4A7C15);
        let mut count = 0;
        for len in (4..40).chain([256, PAGE]) {
            for at_end in [false, true] {
                for at in (0..=len - 4).take(40).chain([len - 4]) {
                    let a: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                    let v = [0, u32::MAX, r.next() as u32][r.below(3) as usize];
                    let mut want = a.clone();
                    want[at..at + 4].copy_from_slice(&v.to_be_bytes());
                    let expected = {
                        memory.place(&want, at_end);
                        memory.page()
                    };
                    let p = memory.place(&a, at_end) as *mut u8;
                    let got = f(p, len as u64, at as u64, v as u64);
                    expect(
                        got == v as u64,
                        &format!("round_trip, length {len} at {at}"),
                    )?;
                    expect(
                        expected == memory.page(),
                        "round_trip wrote the wrong bytes",
                    )?;
                    count += 1;
                }
            }
        }
        Ok(count)
    }

    fn run_put(path: &str) -> Result<u64, String> {
        type Put = extern "C" fn(*mut u8, u64, u64, u64) -> u64;
        let code = load(path)?;
        let f: Put = unsafe { std::mem::transmute(code.0) };
        let memory = Fenced::new()?;
        let mut r = Rng(0x9E3779B97F4A7C15);
        let mut count = 0;
        for len in (4..40).chain([256, PAGE]) {
            for at_end in [false, true] {
                for at in [0, (len - 4) / 2, len - 4] {
                    for v in [0, 1, 0x01020304, u32::MAX, r.next() as u32] {
                        let a: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                        let p = memory.place(&a, at_end);
                        let mut want = memory.page();
                        let first = if at_end { PAGE - len } else { 0 } + at;
                        want[first..first + 4].copy_from_slice(&v.to_be_bytes());
                        f(p, len as u64, at as u64, v as u64);
                        expect(memory.page() == want, &format!("put {v} at {at} of {len}"))?;
                        count += 1;
                    }
                }
            }
        }
        Ok(count)
    }

    std::arch::global_asm!(
        ".globl _pel_probe",
        ".p2align 2",
        "_pel_probe:",
        "sub sp, sp, #176",
        "stp x19, x20, [sp]",
        "stp x21, x22, [sp, #16]",
        "stp x23, x24, [sp, #32]",
        "stp x25, x26, [sp, #48]",
        "stp x27, x28, [sp, #64]",
        "stp x29, x30, [sp, #80]",
        "stp d8, d9, [sp, #96]",
        "stp d10, d11, [sp, #112]",
        "stp d12, d13, [sp, #128]",
        "stp d14, d15, [sp, #144]",
        "mov x9, sp",
        "stp x9, x1, [x2]",
        "mov sp, x2",
        "mov x8, x0",
        "mov x10, x1",
        "ldp x19, x20, [x10, #48]",
        "ldp x21, x22, [x10, #64]",
        "ldp x23, x24, [x10, #80]",
        "ldp x25, x26, [x10, #96]",
        "ldp x27, x28, [x10, #112]",
        "ldr x29, [x10, #128]",
        "ldp d8, d9, [x10, #136]",
        "ldp d10, d11, [x10, #152]",
        "ldp d12, d13, [x10, #168]",
        "ldp d14, d15, [x10, #184]",
        "ldp x0, x1, [x10]",
        "ldp x2, x3, [x10, #16]",
        "ldp x4, x5, [x10, #32]",
        "blr x8",
        "ldr x10, [sp, #8]",
        "mov x9, sp",
        "stp x0, x9, [x10]",
        "stp x19, x20, [x10, #48]",
        "stp x21, x22, [x10, #64]",
        "stp x23, x24, [x10, #80]",
        "stp x25, x26, [x10, #96]",
        "stp x27, x28, [x10, #112]",
        "str x29, [x10, #128]",
        "stp d8, d9, [x10, #136]",
        "stp d10, d11, [x10, #152]",
        "stp d12, d13, [x10, #168]",
        "stp d14, d15, [x10, #184]",
        "ldr x9, [sp]",
        "mov sp, x9",
        "ldp x19, x20, [sp]",
        "ldp x21, x22, [sp, #16]",
        "ldp x23, x24, [sp, #32]",
        "ldp x25, x26, [sp, #48]",
        "ldp x27, x28, [sp, #64]",
        "ldp x29, x30, [sp, #80]",
        "ldp d8, d9, [sp, #96]",
        "ldp d10, d11, [sp, #112]",
        "ldp d12, d13, [sp, #128]",
        "ldp d14, d15, [sp, #144]",
        "add sp, sp, #176",
        "ret",
    );

    std::arch::global_asm!(
        ".globl _pel_step",
        ".p2align 2",
        "_pel_step:",
        "stp x19, x20, [sp, #-32]!",
        "stp x29, x30, [sp, #16]",
        "mov x20, sp",
        "mov x19, x1",
        "mov x14, x0",
        "mov sp, x2",
        "adr x15, 1f",
        "ldp x0, x1, [x19]",
        "ldp x2, x3, [x19, #16]",
        "ldp x4, x5, [x19, #32]",
        "ldp x6, x7, [x19, #48]",
        "ldr x30, [x19, #64]",
        "br x14",
        "1:",
        "mov x13, sp",
        "mov sp, x20",
        "stp x0, x1, [x19]",
        "stp x2, x3, [x19, #16]",
        "stp x4, x5, [x19, #32]",
        "stp x6, x7, [x19, #48]",
        "stp x17, x13, [x19, #64]",
        "str x16, [x19, #80]",
        "ldp x29, x30, [sp, #16]",
        "ldp x19, x20, [sp], #32",
        "ret",
    );

    extern "C" {
        fn pel_step(code: *mut u32, data: *mut u64, stack: *mut u8);
        fn pel_probe(code: *mut u32, data: *mut u64, stack: *mut u8);
    }

    const STACK: usize = 192;

    fn run_common(path: &str) -> Result<u64, String> {
        let code = load(path)?;
        let pages = [Fenced::new()?, Fenced::new()?, Fenced::new()?];
        let stack = Fenced::new()?;
        let mut r = Rng(0x2545F4914F6CDD1D);
        let mut count = 0;
        for len in (0..140).chain([255, 256, 257, 1000, PAGE - 1, PAGE]) {
            for round in 0..14 {
                let first: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                let mut data = [first.clone(), first.clone(), first];
                let odd = round % 7;
                if odd > 0 {
                    let one = &mut data[(odd - 1) / 2];
                    if odd % 2 == 1 {
                        one.pop();
                    } else if len > 0 {
                        one[r.below(len as u64) as usize] ^= 1 << r.below(8);
                    }
                }
                let mut regs = [0u64; 25];
                regs.iter_mut().for_each(|v| *v = r.next());
                for (i, (page, bytes)) in pages.iter().zip(&data).enumerate() {
                    regs[2 * i] = page.place(bytes, round >= 7) as u64;
                    regs[2 * i + 1] = bytes.len() as u64;
                }
                let kept = regs;
                let top = unsafe { stack.0.add(STACK) };
                let before: Vec<Vec<u8>> = pages.iter().map(Fenced::page).collect();
                unsafe { pel_probe(code.0, regs.as_mut_ptr(), top) };
                let after: Vec<Vec<u8>> = pages.iter().map(Fenced::page).collect();
                let same = data[0] == data[1] && data[1] == data[2];
                let want = if same { len as u64 } else { 0 };
                expect(
                    regs[0] == want,
                    &format!("common_len, length {len}, round {round}"),
                )?;
                expect(regs[1] == top as u64, "common_len moved sp")?;
                expect(regs[6..] == kept[6..], "common_len lost a saved register")?;
                expect(before == after, "common_len changed memory")?;
                count += 1;
            }
        }
        Ok(count)
    }

    fn run_skip_frames(path: &str) -> Result<u64, String> {
        let code = load(path)?;
        let page = Fenced::new()?;
        let stack = Fenced::new()?;
        let mut r = Rng(0xD1B54A32D192ED03);
        let mut count = 0;
        for len in (0..120).chain([255, 256, 1000, PAGE - 1, PAGE]) {
            for round in 0..12 {
                let mut s: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                let mut at = 0;
                while round % 3 != 0 && at + 4 <= len {
                    let n = r.below(if round % 3 == 1 { 9 } else { len as u64 }) as u32;
                    s[at..at + 4].copy_from_slice(&n.to_be_bytes());
                    at += 4 + n as usize;
                }
                let mut want = 0usize;
                while want + 4 <= len {
                    let n = u32::from_be_bytes([s[want], s[want + 1], s[want + 2], s[want + 3]])
                        as usize;
                    want = if want + 4 + n <= len {
                        want + 4 + n
                    } else {
                        len
                    };
                }
                let mut regs = [0u64; 25];
                regs.iter_mut().for_each(|x| *x = r.next());
                regs[0] = page.place(&s, round % 2 == 0) as u64;
                regs[1] = len as u64;
                let kept = regs;
                let top = unsafe { stack.0.add(STACK) };
                let before = page.page();
                unsafe { pel_probe(code.0, regs.as_mut_ptr(), top) };
                expect(
                    regs[0] as usize == want && want <= len,
                    &format!("skip_frames, length {len}, round {round}"),
                )?;
                expect(page.page() == before, "skip_frames changed memory")?;
                expect(regs[1] == top as u64, "skip_frames moved sp")?;
                expect(regs[6..] == kept[6..], "skip_frames lost a saved register")?;
                count += 1;
            }
        }
        Ok(count)
    }

    fn run_write_pair(path: &str) -> Result<u64, String> {
        let code = load(path)?;
        let page = Fenced::new()?;
        let stack = Fenced::new()?;
        let mut r = Rng(0x9E3779B97F4A7C15);
        let mut count = 0;
        for len in (8..120).chain([255, 256, 1000, PAGE - 1, PAGE]) {
            for round in 0..12 {
                let old: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                let (v, w) = (r.next() as u32, r.next() as u32);
                let mut regs = [0u64; 25];
                regs.iter_mut().for_each(|x| *x = r.next());
                let at = page.place(&old, round % 2 == 0);
                let start = at as usize - page.0 as usize;
                regs[0] = at as u64;
                regs[1] = len as u64;
                regs[2] = v as u64;
                regs[3] = w as u64;
                let kept = regs;
                let top = unsafe { stack.0.add(STACK) };
                let before = page.page();
                unsafe { pel_probe(code.0, regs.as_mut_ptr(), top) };
                let after = page.page();
                let mut want = old.clone();
                want[0..4].copy_from_slice(&v.to_be_bytes());
                want[4..8].copy_from_slice(&w.to_be_bytes());
                expect(regs[0] == 8, &format!("write_pair result, length {len}"))?;
                expect(
                    after[start..start + len] == want[..],
                    &format!("write_pair bytes, length {len}"),
                )?;
                expect(
                    after[..start] == before[..start]
                        && after[start + len..] == before[start + len..],
                    "write_pair wrote outside its slice",
                )?;
                expect(regs[1] == top as u64, "write_pair moved sp")?;
                expect(regs[6..] == kept[6..], "write_pair lost a saved register")?;
                count += 1;
            }
        }
        Ok(count)
    }

    fn run_first_diff(path: &str) -> Result<u64, String> {
        let code = load(path)?;
        let pages = [Fenced::new()?, Fenced::new()?];
        let stack = Fenced::new()?;
        let mut r = Rng(0x2545F4914F6CDD1D);
        let mut count = 0;
        for len in (0..150).chain([255, 256, 257, 1000, PAGE - 1, PAGE]) {
            for round in 0..12 {
                let a: Vec<u8> = (0..len).map(|_| r.next() as u8).collect();
                let mut b = a.clone();
                match round % 4 {
                    1 if len > 0 => b[r.below(len as u64) as usize] ^= 1 << r.below(8),
                    2 => drop(b.pop()),
                    3 if len > 1 => b.truncate(r.below(len as u64) as usize),
                    _ => {}
                }
                let mut regs = [0u64; 25];
                regs.iter_mut().for_each(|v| *v = r.next());
                let at_end = round >= 6;
                regs[0] = pages[0].place(&a, at_end) as u64;
                regs[1] = a.len() as u64;
                regs[2] = pages[1].place(&b, !at_end) as u64;
                regs[3] = b.len() as u64;
                let kept = regs;
                let top = unsafe { stack.0.add(STACK) };
                let before: Vec<Vec<u8>> = pages.iter().map(Fenced::page).collect();
                unsafe { pel_probe(code.0, regs.as_mut_ptr(), top) };
                let n = regs[0] as usize;
                let ok = if a == b {
                    n == a.len()
                } else {
                    n <= a.len() && n <= b.len() && a[..n] == b[..n]
                };
                expect(ok, &format!("first_diff, length {len}, round {round}"))?;
                expect(regs[1] == top as u64, "first_diff moved sp")?;
                expect(regs[6..] == kept[6..], "first_diff lost a saved register")?;
                expect(
                    before == pages.iter().map(Fenced::page).collect::<Vec<_>>(),
                    "first_diff changed memory",
                )?;
                count += 1;
            }
        }
        Ok(count)
    }

    pub fn main(args: &[String]) -> Result<(), String> {
        match args {
            [cmd, n, out] if cmd == "sample" => {
                let n = n.parse().map_err(|e| format!("{n}: {e}"))?;
                std::fs::write(out, samples(n)?).map_err(|e| format!("{out}: {e}"))
            }
            [cmd, name, path] if cmd == "run" => {
                let count = match name.as_str() {
                    "add" => run_add(path)?,
                    "same" | "fast" | "pel_same" => run_same(path)?,
                    "pel_common_prefix" => run_prefix(path)?,
                    "pel_starts_at" => run_starts(path)?,
                    "put" | "pel_put_u32" => run_put(path)?,
                    "pel_common_len" => run_common(path)?,
                    "pel_first_diff" => run_first_diff(path)?,
                    "pel_write_pair" => run_write_pair(path)?,
                    "pel_skip_frames" => run_skip_frames(path)?,
                    "pel_get_u32" => run_get(path)?,
                    "pel_round_trip" => run_trip(path)?,
                    _ => return Err(format!("unknown function {name}")),
                };
                println!("{name}: {count} calls on this CPU gave the right result");
                Ok(())
            }
            _ => Err("usage: pel-cpu sample COUNT FILE | pel-cpu run NAME FILE".into()),
        }
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
mod cpu {
    pub fn main(_: &[String]) -> Result<(), String> {
        Err("pel-cpu needs macOS on ARM64".into())
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(e) = cpu::main(&args) {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
