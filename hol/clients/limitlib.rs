include!(env!("PEL_BINDINGS"));

fn main() {
    let mut seed = 0x971c39abe215d6d1usize;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed
    };
    let mut counts = [[0usize; 4]; 4];
    let mut bytes = [0u8; 53];
    for i in 0..65536 {
        macro_rules! check {
            ($n:expr, $t:ty, $call:ident) => {{
                let (a, b) = (next(), next());
                let a = if i % 8 == 0 { a } else { a as $t as usize };
                let b = if i % 8 == 1 { b } else { b as $t as usize };
                let expected = <$t>::try_from(a).map_err(|_| 1usize).and_then(|a| {
                    <$t>::try_from(b)
                        .map_err(|_| 2usize)
                        .and_then(|b| a.checked_add(b).ok_or(3usize))
                });
                let mut out = 0xd2e893844d189512;
                let tag = unsafe { $call(&mut out, 1, a, b) };
                assert_eq!(tag, expected.err().unwrap_or(0));
                assert_eq!(out, expected.map_or(0xd2e893844d189512, |v| v as u64));
                counts[$n][tag] += 1;
            }};
        }
        check!(0, u8, limitlib_extent8);
        check!(1, u16, limitlib_extent16);
        check!(2, u32, limitlib_extent32);
        check!(3, u64, limitlib_extent64);
        for x in &mut bytes {
            *x = (next() >> 56) as u8;
        }
        let len = next() % (bytes.len() + 1);
        let pos = if i % 16 == 0 {
            usize::MAX
        } else {
            next() % (len + 4)
        };
        let input = &bytes[..len];
        let reason = [0, 1, next(), usize::MAX][i % 4];
        let before = bytes;
        macro_rules! read {
            ($t:ty, $call:ident) => {{
                let mut out = !reason as u64;
                let want = input
                    .get(pos..)
                    .and_then(|s| s.first_chunk())
                    .map(|p| <$t>::from_be_bytes(*p));
                let tag = unsafe { $call(&mut out, 1, input.as_ptr(), len, pos, reason) };
                assert_eq!(tag, want.is_some() as usize);
                assert_eq!(out, want.map_or(reason as u64, |x| x as u64));
            }};
        }
        read!(u16, limitlib_fetch16);
        read!(u32, limitlib_fetch32);
        assert_eq!(bytes, before);
    }
    for c in &counts[..3] {
        assert!(c.iter().all(|n| *n > 4096));
    }
    assert!(counts[3][0] > 24000 && counts[3][3] > 24000);
}
