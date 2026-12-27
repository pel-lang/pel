mod support;

use pel_compiler::{arm64, workspace::Workspace};

#[test]
fn checked_unsigned_conversions_in_every_radix() {
    let mut workspace = Workspace::default();
    workspace
        .set(0, "digits", include_str!("../../lib/digits.pel"))
        .unwrap();
    workspace
        .set(
            1,
            "client",
            r#"
        use digits: parse_uint, format_uint;

        pub fn convert(text: &[u8], out: &mut [u8], from: usize, to: usize) -> (usize, error) {
            let value = parse_uint(text, from)?;
            return (format_uint(out, value, to)?, 0);
        }
    "#,
        )
        .unwrap();
    let module = workspace
        .snapshot("client", "convert")
        .unwrap()
        .compile(true)
        .unwrap();
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        support::function(&image, "parse_uint", false, &[]);
        support::function(&image, "format_uint", false, &[]);
        support::run(&image, DRIVER);
    }
}

const DRIVER: &str = r#"
#include <assert.h>
#include <string.h>
typedef struct { W value, error; } Result;
Result parse_uint(const uint8_t *, W, W);
Result format_uint(uint8_t *, W, W, W);
Result convert(const uint8_t *, W, uint8_t *, W, W, W);

static const uint8_t lower[] = "0123456789abcdefghijklmnopqrstuvwxyz";
static const uint8_t upper[] = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

static void expect(Result result, W value, W error) {
    assert(result.value == value && result.error == error);
}

static W spell(__uint128_t value, W radix, uint8_t *out) {
    __uint128_t place = 1;
    while (place * radix <= value) place *= radix;
    W n = 0;
    while (place) {
        out[n++] = lower[value / place];
        value %= place;
        place /= radix;
    }
    return n;
}

static void check(W value, W radix) {
    uint8_t text[66] = {'0', '0'};
    W n = spell(value, radix, text + 2);
    expect(parse_uint(text + 2, n, radix), value, 0);
    W rooms[] = {n - 1, n, 66};
    for (W i = 0; i < 3; i++) {
        uint8_t actual[68], wanted[68];
        memset(actual, 0xa5, sizeof actual);
        memcpy(wanted, actual, sizeof actual);
        if (rooms[i] >= n) memcpy(wanted + 1, text + 2, n);
        Result r = format_uint(actual + 1, rooms[i], value, radix);
        expect(r, rooms[i] < n ? 0 : n, rooms[i] < n ? 28 : 0);
        assert(!memcmp(actual, wanted, sizeof actual));
    }
    for (W i = 2; i < n + 2; i += 2)
        if (text[i] >= 'a') text[i] -= 'a' - 'A';
    expect(parse_uint(text, n + 2, radix), value, 0);
}

int main(void) {
    W seed = UINT64_C(0xafe298432f750214);
    for (W radix = 2; radix <= 36; radix++) {
        expect(parse_uint(NULL, 0, radix), 0, 22);
        expect(format_uint(NULL, 0, 0, radix), 0, 28);
        for (int b = 0; b < 256; b++) {
            uint8_t byte = b;
            W d = 0;
            while (d < radix && byte != lower[d] && byte != upper[d]) d++;
            expect(parse_uint(&byte, 1, radix), d < radix ? d : 0, d < radix ? 0 : 22);
        }
        for (__uint128_t power = 1; power <= UINT64_MAX; power *= radix) {
            check(power - 1, radix);
            check(power, radix);
        }
        for (W i = 0; i < 32; i++) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            check(seed, radix);
        }
        check(UINT64_MAX, radix);
        uint8_t too_big[65];
        W length = spell((__uint128_t)UINT64_MAX + 1, radix, too_big);
        expect(parse_uint(too_big, length, radix), 0, 75);
    }
    uint8_t padded[1024];
    memset(padded, '0', sizeof padded);
    padded[sizeof padded - 1] = '1';
    expect(parse_uint(padded, sizeof padded, 2), 1, 0);
    uint8_t out[6] = "abcdef";
    W invalid[] = {0, 1, 37, UINT64_MAX};
    for (W i = 0; i < 4; i++) {
        expect(parse_uint(lower, 1, invalid[i]), 0, 22);
        expect(format_uint(NULL, 0, 0, invalid[i]), 0, 22);
        expect(format_uint(out, sizeof out, 1, invalid[i]), 0, 22);
    }
    expect(convert((const uint8_t *)"12\0003", 4, out, 6, 10, 2), 0, 22);
    expect(convert((const uint8_t *)"0x17", 4, out, 6, 16, 10), 0, 22);
    expect(convert((const uint8_t *)"+1", 2, out, 6, 10, 10), 0, 22);
    expect(convert((const uint8_t *)" 1", 2, out, 6, 10, 10), 0, 22);
    assert(!memcmp(out, "abcdef", 6));
    expect(convert((const uint8_t *)"000AbCd", 7, out, 6, 16, 10), 5, 0);
    assert(!memcmp(out, "43981f", 6));
    return 0;
}
"#;
