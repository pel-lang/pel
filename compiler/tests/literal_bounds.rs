pub mod support;

use pel_compiler::{arm64, build};
use std::fmt::Write;

#[test]
fn literal_masks_on_either_side_stay_inside_the_slice() {
    let mut source = String::from(
        r#"
        fn subset(a:&[u8], b:&[u8])->bool {
            if a.len()!=b.len() {return false;}
            for i in 0..b.len() {
                let x=a[i];
                if (x & b[i])!=x {return false;}
            }
            return true;
        }
        fn within(a:&[u8], b:&[u8])->bool {
            if a.len()!=b.len() {return false;}
            for i in 0..a.len() {
                if a[i]>b[i] {return false;}
            }
            return true;
        }
        pub fn fourth_at_most_two(x:&[u8])->bool {
            return within(x,"\xff\xff\xff\x02\xff\xff\xff");
        }
        "#,
    );
    let mut driver = String::from(
        r#"
#include <assert.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef _Bool Check(const uint8_t *, W);
extern Check fourth_at_most_two;
"#,
    );
    let key = [0x81u8, 0x20, 0xff, 0x00, 0xf0, 0x38, 0x44, 0xa5, 0x55, 0x19];
    let mut literal = String::new();
    let mut table = String::new();
    for n in 0..=key.len() {
        if n > 0 {
            write!(literal, "\\x{:02x}", key[n - 1]).unwrap();
        }
        writeln!(
            source,
            r#"pub fn need{n}(x:&[u8])->bool {{return subset("{literal}",x);}}
               pub fn limit{n}(x:&[u8])->bool {{return subset(x,"{literal}");}}"#
        )
        .unwrap();
        writeln!(driver, "extern Check need{n}, limit{n};").unwrap();
        write!(table, "{{need{n},limit{n}}},").unwrap();
    }
    writeln!(driver, "static Check *cases[][2]={{{table}}};").unwrap();
    writeln!(driver, r#"static const uint8_t key[]="{literal}";"#).unwrap();
    driver.push_str(
        r#"
int main(void) {
    W page = sysconf(_SC_PAGESIZE);
    void *region;
    assert(page >= 4096 && !posix_memalign(&region, page, 3 * page));
    uint8_t *buf = (uint8_t *)region + page;
    assert(!mprotect(region, page, PROT_NONE));
    assert(!mprotect(buf + page, page, PROT_NONE));
    for (W n = 0; n < sizeof key; n++) {
        for (W gap = 0; gap <= 16; gap++) {
            uint8_t *p = gap == 16 ? buf : buf + page - n - gap;
            if (n) memcpy(p, key, n);
            assert(fourth_at_most_two(p, n) == (n == 7 && p[3] <= 2));
            for (W k = 0; k < sizeof key; k++) {
                assert(cases[k][0](p, n) == (k == n));
                assert(cases[k][1](p, n) == (k == n));
            }
            for (W i = 0; i < n; i++) {
                for (W b = 0; b < 256; b++) {
                    p[i] = b;
                    if (n == 7 && i == 3) assert(fourth_at_most_two(p, n) == (b <= 2));
                    assert(cases[n][0](p, n) == ((b & key[i]) == key[i]));
                    assert(cases[n][1](p, n) == ((b & key[i]) == b));
                }
                p[i] = key[i];
            }
        }
    }
    assert(!mprotect(region, 3 * page, PROT_READ | PROT_WRITE));
    free(region);
    return 0;
}
"#,
    );
    let module = build(&source).unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    let optimized = arm64::compile(&module, &options).unwrap();
    for n in 1..=8 {
        for name in [format!("need{n}"), format!("limit{n}")] {
            support::function(&optimized, &name, false, &[]);
            let entry = optimized.functions.iter().find(|f| f.name == name).unwrap();
            let span = entry.offset..entry.offset + entry.size;
            let loads_literal = optimized
                .relocations
                .iter()
                .any(|r| span.contains(&r.offset));
            assert!(!loads_literal, "unexpected reference in {name}");
        }
    }
    support::run(&optimized, &driver);
    let plain = arm64::compile_without_search(&module, &options).unwrap();
    support::run(&plain, &driver);
}
