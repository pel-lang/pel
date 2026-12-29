use super::*;

#[derive(Clone)]
pub(crate) struct Read {
    pub base: usize,
    pub len: usize,
    pub offset: String,
    pub width: u64,
    pub origin: Option<(String, u64)>,
}

impl Read {
    fn index(&self, j: u64) -> String {
        if j == 0 {
            self.offset.clone()
        } else if let Some((base, k)) = &self.origin {
            format!("({base} + {})", u128::from(*k) + u128::from(j))
        } else if let Ok(k) = self.offset.parse::<u64>() {
            format!("{}", u128::from(k) + u128::from(j))
        } else {
            format!("({} + {j})", self.offset)
        }
    }
}

impl Proof<'_> {
    pub(super) fn literal(&mut self, i: usize, read: &Read, value: u64, patterns: &mut String) {
        read.literal(i, value, patterns, |s| self.line(s));
    }
}

impl Read {
    pub(crate) fn literal(
        &self,
        i: usize,
        value: u64,
        patterns: &mut String,
        mut line: impl FnMut(String),
    ) {
        let Read {
            base, len, width, ..
        } = *self;
        if u128::from(value) >= (1u128 << (width * 8)) {
            return;
        }
        for j in (0..width).rev() {
            let k = self.index(j);
            let addr = address(base, &k);
            let n = width - j;
            let whole = value >> (j * 8);
            let byte = whole as u8;
            let name = format!("literal{i}_{j}");
            let choice = format!("(if load {n} h {addr} = {whole} then x else y)");
            if n == 1 {
                line(format!(
                    r#"have {name} "!(x:num) y. (if h {addr} = {byte} then x else y) = {choice}" {{ intro; apply match_last }}"#
                ));
            } else {
                let next = address(base, &self.index(j + 1));
                let high = whole >> 8;
                let count = n - 1;
                line(format!(
                    r#"have at{i}_{j} "h (r {base} + {k}) < 256" {{ apply typed_at "r {base}" "r {len}" >> {{ assumption | arith }} }}"#
                ));
                if k == "0" {
                    line(format!("unfold_at at{i}_{j} [add_zero]"));
                }
                line(format!(
                    r#"have {name} "!(x:num) y. (if h {addr} = {byte} then if load {count} h {next} = {high} then x else y else y) = {choice}" {{ intro; apply match_more >> {{ assumption | arith }} }}"#
                ));
            }
            write!(patterns, ", {name}").unwrap();
        }
    }
}
