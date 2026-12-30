use super::{Size, Term};

#[derive(Clone, Copy)]
pub(super) enum Step {
    Product {
        high: bool,
        size: Size,
        input: Term,
        factor: Term,
    },
    Divide {
        input: Term,
        plan: Plan,
        remainder: bool,
    },
}

#[derive(Clone, Copy)]
pub(super) struct Plan {
    pub size: Size,
    pub wide: Size,
    pub divisor: u64,
    pub factor: u64,
    pub shift: u8,
    pub lower: bool,
    excess: u64,
    blocks: u64,
}

impl Plan {
    pub(super) fn new(size: Size, divisor: u64) -> Option<Self> {
        let wide = match size {
            Size::Byte => Size::Half,
            Size::Half => Size::Word,
            Size::Word => Size::Double,
            _ => return None,
        };
        let limit = size.limit() as u64;
        if divisor < 2 || divisor >= limit || divisor.is_power_of_two() {
            return None;
        }
        for lower in [false, true] {
            for shift in 1..(size.bytes() as u8 * 8) {
                let unit = limit << shift;
                let factor = if lower {
                    unit / divisor
                } else {
                    unit.div_ceil(divisor)
                };
                if factor >= limit {
                    break;
                }
                let excess = (factor * divisor).abs_diff(unit);
                let blocks = (factor - u64::from(!lower)) / excess;
                if blocks > 0 && limit + u64::from(!lower) <= divisor * (blocks + 1) {
                    return Some(Self {
                        size,
                        wide,
                        divisor,
                        factor,
                        shift,
                        lower,
                        excess,
                        blocks,
                    });
                }
            }
        }
        None
    }

    pub(super) fn proof(self, remainder: bool) -> String {
        let Plan {
            size,
            wide,
            divisor,
            shift,
            lower,
            excess,
            blocks,
            factor,
        } = self;
        let (s, t, k, w) = (size as u8, wide as u8, size.bytes(), wide.bytes());
        let (l, m, c) = (size.limit(), wide.limit(), 8 / k);
        let u = 1u64 << shift;
        let ready = "{ simp [pow2_num] }";
        let last = super::solve::ARITH;
        let (side, bias) = if lower {
            ("lower", factor)
        } else {
            ("upper", 0)
        };
        let exact = format!("apply ratio_{side} \"{l}\" \"{u}\" \"{divisor}\" \"{factor}\" \"{excess}\" \"{blocks}\" >> {{ simp }}");
        let packed = "{ simp [ratio_bias_def] }";
        let quotient = format!("apply ratio_divide \"{s}\" \"{t}\" \"{k}\" \"{w}\" \"{l}\" \"{m}\" \"{c}\" \"{factor}\" \"{bias}\" \"{shift}\" \"{u}\" \"{divisor}\" {} {{ {exact} }} {packed} {packed} {last} {last}",[ready;11].join(" "));
        if remainder {
            format!("apply ratio_remainder \"{s}\" \"{k}\" \"{l}\" \"{divisor}\" {ready} {ready} {{ arith }} {{ arith }} {last} {{ {quotient} }}")
        } else {
            quotient
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(size: Size, d: u64, inputs: impl IntoIterator<Item = u64>) {
        let plan = Plan::new(size, d).unwrap();
        let bits = size.bytes() * 8;
        for x in inputs {
            let full = (x + u64::from(plan.lower)) * plan.factor;
            assert!(u128::from(full) < plan.wide.limit());
            let scaled = full >> (bits + u64::from(plan.shift));
            assert_eq!(scaled, x / d, "{x} / {d}");
            assert_eq!(x - d * scaled, x % d);
        }
    }

    #[test]
    fn every_byte_and_divisor() {
        for d in 2..256 {
            if d & (d - 1) != 0 {
                check(Size::Byte, d, 0..256);
            }
        }
    }

    #[test]
    fn wider_quotient_boundaries() {
        for (size, d) in [
            (Size::Half, 7),
            (Size::Half, 250),
            (Size::Word, 3),
            (Size::Word, 7),
            (Size::Word, 65535),
            (Size::Word, 4294967295),
        ] {
            let limit = size.limit() as u64 - 1;
            let last = limit - limit % d;
            check(size, d, [0, 1, d - 1, d, last - 1, last, limit]);
        }
        for d in [0, 1, 2, 16, 256, 257, u64::MAX] {
            assert!(Plan::new(Size::Byte, d).is_none());
        }
        assert!(Plan::new(Size::Double, 7).is_none());
    }
}
