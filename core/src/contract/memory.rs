use super::{address, Graph};
use crate::model::*;
use std::fmt::Write;

impl<E> Graph<E> {
    pub(super) fn read_basis(&self, id: Id, s: &mut String, rewrite: &mut String) {
        let Value::Read(version, region, k, size) = self.value(id) else {
            return;
        };
        let index = self.formula(k);
        let base = region.0;
        let len = self.signature.room(region);
        let heap = self.memory(version);
        if heap != "h" {
            let effects = self.writes(version);
            writeln!(
                s,
                r#"  have valid{} "ordinary (r {base}) ({len}) {heap}" {{"#,
                id.0
            )
            .unwrap();
            let mut points = 0;
            for w in effects.iter().rev() {
                if w.size == Size::Byte {
                    writeln!(s, "    apply ordinary_point {{").unwrap();
                    points += 1;
                } else {
                    writeln!(s, "    apply ordinary_packed").unwrap();
                }
            }
            if self.base(version) == Version::Loop {
                if let Some(mask) = self.signature.write_set() {
                    writeln!(
                        s,
                        r#"    apply live_span "{mask}" "r {base}" "{len}" "h" {{ assumption }}"#
                    )
                    .unwrap();
                }
            }
            writeln!(s, "    assumption{} }}", " } { arith }".repeat(points)).unwrap();
        }
        if size != Size::Byte {
            let width = size.bytes();
            let limit = size.limit();
            writeln!(s,r#"  have packed{} "load {width} {heap} (r {base} + {index}) < {limit}" {{ apply read_bound "r {base}" "{len}" >> {{ assumption | arith | {{ rewrite [read_limits]; simp }} }} }}"#,id.0).unwrap();
            if index == "0" {
                writeln!(s, "  unfold_at packed{} [add_zero]", id.0).unwrap();
            }
            return;
        }
        writeln!(s,r#"  have byte{} "{heap} (r {base} + {index}) < 256" {{ apply typed_at "r {base}" "{len}" >> {{ assumption | arith | close }} }}"#,id.0).unwrap();
        for (position, store) in self.writes(version).iter().enumerate() {
            if store.region == region {
                continue;
            }
            let other = store.region.0;
            let last = self.signature.room(store.region);
            let read = address(base, &index);
            let written = address(other, &self.formula(store.index));
            let label = format!("distinct{}_{position}", id.0);
            writeln!(s,"  have {label} \"~({read} = {written})\" {{ apply separate_points \"r {base}\" \"{len}\" \"r {other}\" \"{last}\" >> {{ assumption | {{ apply separate_reverse; assumption }} | {{ unfold [byte_in_def]; split >> arith [arith_zero_le] }} }} }}").unwrap();
            write!(rewrite, ", {label}").unwrap();
        }
        if index == "0" {
            writeln!(s, "  unfold_at byte{} [add_zero]", id.0).unwrap();
        }
    }

    pub(super) fn after_writes(&self, id: Id, proof: &mut String, rules: &mut Vec<String>) {
        let Value::Read(mut version, region, i, size) = self.value(id) else {
            return;
        };
        if size == Size::Byte && !self.writes(version).iter().any(|w| w.size != Size::Byte) {
            return;
        }
        let read = address(region.0, &self.formula(i));
        let at = |v| {
            let m = self.memory(v);
            if size == Size::Byte {
                format!("({m} {read})")
            } else {
                format!("(load {} {m} {read})", size.bytes())
            }
        };
        while let Some(w) = self.store(version) {
            let tag = format!("readback{}_{}", id.0, rules.len());
            let here = at(version);
            let old = at(w.parent);
            let same = w.region == region && w.index == i;
            if same && w.size == size {
                let value = self.formula(w.value);
                let why = match size {
                    Size::Byte => "simp [UPDATE_def]",
                    Size::Double => "apply packed_roundtrip; rewrite [octet_limit_word]; { assumption | arith | { unfold [WORD_def]; arith } }",
                    _ => "apply packed_roundtrip; rewrite [read_limits]; arith",
                };
                writeln!(proof, "  have {tag} \"{here} = {value}\" {{ {why} }}").unwrap();
                rules.push(tag);
                return;
            }
            let goal = match (size, w.size) {
                (Size::Byte, Size::Byte) => "unfold [UPDATE_def]; ifs >> { arith | simp }",
                (Size::Byte, _) => "apply store_outside; { { left; arith } | { right; arith } }",
                (_, Size::Byte) => "apply packed_point; { { left; arith } | { right; arith } }",
                _ => "apply packed_disjoint; { { left; arith } | { right; arith } }",
            };
            if region != w.region {
                let (a, n, b, k) = (region.0, region.length(), w.region.0, w.region.length());
                let start = address(b, &self.formula(w.index));
                let (count, width) = (size.bytes(), w.size.bytes());
                writeln!(proof, r#"  have {tag} "{here} = {old}" {{
    have apart "{read} + {count} <= {start} \/ {start} + {width} <= {read}"
    {{ apply separate_ranges "r {a}" "r {n}" "r {b}" "r {k}" >> {{ assumption | {{ apply separate_reverse; assumption }} | arith [arith_zero_le] }} }}
    cases apart >> {{ {goal} }}
  }}"#).unwrap();
            } else {
                writeln!(proof, "  have {tag} \"{here} = {old}\" {{ {goal} }}").unwrap();
            }
            rules.push(tag);
            version = w.parent;
        }
    }
}
