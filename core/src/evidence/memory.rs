use super::{address, pattern, pc, Insn, Proof, State};
use crate::model::{Access, Phase, Region, Size};
use std::fmt::{self, Write};

#[derive(Clone)]
pub(super) struct Memory {
    initial: &'static str,
    writes: Vec<(Size, String, String)>,
}

impl From<&'static str> for Memory {
    fn from(initial: &'static str) -> Self {
        Self {
            initial,
            writes: Vec::new(),
        }
    }
}

impl Memory {
    pub(super) fn len(&self) -> usize {
        self.writes.len()
    }

    pub(super) fn original(&self) -> bool {
        self.initial == "h" && self.writes.is_empty()
    }

    pub(super) fn addresses(&self) -> impl DoubleEndedIterator<Item = &str> {
        self.writes.iter().map(|(_, addr, _)| addr.as_str())
    }

    pub(super) fn write(&mut self, size: Size, address: String, value: String) {
        self.writes.push((size, address, value));
    }

    fn view(&self, end: usize, point: Option<&str>) -> String {
        let last = self.writes[..end]
            .iter()
            .rposition(|(size, _, _)| *size != Size::Byte);
        let (base, start) = if let Some(i) = last {
            let (size, address, value) = &self.writes[i];
            let old = self.view(i, None);
            (
                format!("(store {} {old} {address} {value})", size.bytes()),
                i + 1,
            )
        } else {
            (self.initial.to_string(), 0)
        };
        if point.is_none() && end == start {
            return base;
        }
        let index = point.unwrap_or("cell");
        let mut term = format!("({base} {index})");
        for (_, address, value) in &self.writes[start..end] {
            term = format!("(if {index} = {address} then {value} else {term})");
        }
        if point.is_some() {
            term
        } else {
            format!("(\\{index}. {term})")
        }
    }

    pub(super) fn has_points(&self) -> bool {
        self.writes.iter().any(|(size, _, _)| *size == Size::Byte)
    }

    pub(super) fn expanded(&self) -> String {
        self.view(self.len(), None)
    }

    pub(super) fn point(&self, index: &str) -> String {
        self.view(self.len(), Some(index))
    }
}

impl fmt::Display for Memory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (size, _, _) in self.writes.iter().rev() {
            if *size == Size::Byte {
                f.write_str("(UPDATE ")?;
            } else {
                write!(f, "(store {} ", size.bytes())?;
            }
        }
        f.write_str(self.initial)?;
        for (_, address, value) in &self.writes {
            write!(f, " {address} {value})")?;
        }
        Ok(())
    }
}

impl Proof<'_> {
    fn record_write(
        &mut self,
        i: usize,
        s: &mut State,
        region: Region,
        size: Size,
        at: String,
        value: String,
    ) -> Result<(), String> {
        let member = self.signature.allows(region)?;
        let mask = self.signature.write_set().ok_or("missing writable range")?;
        s.heap.write(size, at.clone(), value.clone());
        if self.phase == Phase::Entry && s.heap.len() == 1 {
            self.line(format!(
                r#"have initial{i} "live {mask} h h" {{ apply live_entry }}"#
            ));
        }
        if size == Size::Byte {
            self.line(format!(r#"have step{i} "live {mask} h {}" {{ apply live_store {{ assumption }} {{ {member} }} {{ arith }} }}"#,s.heap));
            self.line(format!(
                r#"have updated{i} "live {mask} h {}" {{ assumption }}
  unfold_at updated{i} [UPDATE_def]"#,
                s.heap
            ));
        } else {
            let width = size.bytes();
            let limits = if size == Size::Double {
                "octet_limit_word"
            } else {
                "read_limits"
            };
            self.line(format!(r#"have stored{i} "load {width} {} {at} = {value}" {{ apply packed_roundtrip; rewrite [{limits}]; {{ assumption | arith | {{ unfold [WORD_def]; arith }} }} }}"#,s.heap));
            write!(s.patterns, ", stored{i}").unwrap();
            self.line(format!(r#"have step{i} "live {mask} h {}" {{ apply live_packed {{ assumption }} {{ intro; {member} }} }}"#, s.heap));
        }
        Ok(())
    }

    pub(super) fn access(&mut self, i: usize, s: &mut State) -> Result<(), String> {
        let op = self.asm[i];
        let (d, n, m, size, read) = match op {
            Insn::Load(d, n, m, size) => (d, n, m, size, true),
            Insn::Store(d, n, m, size) => (d, n, m, size, false),
            _ => unreachable!(),
        };
        let permit = if read { "R" } else { "W" };
        let buffer = self
            .signature
            .buffers
            .iter()
            .find(|b| s.get(n) == format!("(r {})", b.region.0))
            .ok_or("expected a slice base for a memory access")?;
        let base = buffer.region.0;
        let len = buffer.region.length();
        let k = s.get(m);
        let active = self.signature.write_set().filter(|_| !s.heap.original());
        if size == Size::Byte {
            self.line(format!(
                r#"have fits{i} "{k} < r {len}" {{ arith | {{ diffs; arith }} }}"#
            ));
            self.line(format!("have addr{i} \"WADD (r {base}) {k} = r {base} + {k}\" {{ apply at_offset \"r {base}\" \"r {len}\" \"h\" >> {{ assumption | arith }} }}"));
            self.line(format!("have allow{i} \"{permit} (r {base} + {k})\" {{ apply may_access \"{permit}\" \"r {base}\" \"r {len}\" >> {{ assumption | arith }} }}"));
            if k == "0" {
                self.line(format!("unfold_at allow{i} [add_zero]; have allow{i} \"{permit} (r {base})\" {{ assumption }}"));
            }
            let mut facts = format!(", addr{i}, allow{i}");
            if read {
                self.line(format!("have byte{i} \"h (r {base} + {k}) < 256\" {{ apply typed_at \"r {base}\" \"r {len}\" >> {{ assumption | arith }} }}"));
                if k == "0" {
                    self.line(format!("unfold_at byte{i} [add_zero]"));
                }
                let at = address(base, &k);
                let mut heap = String::from("h");
                if let Some(mask) = active {
                    heap = s.heap.to_string();
                    if buffer.access == Access::Read {
                        let outside = self.signature.excludes(buffer.region);
                        self.line(format!("have same{i} \"{heap} {at} = h {at}\" {{ apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }}"));
                        write!(facts, ", same{i}").unwrap();
                        heap = String::from("h");
                    } else {
                        self.line(format!("have current{i} \"{heap} {at} < 256\" {{ apply live_byte \"{mask}\" \"h\" >> assumption }}"));
                    }
                }
                s.regs[d as usize] = if heap == "h" {
                    format!("(h {at})")
                } else {
                    s.heap.point(&at)
                };
            } else {
                let v = s.get(d);
                self.line(format!(
                    "have byte{i} \"MOD {v} 256 = {v}\" {{ apply byte_value; arith }}"
                ));
                facts.push_str(&format!(", byte{i}"));
                let at = address(base, &k);
                self.record_write(i, s, buffer.region, size, at, v)?;
            }
            self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
            self.advance(i, i + 1, &facts);
            return Ok(());
        }
        let width = size.bytes();
        let limit = size.limit();
        self.line(format!(r#"have fits{i} "{k} + {width} <= r {len}" {{ arith | {{ diffs; arith }} }}
  have addr{i} "WADD (r {base}) {k} = r {base} + {k}" {{ apply at_offset "r {base}" "r {len}" "h" >> {{ assumption | arith }} }}
  have allow{i} "permits {permit} (r {base} + {k}) {width}" {{ apply access_window "{permit}" "r {base}" "r {len}" >> assumption }}
  have end{i} "r {base} + r {len} < WORD" {{ apply span_end "r {base}" "r {len}" "h"; assumption }}
  have room{i} "r {base} + {k} + {width} <= WORD" {{ arith }}
  have idx{i} "{k} < WORD" {{ arith [arith_zero_le] }}
"#));
        let mut heap = String::from("h");
        let mut local = String::new();
        if read {
            if let Some(mask) = active {
                if buffer.access == Access::Read {
                    let outside = self.signature.excludes(buffer.region);
                    let at = address(base, &k);
                    self.line(format!(r#"have same{i} "load {width} {} {at} = load {width} h {at}" {{ apply live_packed_read "{width}" "{mask}" {{ assumption }} {{ intro; have outside "~({mask} x)" {{ {outside} }}; absurd }} }}"#,s.heap));
                    write!(local, ", same{i}").unwrap();
                } else {
                    heap = s.heap.to_string();
                    self.line(format!(r#"have ordinary{i} "ordinary (r {base}) (r {len}) {heap}" {{ apply live_span "{mask}" "r {base}" "r {len}" "h" >> assumption }}"#));
                }
            }
            self.line(format!(r#"have bound{i} "load {width} {heap} (r {base} + {k}) < {limit}" {{ apply read_bound "r {base}" "r {len}" >> {{ assumption | {{ rewrite [read_limits]; simp }} }} }}
  have loaded{i} "load {width} {heap} (r {base} + {k}) < WORD" {{ unfold [WORD_def]; arith }}"#));
            let mut normalize = Vec::new();
            if k == "0" {
                normalize.push("add_zero");
            }
            if heap != "h" && s.heap.has_points() {
                normalize.push("UPDATE_def");
                heap = s.heap.expanded();
            }
            if !normalize.is_empty() {
                let rules = normalize.join(", ");
                self.line(format!(
                    "unfold_at loaded{i} [{rules}]; unfold_at bound{i} [{rules}]"
                ));
            }
        }
        if k == "0" {
            self.line(format!(
                "unfold_at allow{i} [add_zero]; unfold_at room{i} [add_zero]"
            ));
        }
        let at = address(base, &k);
        self.line(format!(r#"have readable{i} "!j. j < {width} ==> {permit} ({at} + j)" {{ have ok "permits {permit} {at} {width}" {{ assumption }}; unfold_at ok [permits_def]; assumption }}
  have extent{i} "{at} + {width} <= WORD" {{ assumption }}"#));
        let previous = pc(i);
        let next = pc(i + 1);
        let step = op.term();
        let aliases = self.aliases();
        if !local.is_empty() && s.heap.has_points() {
            self.line(format!("unfold_at same{i} [UPDATE_def]"));
        }
        let value = if read {
            format!("(load {width} {heap} {at})")
        } else {
            s.get(d)
        };
        self.line(format!(r#"have index{i} "MOD {k} WORD = {k}" {{ apply within_word; assumption }}
  have value{i} "MOD {value} WORD = {value}" {{ apply within_word; {{ assumption | arith | {{ unfold [WORD_def]; arith }} }} }}
  apply enter "{step}" {{ assumption }}
  have pc{i} "WADD {previous} 4 = {next}" {{ apply wadd_small >> arith }}
  rewrite [go_def, select_yes, select_no, add_zero, reflexive, wide_access, amem_def, aok_def, aget_def, aldv_def, aput_def, alim_def, UPDATE_def, pc{i}, addr{i}, readable{i}, extent{i}, index{i}{local}, value{i}, pow2_1, pow2_2, pow2_three{aliases}]; simp"#));
        if !read {
            return self.record_write(i, s, buffer.region, size, at, value);
        }
        let origin = s.offsets.get(&k).cloned();
        s.reads.insert(
            value.clone(),
            pattern::Read {
                base,
                len,
                offset: k,
                width,
                origin,
            },
        );
        s.regs[d as usize] = value;

        Ok(())
    }
}
