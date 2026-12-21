use super::{FnDef, Res, Type};

#[derive(Clone, Copy)]
enum Argument {
    Word,
    Bytes,
    Words,
}

#[derive(Clone, Copy)]
struct Source {
    index: usize,
    base: usize,
    stride: usize,
    write: bool,
}

pub(super) struct ResultEntry {
    arguments: Vec<Argument>,
    registers: usize,
    result: String,
    source: Option<Source>,
}

impl ResultEntry {
    pub(super) fn new(f: &FnDef) -> Res<Option<Self>> {
        let Some(((name, Type::Slice(true, t, None)), args)) = f.params.split_last() else {
            return Ok(None);
        };
        let origin = crate::syntax::loan::origin(f);
        if origin.is_some_and(|loan| loan.fallible) {
            return Err("the ARM64 slice entry does not return a Result yet".into());
        }
        if (name != crate::syntax::own::VALUE_STATUS && origin.is_none()) || t != "u64" {
            return Ok(None);
        }
        let Some((_, Type::Name(result, None))) = &f.result else {
            return Err("the ARM64 Result entry needs an unsigned value".into());
        };
        if !matches!(result.as_str(), "usize" | "u8" | "u16" | "u32" | "u64")
            || f.conv.is_some()
            || f.signed_abi.is_some()
            || !f.storage_paths.is_empty()
        {
            return Err(
                "the ARM64 Result entry needs an unsigned value and the standard convention".into(),
            );
        }
        let mut registers = 0;
        let mut arguments = Vec::new();
        let mut source = None;
        for (index, (_, ty)) in args.iter().enumerate() {
            let arg = match ty {
                Type::Name(t, None) if t == "usize" => Argument::Word,
                Type::Slice(false, t, _) if t == "u8" => Argument::Bytes,
                Type::Slice(false, t, _) if t == "u64" => Argument::Words,
                Type::Slice(true, t, _) if origin.is_some_and(|loan| loan.index == index && loan.write) => match t.as_str() {
                    "u8" => Argument::Bytes,
                    "u64" => Argument::Words,
                    _ => return Err("the ARM64 slice entry returns u8 or u64 elements".into()),
                },
                _ => {
                    return Err(
                        "the ARM64 Result entry takes usize and shared u8 or u64 slices".into(),
                    )
                }
            };
            if let Some(loan) = origin.filter(|loan| loan.index == index) {
                if loan.write != matches!(ty, Type::Slice(true, ..)) || result != "usize" || matches!(arg, Argument::Word) {
                    return Err("the ARM64 slice entry needs a source slice with the returned permission".into());
                }
                source = Some(Source {
                    index,
                    base: registers,
                    stride: if matches!(arg, Argument::Words) { 8 } else { 1 },
                    write: loan.write,
                });
            }
            registers += if matches!(arg, Argument::Word) { 1 } else { 2 };
            arguments.push(arg);
        }
        if origin.is_some() && source.is_none() {
            return Err("missing ARM64 slice source".into());
        }
        if registers > 6 {
            return Err("the ARM64 Result entry takes up to six argument registers".into());
        }
        Ok(Some(Self {
            arguments,
            registers,
            result: result.clone(),
            source,
        }))
    }

    pub(super) fn description(&self) -> &'static str {
        if self.source.is_some() {
            "Slice entry   ARM64   x0 = pointer into the named source   x1 = element count\n"
        } else {
            "Result entry   ARM64   x0 = value or error   x1 = 0 for success, 1 for error\n"
        }
    }

    pub(super) fn abi(&self) -> String {
        let written = self.source.filter(|s| s.write).map(|s| s.index);
        let args = self
            .arguments
            .iter()
            .enumerate()
            .map(|(i, a)| match (a, written == Some(i)) {
                (Argument::Word, _) => "usize",
                (Argument::Bytes, false) => "&[u8]",
                (Argument::Words, false) => "&[u64]",
                (Argument::Bytes, true) => "&mut [u8]",
                (Argument::Words, true) => "&mut [u64]",
            })
            .collect::<Vec<_>>();
        if let Some(s) = self.source {
            return format!(
                "ARM64 function ({}) -> {} (from argument {}, pointer, length)",
                args.join(", "),
                args[s.index],
                s.index + 1
            );
        }
        format!(
            "ARM64 function ({}) -> Result<{}, usize> (payload, tag)",
            args.join(", "),
            self.result
        )
    }

    pub(super) fn proof(&self, text: &str) -> Res<String> {
        let (need, frame) = super::arguments::entry_stack(text)?;
        let pointer = self.registers;
        let length = pointer + 1;
        let fields = (0..pointer)
            .map(|i| format!("duo_regs r p s {i} = r {i} /\\ "))
            .collect::<String>();
        let mut inputs = Vec::new();
        let mut valid = Vec::new();
        let mut reads = String::new();
        let mut facts = String::new();
        let mut project = String::new();
        let mut i = 0;
        let written = self.source.filter(|s| s.write);
        let span = |base: usize, wide: bool| {
            let mul = if wide { "8 * " } else { "" };
            (format!("r {base}"), format!("{mul}r {}", base + 1))
        };
        let mut others = Vec::new();
        for arg in &self.arguments {
            let x = format!("(duo_regs r p s) {i}");
            if matches!(arg, Argument::Word) {
                inputs.push(format!("(r {i})"));
                valid.push(format!("({x})"));
                i += 1;
                continue;
            }
            let j = i + 1;
            let y = format!("(duo_regs r p s) {j}");
            let wide = matches!(arg, Argument::Words);
            let mul = if wide { "8 * " } else { "" };
            let limit = if wide { 1u64 << 60 } else { 1u64 << 63 };
            let outer = if wide {
                format!(r"(sq_of (r {j}) (\i. load 8 h (r {i} + 8 * i)))")
            } else {
                format!("(sq_of (r {j}) (view r h {i}))")
            };
            let inner = if wide {
                format!(r"(sq_of ({y}) (\i. load 8 (duo_mem r h s) ({x} + 8 * i)))")
            } else {
                format!("(sq_of ({y}) (view (duo_regs r p s) (duo_mem r h s) {i}))")
            };
            let updated = inner
                .replace(&format!("({y})"), &format!("(r {j})"))
                .replace(&x, &format!("r {i}"));
            let own = written.is_some_and(|s| s.base == i);
            let access = if own { r"R x /\ W x" } else { "R x" };
            reads += &format!(
                r" /\
  r {i} + {mul}r {j} < WORD /\ r {j} < {limit} /\ (!x. r {i} <= x /\ x < r {i} + {mul}r {j} ==> {access} /\ ~(r 31 <= x + {frame} /\ x < r 31))"
            );
            if own {
                facts += &format!(
                    r#"  use duo_range_mut "R" "W" "r" "h" "s" "r {i}" "{mul}r {j}"
  have lo{i} "{x} + {mul}{y} < WORD" {{ rewrite [fields]; assumption }}
  have hi{i} "{y} < {limit}" {{ rewrite [fields]; assumption }}
  have sep{i} "!i j. i < {mul}{y} ==> j < 8 * (duo_regs r p s) {length} ==> ~({x} + i = (duo_regs r p s) {pointer} + j)" {{ rewrite [fields]; assumption }}
"#
                );
                if wide {
                    facts += &format!(
                        r#"  have raw{i} "!x. {x} <= x /\ x < {x} + 8 * {y} ==> R x /\ W x /\ ~((duo_regs r p s) 31 <= x + {need} /\ x < (duo_regs r p s) 31)" {{ rewrite [fields]; assumption }}
  have view{i} "{updated} = {outer}" {{ apply duo_words; assumption }}
"#
                    );
                } else {
                    facts += &format!(
                        r#"  have raw{i} "!i. i < {y} ==> R ({x} + i) /\ W ({x} + i) /\ ~((duo_regs r p s) 31 <= {x} + i + {need} /\ {x} + i < (duo_regs r p s) 31)"
    {{ rewrite [fields]; intro
      have range "!x. r {i} <= x /\ x < r {i} + r {j} ==> R x /\ W x /\ ~(s <= x + {need} /\ x < s)" {{ assumption }}
      apply range >> arith }}
  have view{i} "{updated} = {outer}" {{ apply duo_byte_view {{ rewrite [fields] }} {{ assumption }} }}
"#
                    );
                }
                inputs.push(outer);
                valid.push(inner);
                project += &format!(", view{i}");
                i += 2;
                continue;
            }
            others.push((i, wide));
            facts += &format!(
                r#"  use duo_range "R" "r" "h" "s" "r {i}" "{mul}r {j}"
  have lo{i} "{x} + {mul}{y} < WORD" {{ rewrite [fields]; assumption }}
  have hi{i} "{y} < {limit}" {{ rewrite [fields]; assumption }}
  have sep{i} "!i j. i < 8 * (duo_regs r p s) {length} ==> j < {mul}{y} ==> ~((duo_regs r p s) {pointer} + i = {x} + j)" {{ rewrite [fields]; assumption }}
"#
            );
            if wide {
                facts += &format!(
                    r#"  have raw{i} "!x. {x} <= x /\ x < {x} + 8 * {y} ==> R x /\ ~((duo_regs r p s) 31 <= x + {need} /\ x < (duo_regs r p s) 31)" {{ rewrite [fields]; assumption }}
  have view{i} "{updated} = {outer}" {{ apply duo_words; assumption }}
"#
                );
            } else {
                facts += &format!(
                    r#"  have raw{i} "!i. i < {y} ==> R ({x} + i) /\ ~((duo_regs r p s) 31 <= {x} + i + {need} /\ {x} + i < (duo_regs r p s) 31)"
    {{ rewrite [fields]; intro
      have range "!x. r {i} <= x /\ x < r {i} + r {j} ==> R x /\ ~(s <= x + {need} /\ x < s)" {{ assumption }}
      apply range >> arith }}
  have view{i} "{updated} = {outer}" {{ apply duo_byte_view {{ rewrite [fields] }} {{ assumption }} }}
"#
                );
            }
            inputs.push(outer);
            valid.push(inner);
            project += &format!(", view{i}");
            i += 2;
        }
        if let Some(source) = written {
            let (a, n) = span(source.base, source.stride == 8);
            for (i, (base, wide)) in others.into_iter().enumerate() {
                let (b, m) = span(base, wide);
                reads += &format!(r" /\
  (!i j. i < {n} ==> j < {m} ==> ~({a} + i = {b} + j))");
                let moved = |t: &str| t.replace("r ", "(duo_regs r p s) ");
                facts += &format!(
                    "\n  have apart{i} \"!i j. i < {} ==> j < {} ==> ~({} + i = {} + j)\" {{ rewrite [fields]; assumption }}",
                    moved(&n), moved(&m), moved(&a), moved(&b)
                );
            }
        }
        let bound = |value: &str| {
            let limit = match self.result.as_str() {
                "u8" => "256",
                "u16" => "65536",
                "u32" => "4294967296",
                "u64" => "WORD",
                _ => return String::new(),
            };
            format!(r" /\ {value} < {limit}")
        };
        let (finish, shared) = match written {
            Some(_) => (include_str!("../mutfinish.thy"), include_str!("../mutpair.thy")),
            None => (include_str!("../loanfinish.thy"), include_str!("../pairentry.thy")),
        };
        let (head, finish, prefix, resume, count, returns) = if self.source.is_some() {
            (
                include_str!("../loanentry.thy"),
                finish,
                60,
                28,
                1,
                r"a + sq_at u 0 <= r @SIZE@ /\ k 1 = sq_at u 0 /\ k 0 = r @BASE@ + @STRIDE@ * a",
            )
        } else {
            (
                include_str!("../resultentry.thy"),
                include_str!("../resultfinish.thy"),
                48,
                24,
                2,
                r"k 1 <= 1 /\ k 1 = sq_at u 0 /\ k 0 = (if sq_at u 0 = 0 then a else sq_at u 1)",
            )
        };
        let mut script = format!("{head}\n{shared}")
            .replace("@RETURNS@", returns)
            .replace("@FINISH@", finish.trim_end())
            .replace("@PREFIX@", &prefix.to_string())
            .replace("@RESUME@", &resume.to_string())
            .replace("@INSTRUCTIONS@", &(prefix / 4).to_string())
            .replace("@COUNT@", &count.to_string())
            .replace("@OUTBYTES@", &(count * 8).to_string());
        if let Some(source) = self.source {
            let wide = source.stride == 8;
            let (a, n) = span(source.base, wide);
            let cell = |heap: &str| match wide {
                true => format!("load 8 {heap} ({a} + 8 * i)"),
                false => format!("{heap} ({a} + i)"),
            };
            script = script
                .replace("@T@", if source.write { " t" } else { "" })
                .replace("@SRC@", &format!(r"{a} <= x /\ x < {a} + {n}"))
                .replace("@CELL1@", &cell("h1"))
                .replace("@CELLM@", &cell("m"))
                .replace("@BASE@", &source.base.to_string())
                .replace("@SIZE@", &(source.base + 1).to_string())
                .replace("@STRIDE@", &source.stride.to_string())
                .replace("@MUL@", if source.stride == 8 { "8 * " } else { "" });
        }
        Ok(script
            .replace("@BOUND_CALL@", &bound("(k 0)"))
            .replace("@BOUND_VALUE@", &bound("a"))
            .replace(
                "@FRAME_LEMMAS@",
                include_str!("../entryframe.thy").trim_end(),
            )
            .replace("@FRAME@", &frame.to_string())
            .replace("@NEED@", &need.to_string())
            .replace("@POINTER@", &pointer.to_string())
            .replace("@LENGTH@", &length.to_string())
            .replace("@FIELDS@", &fields)
            .replace("@INPUTS@", &inputs.join(" "))
            .replace("@VALID@", &valid.join(" "))
            .replace("@SLICEFACTS@", facts.trim_end())
            .replace("@PROJECT@", &project)
            .replace("@READS@", &reads))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{parse, Item};

    fn signature(code: &str) -> FnDef {
        let Item::Fn(f) = parse(code).unwrap().remove(0) else {
            panic!()
        };
        f
    }

    #[test]
    fn public_signature_has_no_caller_status_slice() {
        let f = signature(include_str!("../../../examples/pairlib/lookup.pel"));
        let pair = ResultEntry::new(&f).unwrap().unwrap();
        assert_eq!(
            pair.abi(),
            "ARM64 function (&[u8], &[u64], usize, usize) -> Result<usize, usize> (payload, tag)"
        );
        assert_eq!(pair.registers, 6);
        let plain =
            signature("pub fn main(out: &mut [u64]) -> (r: usize) ensures r == 0 { return 0; }");
        assert!(ResultEntry::new(&plain).unwrap().is_none());
        let mut over = f.clone();
        over.params
            .insert(0, ("extra".into(), Type::Name("usize".into(), None)));
        assert!(ResultEntry::new(&over).is_err());
        let mut mutable = f;
        mutable.params[0].1 = Type::Slice(true, "u8".into(), None);
        assert!(ResultEntry::new(&mutable).is_err());
    }

    #[test]
    fn mutable_loan_names_the_written_source() {
        let f = signature(include_str!("../../../examples/lendlib/stamp.pel"));
        let entry = ResultEntry::new(&f).unwrap().unwrap();
        assert_eq!(
            entry.abi(),
            "ARM64 function (&[u64], &mut [u8], usize, usize) -> &mut [u8] (from argument 2, pointer, length)"
        );
        let script = entry
            .proof("theorem program_machine_code: stack R W r 16 /\\")
            .unwrap();
        assert!(!script.contains('@'));
        let claim = script
            .split_once("theorem duo_machine_code:")
            .unwrap()
            .1
            .split_once("proof")
            .unwrap()
            .0;
        for part in [
            r"(!x. r 2 <= x /\ x < r 2 + r 3 ==> R x /\ W x /\ ~(r 31 <= x + 48 /\ x < r 31))",
            r"(!x. r 0 <= x /\ x < r 0 + 8 * r 1 ==> R x /\ ~(r 31 <= x + 48 /\ x < r 31))",
            r"(!i j. i < r 3 ==> j < 8 * r 1 ==> ~(r 2 + i = r 0 + j))",
            r"sq_len t = r 3 /\ (!i. i < r 3 ==> h1 (r 2 + i) = sq_at t i)",
            r"~(r 2 <= x /\ x < r 2 + r 3) ==> h1 x = h x",
            "k 0 = r 2 + 1 * a",
        ] {
            assert!(claim.contains(part), "{part}\n{claim}");
        }
        let mut shared = f.clone();
        shared.params[1].1 = Type::Slice(false, "u8".into(), None);
        assert!(ResultEntry::new(&shared).is_err());
        let mut both = f;
        both.params[0].1 = Type::Slice(true, "u64".into(), None);
        assert!(ResultEntry::new(&both).is_err());
    }

    #[test]
    fn bridge_proves_success_width_without_limiting_errors() {
        for (ty, limit) in [
            ("u8", "256"),
            ("u16", "65536"),
            ("u32", "4294967296"),
            ("u64", "WORD"),
            ("usize", ""),
        ] {
            let f = signature(&format!("pub fn main() -> (r: Result<{ty}, usize>) ensures !r.is_ok() && r.error() == usize::max() {{ return Err(usize::max()); }}"));
            let entry = ResultEntry::new(&f).unwrap().unwrap();
            assert_eq!(
                entry.abi(),
                format!("ARM64 function () -> Result<{ty}, usize> (payload, tag)")
            );
            let script = entry
                .proof("theorem program_machine_code: stack R W r 16 /\\")
                .unwrap();
            assert!(!script.contains('@'));
            let claim = script
                .split_once("theorem duo_machine_code:")
                .unwrap()
                .1
                .split_once("proof")
                .unwrap()
                .0;
            assert!(claim.contains("stack R W r 48"));
            if limit.is_empty() {
                assert!(!claim.contains("a < "));
            } else {
                assert!(claim.contains(&format!("a < {limit}")));
                assert!(!claim.contains(&format!("k 0 < {limit}")));
            }
        }
    }
}
