use super::{specs, Shape};
use crate::Res;

pub(super) struct Lemma {
    pub(super) prepare: String,
    pub(super) solve: String,
}

pub(super) fn tail(code: &[(String, Vec<u64>)], pc: usize) -> Res<(usize, u64, u64)> {
    let slice = code.get(pc / 4..).ok_or("sep: map tail")?;
    let Some((_, a)) = slice.first().filter(|(op, _)| op == "Ldrb") else {
        return Err("sep: no scalar tail".into());
    };
    let [_, base, index] = a.as_slice() else {
        return Err("sep: bad scalar read".into());
    };
    let back = slice
        .iter()
        .position(|(op, a)| op == "Blo" && a.first().is_some_and(|n| *n >= 1 << 63))
        .ok_or("sep: missing tail backedge")?;
    Ok((pc + (back + 1) * 4, *index, base + 1))
}

type Instruction = (String, Vec<u64>);

pub(super) struct Chunk {
    pub(super) pc: usize,
    pub(super) index: u64,
    pub(super) offset: u64,
    span: u64,
    src: u64,
    dst: u64,
}

pub(super) fn chunks(pc: usize, block: &[Instruction]) -> Res<Vec<Chunk>> {
    let mut chunks = Vec::new();
    let mut stores = block
        .iter()
        .enumerate()
        .filter(|(_, (op, _))| op == "Vstore");
    let mut before = 0;
    let mut limit = 0;
    for (pos, (_, a)) in block.iter().enumerate().filter(|(_, (op, _))| op == "Vldr") {
        let [span, _, src, at] = *a.as_slice() else {
            return Err("sep: invalid vector load".into());
        };
        let (end, (_, fields)) = stores.next().ok_or("sep: missing vector store")?;
        let [width, _, dst, into] = *fields.as_slice() else {
            return Err("sep: invalid vector store".into());
        };
        if pos != limit || end <= pos || at != into || span != width || !matches!(span, 8 | 16) {
            return Err("sep: inconsistent vector transfers".into());
        }
        let (point, index) = if before == 0 {
            (pc, at)
        } else {
            let (op, args) = &block[pos - 1];
            let [temp, base, delta] = *args.as_slice() else {
                return Err("sep: invalid vector address".into());
            };
            if op != "Addi" || temp != at || base == temp || delta != before {
                return Err("sep: wrong vector offset".into());
            }
            (pc + 4 * (pos - 1), base)
        };
        if chunks
            .first()
            .is_some_and(|c: &Chunk| (c.index, c.src, c.dst, c.span) != (index, src, dst, span))
        {
            return Err("sep: inconsistent vector cursor or array".into());
        }
        chunks.push(Chunk {
            pc: point,
            index,
            offset: before,
            span,
            src,
            dst,
        });
        limit = end + 2;
        before += span;
    }
    if chunks.is_empty() || stores.next().is_some() {
        return Err("sep: unpaired vector transfers".into());
    }
    Ok(chunks)
}

pub(super) fn proof(
    s: &Shape,
    code: &[Instruction],
    block: &[Instruction],
    facts: &mut Vec<String>,
    part: &Chunk,
) -> Res<Lemma> {
    let Chunk {
        src,
        dst,
        offset: before,
        index,
        span,
        ..
    } = part;
    let (k, input) = s
        .pieces
        .iter()
        .enumerate()
        .find(|(_, p)| !p.wide && !p.mutable && p.base as u64 == *src)
        .ok_or("sep: map needs a shared byte source")?;
    let output = s
        .pieces
        .iter()
        .find(|p| !p.wide && p.mutable && p.base as u64 == *dst)
        .ok_or("sep: map needs an exclusive byte destination")?;
    let (_, check) = block
        .iter()
        .find(|(op, _)| op == "Cmp")
        .ok_or("sep: no map limit")?;
    let [last, offset] = check.as_slice() else {
        return Err("sep: bad map limit".into());
    };
    if offset != index {
        return Err("sep: wrong map index".into());
    }
    let total = block
        .iter()
        .filter(|(op, _)| op == "Vstore")
        .map(|(_, args)| args[0])
        .sum::<u64>();
    let cursor = if *before == 0 {
        format!("r1 {index}")
    } else {
        format!("(r1 {index} + {before})")
    };
    facts.push(format!(
        "r1 {last} + {total} = r {} /\\ r1 {index} <= r1 {last}",
        input.len
    ));
    let data = &input.seq;
    let count = input.len;
    let room = output.len;
    let (rewrite, condition, proof) = if let Some((_, a)) =
        code.iter().find(|(op, _)| op == "Vdup8")
    {
        let [v, r] = a.as_slice() else {
            return Err("sep: bad vector parameter".into());
        };
        facts.push(format!("lane_read r1 {v} = lane_clip (vdup8 (r {r}))"));
        (
            "lane_capped",
            format!("sq_at {data} j <= r {r}"),
            format!(
                r#"have adjusted "!j. j < r {count} ==> MOD (MIN (sq_at {data} j) (MOD (r {r}) 256)) 256 = (if sq_at {data} j <= r {r} then sq_at {data} j else r {r})" {{
      intro; apply lane_cap {{ apply bsource; assumption }} {{ arith }} }}"#
            ),
        )
    } else {
        let imm = |reg| {
            code.iter()
                .find_map(|(op, a)| match a.as_slice() {
                    [d, lo, hi] if op == "Vimm8" && *d == reg && *lo < 32 && *hi < 8 => {
                        Some(lo + 32 * hi)
                    }
                    _ => None,
                })
                .ok_or("sep: missing vector constant")
        };
        if block.iter().any(|(op, _)| op == "Vceq") {
            let key = imm(1)?;
            let masked = block.iter().any(|(op, _)| op == "Vmin");
            let delta = if masked { imm(3)? } else { 255 };
            for (v, value) in [(1, key), (3, delta)] {
                if v == 1 || masked {
                    facts.push(format!(
                        "lane_read r1 {v} = lane_clip (vimm8 {} {})",
                        value % 32,
                        value / 32
                    ));
                }
            }
            (
                if masked { "lane_masked" } else { "lane_full" },
                format!("sq_at {data} j = {key}"),
                format!(
                    r#"have adjusted "!j. j < r {count} ==> lane_replace (sq_at {data} j) {key} {delta} = (if sq_at {data} j = {key} then MOD ({key} + {delta}) 256 else sq_at {data} j)" {{
      intro; apply lane_match {{ apply bsource; assumption }} {{ simp }} {{ simp }} }}"#
                ),
            )
        } else {
            let (start, width, shift) = (imm(1)?, imm(2)?, imm(3)?);
            for (v, value) in [start, width, shift].into_iter().enumerate() {
                facts.push(format!(
                    "lane_read r1 {} = lane_clip (vimm8 {} {})",
                    v + 1,
                    value % 32,
                    value / 32
                ));
            }
            let low = (256 - start) % 256;
            let high = low + width;
            if high >= 256 {
                return Err("sep: wrapped interval".into());
            }
            let apply = if high + shift < 256 {
                "lane_add"
            } else if low + shift >= 256 {
                "lane_sub"
            } else {
                "lane_shift"
            };
            let result = |x: &str| {
                let changed = match apply {
                    "lane_add" => format!("{x} + {shift}"),
                    "lane_sub" => format!("DIFF {x} {}", 256 - shift),
                    _ => format!("MOD ({x} + {shift}) 256"),
                };
                format!(
                    r#"lane_adjust {x} {start} {width} {shift} = (if {low} <= {x} /\ {x} <= {high} then {changed} else {x})"#
                )
            };
            let rule = result("x");
            let assertion = result(&format!("(sq_at {data} j)"));
            (
                "lane_adjusted",
                format!(r#"{low} <= sq_at {data} j /\ sq_at {data} j <= {high}"#),
                format!(
                    r#"have rule "!x. x < 256 ==> {rule}" {{
          intro; apply {apply} >> {{ assumption | simp }} }}
        have adjusted "!j. j < r {count} ==> {assertion}" {{
          intro; apply rule; apply bsource; assumption }}"#
                ),
            )
        }
    };
    let prepare = format!(
        r#"apply cs_bytes "{k}" "r {src}" "r {count}" "{data}" {{ right; simp [pnth_def] }}
    take "bsource"
    {proof}
    "#
    );
    let all = specs();
    let unfold = match all.strip_suffix(", ") {
        Some(names) => format!("simp_all [{names}]; "),
        None => String::new(),
    };
    let matched = match rewrite {
        "lane_masked" | "lane_full" => "simp [lane_replace_def] | ",
        _ => "",
    };
    let solve = format!(
        r#"simp | {{ repeat {{ repeat {{ apply abi_low {{ arith }} }}; apply abi_lane {{ arith }} }}; repeat {{ apply abi_low {{ arith }} }}; assumption }} | {{ simp [UPDATE_def, sq_len_put, {rewrite}]; intro_as "j"; intro; cases "j < {cursor}" {{ have neg "~({cursor} <= j)" {{ arith }}; simp; insts }} {{ cases "j < {cursor} + {span}" {{ have ge "{cursor} <= j" {{ arith }}; have lim "j < r {count}" {{ arith }}; have room "j < r {room}" {{ arith }}; note a adjusted "j"; simp [a]; {unfold}cases "{condition}" >> {{ {matched}simp | {{ simp; diffs; arith }} | {{ simp; arith }} | clash | absurd | arith }} }} {{ absurd | arith | {{ simp; insts }} }} }} }} | {{ simp [UPDATE_def, sq_len_put]; {{ arith | {{ diffs; arith }} }} }} | arith | {{ diffs; arith }}"#
    );
    Ok(Lemma { prepare, solve })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Vec<Instruction> {
        vec![
            ("Vldr".into(), vec![16, 0, 0, 5]),
            ("Vstore".into(), vec![16, 4, 2, 5]),
            ("Addi".into(), vec![13, 5, 16]),
            ("Vldr".into(), vec![16, 0, 0, 13]),
            ("Vstore".into(), vec![16, 4, 2, 13]),
        ]
    }

    #[test]
    fn each_block_resumes_before_its_own_address_calculation() {
        let chunks = chunks(28, &sample()).unwrap();
        assert_eq!(
            chunks
                .iter()
                .map(|p| (p.pc, p.index, p.offset))
                .collect::<Vec<_>>(),
            vec![(28, 5, 0), (36, 5, 16)]
        );
    }

    #[test]
    fn reject_missing_reordered_and_inconsistent_transfers() {
        for i in 0..5 {
            let mut code = sample();
            code.remove(i);
            assert!(chunks(28, &code).is_err());
        }
        for (i, j, v) in [
            (2, 0, 5),
            (2, 1, 7),
            (2, 2, 15),
            (3, 0, 8),
            (3, 2, 1),
            (4, 3, 5),
        ] {
            let mut code = sample();
            code[i].1[j] = v;
            assert!(chunks(28, &code).is_err());
        }
        let mut code = sample();
        code.swap(3, 4);
        assert!(chunks(28, &code).is_err());
    }
}
