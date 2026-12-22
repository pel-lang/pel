pub(crate) fn instructions(
    printed: &str,
    name: &str,
    part: &str,
) -> Result<Vec<(String, Vec<u64>)>, String> {
    let head = format!("print {name}_{part} = ");
    let line = printed
        .lines()
        .find(|l| l.starts_with(&head))
        .ok_or("sep: no code")?;
    crate::caller::instrs(line)
        .into_iter()
        .map(|ins| {
            if ins.starts_with("Ext ") || ins.starts_with("Vector ") {
                return crate::opt::decode_extended(&ins)
                    .ok_or_else(|| format!("sep: instruction {ins}"));
            }
            let mut it = ins.split_whitespace();
            let op = it.next().ok_or("sep: code")?.to_string();
            let args = it
                .map(|a| a.parse::<u64>().map_err(|_| format!("sep: operand {a}")))
                .collect::<crate::Res<Vec<u64>>>()?;
            Ok((op, args))
        })
        .collect()
}

#[derive(Debug, PartialEq)]
pub(crate) struct Place {
    pub pc: usize,
    pub entries: Option<Vec<usize>>,
}

pub(crate) fn places(printed: &str, name: &str, count: usize) -> Result<Vec<Place>, String> {
    if count == 0 {
        return Ok(vec![]);
    }
    let code = instructions(printed, name, "marked")?;
    let body = instructions(printed, name, "code")?;
    if code.len() != body.len() + 2 * count {
        return Err("unexpected size after erasing assertion markers".into());
    }
    positions(&code, count)
}

fn positions(code: &[(String, Vec<u64>)], count: usize) -> Result<Vec<Place>, String> {
    let mut marks = vec![];
    let mut jumps = vec![];
    let mut positions = vec![];
    let mut at = 0;
    while at < code.len() {
        let (op, args) = &code[at];
        let pc = 4 * (at - 2 * marks.len());
        positions.push(Some(pc));
        let marker = matches!(args.as_slice(), [10, n] if (*n as usize).wrapping_sub(crate::direct::MARK) < count);
        if op == "Movz"
            && marker
            && code
                .get(at + 1)
                .is_some_and(|(op, args)| op == "Mov" && args == &[9, 10])
        {
            if args[1] as usize != crate::direct::MARK + marks.len() {
                return Err("drive: ambiguous assertion markers".into());
            }
            marks.push((pc, at));
            positions.push(None);
            at += 2;
            continue;
        }
        if matches!(
            op.as_str(),
            "Branch" | "Bne" | "Beq" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz"
        ) {
            let offset = *args.last().ok_or("drive: missing branch displacement")? as i64;
            if offset > 0 {
                let end = at
                    .checked_add(offset as usize / 4)
                    .filter(|&to| offset % 4 == 0 && to <= code.len());
                jumps.push((pc, end.ok_or("drive: invalid branch displacement")?));
            }
        }
        at += 1;
    }
    if marks.len() != count {
        return Err("drive: missing assertion marker".into());
    }
    positions.push(Some(4 * (at - 2 * marks.len())));
    let mut targets = std::collections::BTreeMap::new();
    for (origin, target) in jumps {
        let pc = positions[target].ok_or("drive: a branch enters an assertion marker")?;
        targets
            .entry(pc)
            .or_insert_with(Vec::new)
            .push((origin, target));
    }
    Ok(marks
        .into_iter()
        .map(|(pc, at)| {
            let entries = targets.get(&pc).and_then(|edges| {
                edges.iter().any(|&(_, to)| to > at).then(|| {
                    edges
                        .iter()
                        .filter_map(|&(from, to)| (to <= at).then_some(from))
                        .collect()
                })
            });
            Place { pc, entries }
        })
        .collect())
}

#[cfg(test)]
mod tests {
    fn marked(list: &[&str]) -> Vec<(String, Vec<u64>)> {
        let code: Vec<_> = list.iter().map(|s| s.to_string()).collect();
        let text = format!("print pel_f_marked = {}", crate::opt::term(&code));
        super::instructions(&text, "pel_f", "marked").unwrap()
    }

    #[test]
    fn branches_can_skip_part_of_a_group_of_assertions() {
        use super::Place;
        let printed = marked(&[
            "Movz 10 64000",
            "Mov 3 10",
            "Cbz 10 24",
            "Cbz 10 12",
            "Movz 10 64000",
            "Mov 9 10",
            "Movz 10 64001",
            "Mov 9 10",
            "Movz 10 64002",
            "Mov 9 10",
            "Ret",
        ]);
        assert_eq!(
            super::positions(&printed, 3).unwrap(),
            vec![
                Place {
                    pc: 16,
                    entries: Some(vec![])
                },
                Place {
                    pc: 16,
                    entries: Some(vec![12])
                },
                Place {
                    pc: 16,
                    entries: None
                },
            ]
        );
    }

    #[test]
    fn assertion_edges_require_complete_unambiguous_markers() {
        for list in [
            vec!["Movz 10 64000", "Mov 4 10"],
            vec!["Movz 10 64000", "Mov 9 10", "Movz 10 64000", "Mov 9 10"],
            vec!["Bne 8", "Movz 10 64000", "Mov 9 10"],
            vec!["Branch 7", "Movz 10 64000", "Mov 9 10"],
        ] {
            assert!(super::positions(&marked(&list), 1).is_err());
        }
    }
}
