use super::suffix;
use crate::ir::Graph;
use crate::storage::{Destruction, Memory};
use crate::tree::{Type, Unit};
use std::collections::BTreeMap;
use std::fmt::Write;

struct Row<'a> {
    drop: &'a Destruction,
    stride: usize,
    children: Vec<Option<usize>>,
}

fn components(rows: &[Row]) -> Vec<Vec<usize>> {
    let n = rows.len();
    let mut parents = vec![vec![]; n];
    for (i, row) in rows.iter().enumerate() {
        for &j in row.children.iter().flatten() {
            parents[j].push(i);
        }
    }
    let mut seen = vec![false; n];
    let mut order = Vec::new();
    for i in 0..n {
        if seen[i] {
            continue;
        }
        let mut stack = vec![(i, false)];
        while let Some((j, finished)) = stack.pop() {
            if finished {
                order.push(j);
            } else if !seen[j] {
                seen[j] = true;
                stack.push((j, true));
                stack.extend(rows[j].children.iter().flatten().map(|&k| (k, false)));
            }
        }
    }
    let mut groups = Vec::new();
    for i in order.into_iter().rev() {
        if !seen[i] {
            continue;
        }
        let mut group = Vec::new();
        let mut stack = vec![i];
        while let Some(j) = stack.pop() {
            if seen[j] {
                seen[j] = false;
                group.push(j);
                stack.extend(&parents[j]);
            }
        }
        group.sort_unstable();
        groups.push(group);
    }
    groups
}

#[derive(Default)]
struct Walk {
    targets: String,
    cells: String,
    links: String,
    states: String,
    bases: String,
    visits: String,
    next: usize,
}

impl Walk {
    fn label(&mut self, name: &str) -> usize {
        let code = self.next;
        self.next += 1;
        writeln!(self.targets, "    i64 {code}, label %{name}").unwrap();
        code
    }

    fn edge(&mut self, from: &str, cell: &str, link: &str, state: usize) {
        write!(self.cells, ", [ %{cell}, %{from} ]").unwrap();
        write!(self.links, ", [ %{link}, %{from} ]").unwrap();
        write!(self.states, ", [ {state}, %{from} ]").unwrap();
    }

    fn descend(
        &mut self,
        slot: &str,
        cell: &str,
        offset: usize,
        child_name: &str,
        target: usize,
        last: bool,
    ) -> usize {
        let k = self.next;
        let delta = -(offset as i64);
        self.label(&format!("resume{k}"));
        self.edge(&format!("down{k}"), &format!("child{k}"), slot, target);
        writeln!(
            self.visits,
            "  %view{k} = load %View, ptr %{slot}, align 8
  %raw{k} = extractvalue %View %view{k}, 1"
        )
        .unwrap();
        let (length, state) = if last {
            writeln!(
                self.visits,
                "  %count{k} = and i64 %raw{k}, 9223372036854775807
  %flag{k} = and i64 %raw{k}, -9223372036854775808
  %tag{k} = or i64 %flag{k}, {k}"
            )
            .unwrap();
            (format!("%count{k}"), format!("%tag{k}"))
        } else {
            (format!("%raw{k}"), k.to_string())
        };
        writeln!(
            self.visits,
            "  %empty{k} = icmp eq i64 {length}, 0
  br i1 %empty{k}, label %skip{k}, label %down{k}
down{k}:
  %data{k} = extractvalue %View %view{k}, 0
  %child{k} = call ptr @pel.begin.{child_name}(ptr %data{k}, i64 {length}, i64 0)
  %first{k} = insertvalue %View poison, ptr %link, 0
  %save{k} = insertvalue %View %first{k}, i64 {state}, 1
  store %View %save{k}, ptr %{slot}, align 8
  br label %walk
skip{k}:
  store %View zeroinitializer, ptr %{slot}, align 8
  br label %after{k}
resume{k}:
  %back{k} = getelementptr i8, ptr %cursor, i64 {delta}
  br label %after{k}
after{k}:
  %cell{k} = phi ptr [ %{cell}, %skip{k} ], [ %back{k}, %resume{k} ]"
        )
        .unwrap();
        if last {
            writeln!(
                self.visits,
                "  %final{k} = phi i64 [ %raw{k}, %skip{k} ], [ %encoded, %resume{k} ]"
            )
            .unwrap();
        }
        k
    }

    fn emit(self, root: &str, text: &mut String) {
        text.push_str(
            &include_str!("walk.ll")
                .replace("@ROOT@", root)
                .replace("@TARGETS@", &self.targets)
                .replace("@CELLS@", &self.cells)
                .replace("@LINKS@", &self.links)
                .replace("@STATES@", &self.states)
                .replace("@BASES@", &self.bases)
                .replace("@VISITS@", &self.visits),
        );
    }
}

fn cycle(memory: &Memory, rows: &[Row], ids: &[usize], text: &mut String) {
    let mut walk = Walk::default();
    let root = &rows[ids[0]].drop.name;
    let entries: BTreeMap<_, _> = ids
        .iter()
        .map(|&i| (i, walk.label(&format!("row{i}"))))
        .collect();
    for &i in ids {
        let row = &rows[i];
        let stride = row.stride;
        let entry = entries[&i];
        let last = row
            .children
            .iter()
            .rposition(|c| c.is_some_and(|id| entries.contains_key(&id)))
            .unwrap();
        let mark = row.drop.fields[last].0 + 8;
        text.push_str(
            &include_str!("cycle.ll")
                .replace("@TYPE@", &row.drop.name)
                .replace("@ROOT@", root)
                .replace("@STRIDE@", &stride.to_string())
                .replace("@MARK@", &mark.to_string())
                .replace("@ENTRY@", &entry.to_string()),
        );
        let mut cell = "cursor".to_owned();
        let mut end = 0;
        writeln!(walk.visits, "row{i}:").unwrap();
        for (j, &(offset, inner)) in row.drop.fields.iter().enumerate() {
            let slot = format!("slot{i}.{j}");
            writeln!(
                walk.visits,
                "  %{slot} = getelementptr i8, ptr %{cell}, i64 {offset}"
            )
            .unwrap();
            let Some(child) = row.children[j].filter(|k| entries.contains_key(k)) else {
                let callee = suffix(memory, inner);
                writeln!(walk.visits, "  call void @pel.release{callee}(ptr %{slot})").unwrap();
                continue;
            };
            let k = walk.descend(
                &slot,
                &cell,
                offset,
                &rows[child].drop.name,
                entries[&child],
                j == last,
            );
            end = k;
            cell = format!("cell{k}");
        }
        if !walk.bases.is_empty() {
            walk.bases.push_str(", ");
        }
        write!(walk.bases, "[ %{cell}, %after{end} ]").unwrap();
        writeln!(
            walk.visits,
            "  %bottom{i} = icmp slt i64 %final{end}, 0
  br i1 %bottom{i}, label %complete, label %prev{i}
prev{i}:
  %prior{i} = getelementptr i8, ptr %{cell}, i64 -{stride}
  br label %walk"
        )
        .unwrap();
        walk.edge(&format!("prev{i}"), &format!("prior{i}"), "link", entry);
    }
    walk.emit(root, text);
}

fn trim(memory: &Memory, row: &Row, text: &mut String) {
    let mut fields = String::new();
    for &(offset, inner) in &row.drop.fields {
        let child = suffix(memory, inner);
        writeln!(fields,"  %ptr{offset} = getelementptr i8, ptr %cell, i64 {offset}\n  call void @pel.release{child}(ptr %ptr{offset})").unwrap();
    }
    text.push_str(
        &include_str!("trim.ll")
            .replace("@TYPE@", &row.drop.name)
            .replace("@STRIDE@", &row.stride.to_string())
            .replace("@FIELDS@", &fields),
    );
    text.push('\n');
}

pub(super) fn emit(memory: &Memory, graphs: &[Graph], text: &mut String) {
    let units = graphs
        .iter()
        .flat_map(|g| &g.places)
        .filter_map(|v| match v.ty {
            Type::Buffer(unit) | Type::Edit(unit) => Some(unit),
            _ => None,
        });
    let releases = memory.releases(units);
    let ids: BTreeMap<_, _> = releases
        .iter()
        .copied()
        .enumerate()
        .map(|(i, (id, _))| (id, i))
        .collect();
    let rows: Vec<_> = releases
        .into_iter()
        .map(|(id, drop)| Row {
            drop,
            stride: memory.stride(Unit::Row(id)),
            children: drop
                .fields
                .iter()
                .map(|&(_, u)| match u {
                    Unit::Row(k) => ids.get(&k).copied(),
                    _ => None,
                })
                .collect(),
        })
        .collect();
    let mut cyclic = vec![false; rows.len()];
    for group in components(&rows) {
        if group.len() > 1 || rows[group[0]].children.contains(&Some(group[0])) {
            cycle(memory, &rows, &group, text);
            for id in group {
                cyclic[id] = true;
            }
        }
    }
    for (id, row) in rows.iter().enumerate() {
        if !cyclic[id] {
            trim(memory, row, text);
        }
        let inline = if cyclic[id] { " noinline" } else { "" };
        text.push_str(
            &include_str!("../destruct.ll")
                .replace("@TYPE@", &row.drop.name)
                .replace("@INLINE@", inline),
        );
    }
}
