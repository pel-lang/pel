use super::super::data::literal;
use super::local::{decoding, distances, sites};
use super::{place, Data, Part};
use std::fmt::Write;

impl Data {
    pub(super) fn installation(&self) -> &'static str {
        if self.gaps.is_empty() {
            "installed code_image"
        } else {
            "installed_parts"
        }
    }

    pub(in crate::flow) fn image_claim(&self, size: usize) -> String {
        if self.gaps.is_empty() {
            return format!(
                r#"theorem exact_image: request body
proof
  have len "extent body = {size}" {{ simp [body_def, extent_def] }}"#
            );
        }
        let condition = installed(size);
        format!(
            r#"theorem exact_image: layouts request
proof
  apply lay_out
  intro
  have install_image "{condition}" {{ assumption }}
  have len "extent body = {size}" {{ assumption }}"#
        )
    }
}

fn installed(size: usize) -> String {
    format!("!mem p. aligned p ==> loaded body mem p ==> p + {size} < WORD ==> installed_parts (within p (p + {size}) (fetch mem)) p")
}

fn block(out: &mut String, offsets: &mut Vec<usize>, bytes: &[u8]) -> usize {
    let index = offsets.len() - 1;
    offsets.push(offsets[index] + bytes.len());
    writeln!(
        out,
        r#"define slice{index} = {};
theorem length{index}: extent slice{index} = {}
proof simp [slice{index}_def, extent_def] qed"#,
        literal(bytes),
        bytes.len()
    )
    .unwrap();
    index
}

pub(super) fn image(out: &mut String, parts: &[Part], data: &Data, tags: &[usize]) {
    let size = data.code;
    let mut offsets = vec![0];
    let mut clauses = Vec::new();
    let mut steps = String::new();
    let mut variables = Vec::new();
    let mut premises = String::new();
    let mut lengths = String::new();
    let read = format!("(within p (p + {size}) (fetch mem))");
    for &i in &data.order {
        if let Some(bytes) = data.gaps.get(&i) {
            let j = offsets.len() - 1;
            let length = bytes.len();
            offsets.push(offsets[j] + length);
            variables.push(format!("slice{j}"));
            write!(premises, "extent slice{j} = {length} ==> ").unwrap();
            writeln!(
                lengths,
                r#"  have length{j} "extent slice{j} = {length}" {{ assumption }}"#
            )
            .unwrap();
        }
        let part = &parts[i];
        let tag = tags[i];
        let base = part.code.base;
        let addr = place(base);
        let ops = part.list().collect::<Vec<_>>();
        let bytes = crate::arm::bytes(&ops);
        let j = block(out, &mut offsets, &bytes);
        let given = distances(&sites(parts, i), &[]);
        let args = given
            .split_whitespace()
            .map(|d| format!(" \"{d}\""))
            .collect::<String>();
        let code = format!("(list{tag}{given} Nil)");
        let decode = decoding(ops.iter().any(|op| op.term().starts_with("Wide")));
        writeln!(
            out,
            r#"theorem decode{j}: !mem p.
  aligned p /\ loaded slice{j} mem p ==> installed {code} (fetch mem) p
proof
  unfold [slice{j}_def, list{tag}_def]
  {decode}
  intro; apply load_nil >> assumption
qed"#
        )
        .unwrap();
        if base > 0 {
            writeln!(steps, r#"  have align{j} "aligned {addr}" {{ have root "aligned p" {{ assumption }}; unfold_at root [aligned_def]; unfold [aligned_def]; exists "k + {}"; arith }}"#, base/4).unwrap();
        }
        let len = bytes.len();
        clauses.push(format!("code{tag} f {addr}{given}"));
        writeln!(
            steps,
            r#"  have size{j} "size {code} = {len}" {{ simp [list{tag}_def, size_def] }}
  have live{j} "installed {code} {read} {addr}"
  {{ apply installed_within {{ apply decode{j} >> assumption }} {{ arith }} {{ rewrite [size{j}]; arith }} }}
  have proved{j} "code{tag} {read} {addr}{given} /\ installed Nil {read} ({addr} + {len})"
  {{ apply cut{tag} "{read}" "{addr}"{args}; assumption }}
  cases proved{j}"#
        ).unwrap();
    }
    let count = offsets.len() - 1;
    let extent = (0..count)
        .map(|j| format!(", length{j}"))
        .collect::<String>();
    let tail = |start| {
        let mut text = String::new();
        for j in start..count {
            write!(text, "(join slice{j} ").unwrap();
        }
        text.push_str("End");
        text.extend(std::iter::repeat_n(')', count - start));
        text
    };
    writeln!(
        out,
        r#"define installed_parts (f:num -> instr) p = {};
define layouts (claim:bytes -> bool) = !{}. {premises}claim {};
theorem lay_out: !claim. (!body. extent body = {size} ==> ({}) ==> claim body) ==> layouts claim
proof
  intro; unfold [layouts_def]; intro
{lengths}  apply h1
  {{ simp [grouped_size{extent}, extent_def] }}
  {{ intro"#,
        clauses.join(" /\\ "),
        variables.join(" "),
        tail(0),
        installed(size),
    )
    .unwrap();
    for j in 0..count {
        let here = place(offsets[j]);
        let next = place(offsets[j + 1]);
        let rest = tail(j + 1);
        writeln!(out,r#"  have fragment{j} "loaded slice{j} mem {here} /\ loaded {rest} mem ({here} + extent slice{j})"
  {{ apply grouped_load; assumption }}
  have at{j} "{here} + extent slice{j} = {next}" {{ rewrite [length{j}]; arith }}
  unfold_at fragment{j} [at{j}]"#).unwrap();
    }
    writeln!(
        out,
        "{steps}  unfold [installed_parts_def]; conjs >> assumption }}\nqed"
    )
    .unwrap();
}
