pub(crate) mod image;
pub(crate) mod facts;

use pel_optimizer::{optimize, Level};
pub use pel_optimizer::{choice, decode_extended, registers, rotated, Choice, Hints, Leaf};

fn wide() -> bool {
    crate::sepgen::chosen() && std::env::var("PEL_ISEL").as_deref() == Ok("1")
}

pub fn tidy(list: &[String], hints: &Hints) -> Option<(Vec<String>, Vec<String>)> {
    optimize(list, hints, Level::Flow, wide())
}

pub fn term(list: &[String]) -> String {
    let mut out = String::new();
    for ins in list {
        out += &match ins.contains(' ') {
            true => format!("Cons ({ins}) ("),
            false => format!("Cons {ins} ("),
        };
    }
    out + "Nil" + &")".repeat(list.len())
}

pub(crate) fn instructions(name: &str, printed: &str) -> Vec<String> {
    let tag = format!("print pel_{name}_marked");
    printed
        .lines()
        .find(|l| l.starts_with(&tag))
        .or_else(|| printed.lines().next())
        .map(crate::caller::instrs)
        .unwrap_or_default()
}

pub(crate) fn sep_bulk() -> bool {
    wide_homes() || std::env::var("PEL_SEP_BULK").as_deref() == Ok("1")
}

pub(crate) fn sep_pairs() -> bool {
    sep_bulk() && crate::sepgen::chosen() && (wide_homes() || std::env::var("PEL_SEP_PAIRS").as_deref() == Ok("1"))
}

pub(crate) fn sep_within() -> bool {
    sep_bulk() && (wide_homes() || std::env::var("PEL_SEP_WITHIN").as_deref() == Ok("1"))
}

pub(crate) fn wide_homes() -> bool {
    matches!(std::env::var("PEL_OPT").as_deref(), Ok("registers" | "values" | "lean" | "guided"))
}

pub(crate) fn call_mode() -> Option<pel_optimizer::CallMode> {
    use pel_optimizer::CallMode;
    match std::env::var("PEL_REUSE_REGS").as_deref() {
        Ok("1") => Some(CallMode::Local),
        Ok("2") => Some(CallMode::Joins),
        Ok("3") => Some(CallMode::Parameters),
        Ok("4") => Some(CallMode::Allocate),
        _ => None,
    }
}

pub(crate) fn shorter(
    code: &str,
    name: &str,
    input: &[String],
    hints: &Hints,
    timing: bool,
) -> Option<(String, pel_optimizer::Homes)> {
    let plain = std::env::var("PEL_OPT").is_ok_and(|v| v == "0");
    if input.is_empty() || plain && hints.selectors.is_empty() {
        return None;
    }
    let level = match std::env::var("PEL_OPT").as_deref() {
        _ if timing => Level::Basic,
        Ok("basic") => Level::Basic,
        Ok("flow") => Level::Flow,
        Ok("integer") if crate::sepgen::chosen() && !hints.scalar => Level::Flow,
        Ok("bulk" | "copies" | "registers" | "values" | "lean" | "guided") if sep_bulk() && crate::sepgen::chosen() && !hints.scalar && hints.leaf.is_some() => Level::FlowBulk,
        _ if crate::sepgen::chosen() && !hints.scalar => Level::FlowLoop,
        _ if crate::sepgen::chosen() => Level::Integer,
        Ok("integer") => Level::Integer,
        Ok("inline" | "loop") => Level::Loop,
        Ok("packed") => Level::Packed,
        Ok("bulk" | "copies" | "registers" | "values" | "lean" | "guided") => Level::Bulk,
        _ => Level::Stores,
    };
    let reuse = !timing && crate::sepgen::chosen() && call_mode().is_some();
    pel_optimizer::sep_within(!timing && sep_within());
    pel_optimizer::quiet_marks(!timing && (wide_homes() || std::env::var("PEL_MARKS").as_deref() == Ok("quiet")));
    let forward = !timing && std::env::var("PEL_FORWARD").as_deref() == Ok("1");
    let fused = match std::env::var("PEL_FUSE").as_deref() {
        Ok("1") if !timing => 1,
        Err(_) if !timing && (wide_homes() || reuse && hints.call_mode == pel_optimizer::CallMode::Allocate) => 1,
        Ok("2") if !timing => 2,
        _ => 0,
    };
    let passes = pel_optimizer::Passes {
        wide: wide(),
        reuse,
        fused,
        forward,
        share_values: !timing && matches!(std::env::var("PEL_OPT").as_deref(), Ok("values" | "lean" | "guided")),
    };
    let choose = |pass| {
        if !plain {
            if let Some(allocation) = pel_optimizer::allocate(input, hints, pass, passes) {
                return Some(allocation);
            }
        }
        if hints.selectors.is_empty() {
            return None;
        }
        pel_optimizer::routed(input, &hints.selectors)
    };
    let pair = choose(level)?;
    let pel_optimizer::Allocation { plain, marked, homes } = if matches!(level, Level::Integer | Level::FlowLoop | Level::FlowBulk)
        && crate::sepgen::chosen()
        && crate::reflectgen::on()
        && !pair.plain.iter().any(|op| op.starts_with("Vstore "))
        && pair.plain.len() >= crate::reflectgen::min()
        && (pair.plain.iter().any(|op| op.starts_with("Ext ")) || rotated(&pair.plain).is_some())
    {
        choose(Level::Flow)?
    } else {
        pair
    };
    let head = format!("evaluate pel_{name}_code ");
    let other = format!("evaluate pel_{name}_marked ");
    let blocks: Vec<String> = code
        .split("\n\n")
        .map(|b| {
            let t = b.trim_start();
            if t.starts_with(&head) {
                format!("define pel_{name}_code = {};", term(&plain))
            } else if t.starts_with(&other) {
                format!("define pel_{name}_marked = {};", term(&marked))
            } else {
                b.to_string()
            }
        })
        .collect();
    Some((blocks.join("\n\n"), homes))
}

pub(crate) fn preview(code: &str, name: &str) -> Option<String> {
    if std::env::var("PEL_OPT").is_ok_and(|v| v == "0")
        || std::env::var("PEL_PREVIEW").is_ok_and(|v| v == "0")
    {
        return None;
    }
    instruction_script(code, name)
}

fn instruction_script(code: &str, name: &str) -> Option<String> {
    let start = format!("evaluate pel_{name}_code ");
    let stop = format!("print pel_{name}_code;");
    let machine = format!("compute pel_{name}_machine = assemble pel_{name}_code ");
    let size = format!("evaluate pel_{name}_size ");
    let installed = format!("theorem pel_{name}_installed:");
    let blocks: Vec<_> = code.split("\n\n").collect();
    let i = blocks.iter().position(|b| b.trim_start().starts_with(&start))?;
    let j = blocks.iter().position(|b| b.trim() == stop)?;
    let middle: Vec<_> = blocks.get(i + 1..j)?.iter().map(|b| b.trim()).filter(|b| !b.is_empty()).collect();
    if middle.len() != 3 || !middle[0].starts_with(&machine) || !middle[1].starts_with(&size)
        || !middle[2].starts_with(&installed) || !middle[2].ends_with("qed")
    {
        return None;
    }
    Some(format!("{}\n\n{}", blocks[..=i].join("\n\n"), blocks[j..].join("\n\n")))
}

#[cfg(test)]
mod draft_tests {
    use super::instruction_script;

    #[test]
    fn draft_keeps_instruction_markers_and_leaves_installed_to_the_final_code() {
        let text = "define pel_f_com = Skip;\n\nevaluate pel_f_code result = func;\n\ncompute pel_f_machine = assemble pel_f_code [];\n\nevaluate pel_f_size sized = size;\n\ntheorem pel_f_installed: T\nproof simp [] qed\n\n\n\nprint pel_f_code;\n\nevaluate pel_f_marked marked = func;\n\nprint pel_f_marked;\n";
        let draft = instruction_script(text, "f").unwrap();
        assert!(draft.contains("evaluate pel_f_code result"));
        assert!(draft.ends_with("print pel_f_code;\n\nevaluate pel_f_marked marked = func;\n\nprint pel_f_marked;\n"));
        assert!(!draft.contains("installed") && !draft.contains("_machine") && !draft.contains("_size"));
        assert!(instruction_script(text, "g").is_none());
        assert!(instruction_script(&text.replace("qed", "qed\n\ndefine another = T;"), "f").is_none());
        assert!(instruction_script(&text.replace("print pel_f_code;", ""), "f").is_none());
    }
}
