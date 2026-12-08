use crate::syntax::Item;
use crate::Res;
use std::path::Path;

pub fn leaf(face: &[Item], items: &[Item], known: &[Item], printed_at: &str, printed: &str, out: &str) -> Res<Option<String>> {
    let o = Path::new(out);
    let stem = o.file_stem().and_then(|s| s.to_str()).ok_or("sep: output name")?.to_string();
    let side = o.with_file_name(format!("{stem}_shape.thy"));
    if !crate::sepgen::old_off() {
        let _ = std::fs::remove_file(&side);
        return Ok(None);
    }
    crate::value::keep(face, &[]);
    let f = crate::modular::declared(face)?;
    let name = f.name.clone();
    let dir = o.with_file_name(format!("{stem}.sep"));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let iface = crate::modular::interface(face, known)?;
    let shape = crate::modular::shape(face, &iface)? + &crate::value::face(&name, f)?.unwrap_or_default();
    let w = |n: String, t: &str| std::fs::write(dir.join(n), t).map_err(|e| e.to_string());
    w(format!("{name}_face.thy"), &iface)?;
    w(format!("{name}_shape.thy"), &shape)?;
    w(format!("{name}_code.out"), printed)?;
    let code = std::fs::read_to_string(Path::new(printed_at).with_extension("thy")).map_err(|e| format!("{printed_at}: {e}"))?;
    w(format!("{name}_code.thy"), &code)?;
    crate::sepgen::set_specs(crate::modular::unfolds(&[known, face, items]));
    let text = crate::sepgen::proof(&dir, &name, printed).map_err(|e| format!("PEL_OLD=0: {name}: no proof on the new path ({})", e.lines().find(|l| !l.trim().is_empty()).unwrap_or_default().trim()))?;
    std::fs::write(&side, crate::value::theory()? + &shape).map_err(|e| e.to_string())?;
    Ok(Some(text))
}

pub fn caller(face: &[Item], theirs: &[Vec<Item>], items: &[Item], known: &[Item], printed_at: &str, printed: &str, out: &str) -> Res<Option<String>> {
    let o = Path::new(out);
    let stem = o.file_stem().and_then(|s| s.to_str()).ok_or("sep: output name")?.to_string();
    let side = o.with_file_name(format!("{stem}_shape.thy"));
    if !crate::sepgen::old_off() {
        let _ = std::fs::remove_file(&side);
        return Ok(None);
    }
    crate::value::keep(face, &[]);
    let old = crate::steer::scripts(&crate::caller::proof(face, theirs, items, known, printed)?);
    let f = crate::modular::declared(face)?;
    let dir = o.with_file_name(format!("{stem}.sep"));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let w = |n: String, t: &str| std::fs::write(dir.join(n), t).map_err(|e| e.to_string());
    let vocab: Vec<Item> = theirs.iter().filter(|t| crate::modular::declared(t).is_err()).flatten().cloned().collect();
    let mut all = String::new();
    let name = crate::modular::declared(face)?.name.clone();
    for set in theirs {
        let Ok(g) = crate::modular::declared(set) else { continue };
        let i = crate::modular::interface(set, &vocab)?;
        let sh = crate::modular::shape(set, &i)? + &crate::value::face(&g.name, g)?.unwrap_or_default();
        w(format!("{}_face.thy", g.name), &i)?;
        w(format!("{}_shape.thy", g.name), &sh)?;
        if g.name == name {
            continue;
        }
        all.push_str(&sh);
        all.push_str("\n");
    }
    let mut iface = crate::modular::interface(face, known)?;
    let rec = theirs.iter().any(|t| crate::modular::declared(t).is_ok_and(|g| g.name == name));
    let deep = match rec {
        true => crate::caller::deep_defs(face, items, known)?,
        false => String::new(),
    };
    iface += &deep;
    let shape = crate::modular::shape(face, &iface)? + &crate::value::face(&name, f)?.unwrap_or_default();
    w(format!("{name}_face.thy"), &iface)?;
    w(format!("{name}_shape.thy"), &shape)?;
    w(format!("{name}_code.out"), printed)?;
    let code = std::fs::read_to_string(Path::new(printed_at).with_extension("thy")).map_err(|e| format!("{printed_at}: {e}"))?;
    w(format!("{name}_code.thy"), &code)?;
    crate::sepgen::set_specs(crate::modular::unfolds(&[known, face, items]));
    let made = match rec {
        true => crate::seprec::caller(&dir, &name, printed, &old),
        false => crate::sepgen::caller(&dir, &name, printed, &old),
    };
    let text = made.map_err(|e| format!("PEL_OLD=0: {name}: no proof on the new path ({})", e.lines().find(|l| !l.trim().is_empty()).unwrap_or_default().trim()))?;
    std::fs::write(&side, crate::value::theory()? + &all + &deep + &shape).map_err(|e| e.to_string())?;
    Ok(Some(text))
}

