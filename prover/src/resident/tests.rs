use super::*;
use crate::script::Script;
use std::path::Path;

fn run(shelf: &mut Shelf, dir: &Path, text: &str, enabled: bool) -> Res<Vec<u8>> {
    in_context(shelf, dir, text, enabled, None)
}

fn in_context(
    shelf: &mut Shelf,
    dir: &Path,
    text: &str,
    enabled: bool,
    library: Option<&str>,
) -> Res<Vec<u8>> {
    std::thread::scope(|scope| {
        scope
            .spawn(move || {
                request::open();
                let mut output = Err("no result".to_string());
                let prove = || {
                    trace::record(&dir.join("part"), Default::default())?;
                    let mut script = Script::new()?;
                    if let Some(data) = library {
                        crate::library::load(&mut script, data)?;
                        imports(&[(&String::from("base"), data.to_string())], &script.ctx);
                    }
                    script.load(text)?;
                    let result = script.ctx.thms.get("witness").ok_or("no witness")?;
                    let path = dir.join("proof");
                    trace::export(&path, &[("witness".into(), result.clone(), true)])?;
                    std::fs::read(&path).map_err(|e| e.to_string())
                };
                shelf.scoped(enabled, || {
                    output = prove();
                    output.is_ok()
                });
                output
            })
            .join()
            .unwrap()
    })
}

#[test]
fn a_changed_context_or_tactic_cannot_complete_an_earlier_proof() {
    let dir = std::env::temp_dir().join(format!("pel-edit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut shelf = Shelf::default();
    let good = "define figure = T;
theorem parallel: figure proof unfold [figure_def]; taut qed
theorem previous: figure proof unfold [figure_def]; taut qed
theorem witness: figure proof apply previous qed";
    let proof = run(&mut shelf, &dir, good, true).unwrap();
    let first = Arc::clone(&shelf.prior.items["witness"]);
    assert_eq!(
        run(&mut shelf, &dir, &format!("\n{good}"), true),
        Ok(proof.clone())
    );
    assert!(Arc::ptr_eq(&first, &shelf.prior.items["witness"]));
    let inserted = format!("theorem extra: !q. q ==> q proof intro; assumption qed\n{good}");
    assert_eq!(
        run(&mut shelf, &dir, &inserted, true),
        run(&mut shelf, &dir, &inserted, false)
    );
    assert!(Arc::ptr_eq(&first, &shelf.prior.items["witness"]));
    for text in [
        good.replace("figure = T", "figure = F"),
        good.replace("theorem previous:", "theorem alias:"),
        good.replace("apply previous", "apply\nprevious"),
        good.replace("apply previous", "apply missing"),
        good.replace("witness: figure", "witness: F"),
        format!("{good}\ntheorem unused: T proof unknown qed"),
        format!("{good}\ntheorem witness: T proof taut qed"),
    ] {
        let expected = run(&mut shelf, &dir, &text, false).unwrap_err();
        assert_eq!(run(&mut shelf, &dir, &text, true), Err(expected));
        assert!(Arc::ptr_eq(&first, &shelf.prior.items["witness"]));
    }
    assert_eq!(run(&mut shelf, &dir, good, true), Ok(proof));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn edited_users_of_an_open_fact_with_unused_premises_keep_complete_proofs() {
    let dir = std::env::temp_dir().join(format!("pel-open-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut shelf = Shelf::default();
    let text = "theorem support: !p q. p ==> q ==> q proof intro; assumption qed
theorem witness: !p q. p ==> q ==> q proof intro; apply support \"p\" \"q\" { assumption } { assumption } qed";
    let first = run(&mut shelf, &dir, text, true).unwrap();
    let edit = text
        .replace("intro; apply", "intro; { apply")
        .replace("} qed", "} } qed");
    let changed = run(&mut shelf, &dir, &edit, true).unwrap();
    assert!(changed.starts_with(b"pel-hol-4\n") && changed.ends_with(b"end\n"));
    assert_eq!(run(&mut shelf, &dir, text, false), Ok(first));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unchanged_claims_with_a_different_simplifier_run_again() {
    let dir = std::env::temp_dir().join(format!("pel-simp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut shelf = Shelf::default();
    let good = "define flag = T;
theorem prior [simp]: flag proof unfold [flag_def]; taut qed
theorem witness: flag proof simp qed";
    let bad = good.replace(" [simp]", "");
    let first = run(&mut shelf, &dir, good, true).unwrap();
    let error = run(&mut shelf, &dir, &bad, false).unwrap_err();
    assert_eq!(run(&mut shelf, &dir, &bad, true), Err(error));
    assert_eq!(run(&mut shelf, &dir, good, true), Ok(first));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_replaced_import_changes_the_simplifier_even_when_its_claims_stay_the_same() {
    let dir = std::env::temp_dir().join(format!("pel-import-rules-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut shelf = Shelf::new(1);
    let first = std::thread::spawn(|| {
        let mut script = Script::new().unwrap();
        script
            .load("define flag = T; theorem prior [simp]: flag proof unfold [flag_def]; taut qed")
            .unwrap();
        crate::library::save(&script, &Default::default(), &[], &[], &Default::default())
    })
    .join()
    .unwrap();
    let changed = first.replace("fact prior true", "fact prior false");
    assert_ne!(first, changed);
    let text = "theorem witness: flag proof simp qed";
    let proof = in_context(&mut shelf, &dir, text, true, Some(&first)).unwrap();
    let saved = shelf.prior.items["witness"].clone();
    assert_eq!(
        in_context(&mut shelf, &dir, text, true, Some(&first)),
        Ok(proof.clone())
    );
    assert!(Arc::ptr_eq(&saved, &shelf.prior.items["witness"]));
    let fresh = in_context(&mut shelf, &dir, text, false, Some(&changed)).unwrap_err();
    assert_eq!(
        in_context(&mut shelf, &dir, text, true, Some(&changed)),
        Err(fresh)
    );
    assert_eq!(
        in_context(&mut shelf, &dir, text, true, Some(&first)),
        Ok(proof)
    );
    std::fs::remove_dir_all(dir).unwrap();
}
