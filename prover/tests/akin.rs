use pel_prover::script::Script;

const WORDS: &str = "define f (s:num) (k:num) = s + k;

define g (s:num) (k:num) = s + 2 * k;

theorem spec_g_next: !s k. g s (k + 1) = g s k + 2
proof
  intro
  unfold [g_def]
  arith
qed

theorem pick: !s k a b. 1 <= k /\\ a + 1 = f s k /\\ f s (a + 1) = b ==> f s (k + 1) = f s k + 1 /\\ b = s + a + 1
proof
  intro
  unfold [f_def]
  unfold_at h2 [f_def]
  unfold_at h3 [f_def]
  split { arith } { arith }
qed

theorem below: !s m. 1 <= m ==> f s 0 = s /\\ (!i. i < m ==> f s i + 1 <= f s m)
proof
  intro
  unfold [f_def]
  split { arith } { intro; arith }
qed";

fn script() -> Script {
    let mut s = Script::new().unwrap();
    for text in [
        include_str!("../theories/bool.thy"),
        include_str!("../theories/num.thy"),
        include_str!("../theories/tree.thy"),
        include_str!("../theories/arith.thy"),
    ] {
        s.load(text).unwrap();
    }
    s.load(WORDS).unwrap();
    s
}

fn check(s: &mut Script, name: &str, statement: &str) -> Result<(), String> {
    s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  akin\nqed")).map(|_| ()).map_err(|e| e.to_string())
}

#[test]
fn arguments_equal_by_arithmetic_are_the_same_fact() {
    let s = &mut script();
    check(s, "same1", "!(p:num -> bool) a b. p (f a (b + 1)) ==> b + 1 = a ==> p (f a a)").unwrap();
    check(s, "same2", "!(h:num -> num) a b c. h (a + b) = c ==> h (b + a) = c").unwrap();
    assert!(check(s, "other1", "!(p:num -> bool) a b. p (f a b) ==> p (f a (b + 1))").is_err());
    assert!(check(s, "other2", "!(p:(num -> num) -> bool) (u:num -> num) v. p u ==> p v").is_err());
}

#[test]
fn a_quantified_fact_is_used_at_the_terms_of_the_goal() {
    let s = &mut script();
    check(s, "inst1", "!(h:num -> num) n i. (!j. j < n ==> h (j + 1) = j) ==> i < n ==> h (i + 1) = i").unwrap();
    check(s, "inst2", "!(h:num -> num -> num) n m i. (!j. j < n ==> (!k. k < m ==> h j (k + j) = k)) ==> i < n ==> 2 < m ==> h i (i + 2) = 2").unwrap();
    assert!(check(s, "inst3", "!(h:num -> num) n i. (!j. j < n ==> h (j + 1) = j) ==> h (i + 1) = i").is_err());
}

#[test]
fn a_range_one_longer_splits_into_the_old_range_and_the_last_index() {
    let s = &mut script();
    check(
        s,
        "last1",
        "!(h:num -> num) (w:num -> num) n i. (!j. j < n ==> h j = w j) ==> h n = w n ==> i < n + 1 ==> h i = w i",
    )
    .unwrap();
    check(
        s,
        "last2",
        "!(h:num -> num) (w:num -> num) n i. 1 <= n ==> (!j. j < DIFF n 1 ==> h j = w (j + 1)) ==> h (DIFF n 1) = w n ==> i < n ==> h i = w (i + 1)",
    )
    .unwrap();
    assert!(check(s, "last3", "!(h:num -> num) (w:num -> num) n i. (!j. j < n ==> h j = w j) ==> i < n + 1 ==> h i = w i").is_err());
}

#[test]
fn a_step_of_a_recursive_definition_is_read_in_either_form() {
    let s = &mut script();
    check(s, "fold1", "!(p:num -> bool) a k n. p (g a k + 2) ==> k + 1 = n ==> p (g a n)").unwrap();
    check(s, "fold2", "!(p:num -> bool) a k n. p (g a n) ==> k + 1 = n ==> p (g a k + 2)").unwrap();
}

#[test]
fn a_named_theorem_is_applied_with_its_premises_found_among_the_facts() {
    let s = &mut script();
    let with = |s: &mut Script, name: &str, statement: &str| s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  akin [pick]\nqed")).map(|_| ()).map_err(|e| e.to_string());
    with(s, "named1", "!s k x y. 1 <= k ==> x + 1 = f s k ==> f s (x + 1) = y ==> y = s + x + 1").unwrap();
    with(s, "named2", "!s k x y. 1 <= k ==> x + 1 = f s k ==> f s (x + 1) = y ==> f s (k + 1) = f s k + 1").unwrap();
    assert!(with(s, "named3", "!s k x y. x + 1 = f s k ==> f s (x + 1) = y ==> y = s + x + 1").is_err());
    assert!(check(s, "named4", "!s k x y. 1 <= k ==> x + 1 = f s k ==> f s (x + 1) = y ==> y = s + x + 1").is_err());
}

#[test]
fn a_quantified_part_of_a_named_theorem_is_opened() {
    let s = &mut script();
    let with = |s: &mut Script, name: &str, statement: &str| s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  akin [below]\nqed")).map(|_| ()).map_err(|e| e.to_string());
    with(s, "deep1", "!s n j. 2 <= n ==> j + 1 < n ==> f s (j + 1) + 1 <= f s n").unwrap();
    with(s, "deep2", "!s n. 1 <= n ==> f s 0 = s").unwrap();
    assert!(with(s, "deep3", "!s n j. 2 <= n ==> f s (j + 1) + 1 <= f s n").is_err());
}

#[test]
fn an_equivalence_among_the_facts_turns_the_goal() {
    let s = &mut script();
    let run = |s: &mut Script, name: &str, statement: &str, proof: &str| {
        s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  {proof}\nqed")).map(|_| ()).map_err(|e| e.to_string())
    };
    run(s, "turn1", "!(a:num) (k:num). (a = 1 <=> k <= 9) ==> k = 0 ==> k <= 9 ==> a = 1", "byiff; assumption").unwrap();
    run(s, "turn2", "!(a:num) (k:num). (a = 1 <=> k <= 9) ==> 9 < k ==> k = k", "have n \"~(a = 1)\" { byiff; arith }; arith").unwrap();
    run(s, "turn3", "!(a:num) (k:num). (k <= 9 <=> a = 1) ==> k <= 9 ==> a = 1", "byiff; assumption").unwrap();
    assert!(run(s, "turn4", "!(a:num) (k:num). (a = 2 <=> k <= 9) ==> k <= 9 ==> a = 1", "byiff; assumption").unwrap_err().contains("byiff"));
    assert!(run(s, "turn5", "!(a:num) (k:num). (a = 1 <=> k <= 9) ==> 9 < k ==> a = 1", "byiff; arith").is_err());
}

#[test]
fn equations_with_less_of_a_constant_on_the_right_rewrite_the_goal() {
    let s = &mut script();
    let run = |s: &mut Script, name: &str, statement: &str, proof: &str| {
        s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  {proof}\nqed")).map(|_| ()).map_err(|e| e.to_string())
    };
    run(s, "less1", "!(a:num) b c. f (f a b) c = f a c ==> f a c = 7 ==> f (f a b) c = 7", "shrink \"f\"; assumption").unwrap();
    run(s, "less2", "!(a:num) b c. f (f (f a b) c) a = f (f a b) c ==> f (f a b) c = b ==> b = 3 ==> f (f (f a b) c) a = b", "shrink \"f\"; arith").unwrap();
    assert!(run(s, "less3", "!(a:num) b c. f a c = f (f a b) c ==> f a c = 7", "shrink \"f\"; assumption").unwrap_err().contains("shrink"));
    assert!(run(s, "less4", "!(a:num) b c. f (f a b) c = f a c ==> f b c = 7", "shrink \"f\"; assumption").unwrap_err().contains("shrink"));
}

#[test]
fn equivalences_with_a_known_side_give_the_other_side() {
    let s = &mut script();
    let run = |s: &mut Script, name: &str, statement: &str, proof: &str| {
        s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  {proof}\nqed")).map(|_| ()).map_err(|e| e.to_string())
    };
    run(s, "known1", "!(a:num) (b:num) (k:num). (a = 1 <=> k <= 9) ==> k <= 4 ==> b = 1 ==> a = b", "settle; arith").unwrap();
    run(s, "known2", "!(a:num) (k:num). (a = 1 <=> k <= 9) ==> 9 < k ==> a <= 1 ==> a = 0", "settle; arith").unwrap();
    run(s, "known3", "!(a:num) (c:num) (k:num). (k <= 9 <=> c = 5) ==> c = 5 ==> k <= 20", "settle; arith").unwrap();
    assert!(run(s, "known4", "!(a:num) (k:num). (a = 1 <=> k <= 9) ==> a <= 1 ==> a = 0", "settle; arith").unwrap_err().contains("settle"));
    assert!(run(s, "known5", "!(a:num) (k:num). (a = 1 <=> k <= 9) ==> 9 < k ==> a = 1", "settle; arith").is_err());
}

#[test]
fn a_variable_with_a_small_bound_is_tried_at_each_value() {
    let s = &mut script();
    let run = |s: &mut Script, name: &str, statement: &str, proof: &str| {
        s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  {proof}\nqed")).map(|_| ()).map_err(|e| e.to_string())
    };
    let table = "(if j = 0 then 7 else if j = 1 then 9 else if j = 2 then 4 else 0)";
    let steps = "(if j < 2 then if j < 1 then 7 else 9 else 4)";
    run(s, "each1", &format!("!(j:num). j < 3 ==> {table} = {steps}"), "values").unwrap();
    run(s, "each2", &format!("!(j:num) (n:num). j < n ==> n <= 3 ==> {table} = {steps}"), "values").unwrap();
    run(s, "each3", "!(j:num) (a:num). j < 2 ==> a = 5 ==> (if j = 0 then a else 5) = 5", "values; assumption").unwrap();
    assert!(run(s, "each4", &format!("!(j:num). j < 4 ==> {table} = {steps}"), "values; arith").is_err());
    assert!(run(s, "each5", &format!("!(j:num) (n:num). j < n ==> {table} = {steps}"), "values").unwrap_err().contains("values"));
}

#[test]
fn a_fact_with_the_left_side_of_the_goal_leaves_its_right_side() {
    let s = &mut script();
    let run = |s: &mut Script, name: &str, statement: &str, proof: &str| {
        s.load(&format!("theorem {name}: {statement}\nproof\n  intro\n  {proof}\nqed")).map(|_| ()).map_err(|e| e.to_string())
    };
    run(s, "via1", "!(a:num) (b:num) (n:num). (!j. j < n ==> f a j = g b j) ==> 3 < n ==> f a 2 = g b 2", "via").unwrap();
    run(s, "via2", "!(a:num) (b:num) (n:num). (!j. j < n ==> f a j = b + j) ==> 3 < n ==> f a 2 = 2 + b", "via; arith").unwrap();
    run(s, "via3", "!(a:num) (b:num) (k:num). (b = 1 <=> k <= 9) ==> (!j. b = 1 ==> f a j = j) ==> k <= 4 ==> f a 5 = 5", "via").unwrap();
    assert!(run(s, "via4", "!(a:num) (b:num) (n:num). (!j. j < n ==> f a j = g b j) ==> n = 2 ==> f a 2 = g b 2", "via").unwrap_err().contains("via"));
    assert!(run(s, "via5", "!(a:num) (b:num). f b 1 = 7 ==> f a 1 = 7", "via").unwrap_err().contains("via"));
}

#[test]
fn only_takes_its_names_in_brackets() {
    let s = &mut script();
    let mut tried = |name: &str, step: &str| {
        let text = format!("theorem {name}: !a b. a < b ==> b < 9 ==> a < 8\nproof\n  intro\n  {step}; arith\nqed");
        s.load(&text).map(|_| ()).map_err(|e| e.to_string())
    };
    tried("listed", "only [h1, h2]").unwrap();
    assert!(tried("fewer", "only [h1]").is_err());
    assert!(tried("none", "only").is_err());
    assert!(tried("plain", "only h1 h2").unwrap_err().contains("in brackets"));
}

#[test]
fn an_equation_and_its_mirror_image_do_not_stop_simp() {
    let s = &mut script();
    let mut tried = |name: &str, statement: &str| {
        let text = format!("theorem {name}: {statement}\nproof\n  intro\n  simp\nqed");
        s.load(&text).map(|_| ()).map_err(|e| e.to_string())
    };
    tried("mirrored", "!(h:num -> num) a b. h a = h b ==> h b = h a ==> f (h a) 0 = f (h b) 0").unwrap();
    assert!(tried("other", "!(h:num -> num) a b. h a = h b ==> h b = h a ==> f (h a) 0 = f (h b) 1").is_err());
    let named = "theorem named: !w t. w = t + 1 ==> t + 1 = w ==> (if t + 1 = w then 1 else 2) = 1\nproof\n  intro\n  simp [h2]\nqed";
    s.load(named).unwrap();
}
