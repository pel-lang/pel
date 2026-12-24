theorem load_moved: !n g h a b. (!j. j < n ==> g (a + j) = h (b + j)) ==> load n g a = load n h b
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have first "g (a + 0) = (h:num -> num) (b + 0)" { apply h2; arith }
    have start "g a = (h:num -> num) b" { simp_at first []; assumption }
    have rest "load n g (a + 1) = load n h (b + 1)"
    { apply h1; intro
      have one "g (a + (j + 1)) = (h:num -> num) (b + (j + 1))" { apply h2; arith }
      have left_end "(a + 1) + j = a + (j + 1)" { arith }
      have right_end "(b + 1) + j = b + (j + 1)" { arith }
      rewrite [left_end, right_end]; assumption }
    rewrite [start, rest] }
qed

theorem planted_contents: contents_derived spec_planted
proof
  unfold [contents_derived_def]; intro
  have same "!j. j < (a2 * 4) ==> a0 (a1 + j) = b0 (b1 + j)" { assumption }
  have held "(spec_planted a0 a1 a2 a3) = 1" { assumption }
  have room "((a3 + 1) * 8) <= a2"
  { by_cases "((a3 + 1) * 8) <= a2" { assumption }
    { have none "(spec_planted a0 a1 a2 a3) = 0" { apply spec_planted_next_2; assumption }; arith } }
  apply lemma_planted_cells_0 "a0" "a0" "a1" "a2" "b0" "b1" "a2" "a3"
  { assumption }
  { assumption }
  { intro_as "k"; intro; apply load_moved; intro_as "j"; intro
    have way "a0 (a1 + (k * 4 + j)) = b0 (b1 + (k * 4 + j))" { apply same; arith }
    have left_end "(b1 + k * 4) + j = b1 + (k * 4 + j)" { arith }
    have right_end "(a1 + k * 4) + j = a1 + (k * 4 + j)" { arith }
    rewrite [left_end, right_end, way] }
  { assumption }
qed

theorem planted_rules: rules_derived spec_planted
proof
  unfold [rules_derived_def]; conjs
  { unfold [rule_by_rule_def]; intro; apply lemma_planted_rule_0 "a0" >> assumption }
  { unfold [rule_by_copy_def]; intro; apply lemma_planted_copy_0 "a0" "a0" "a1" "a2" "a3" "a4" "a5" "a6" "a7" "a8" "a9" >> assumption }
  { unfold [rule_by_cells_def]; intro; apply lemma_planted_cells_0 "a0" "a0" "a1" "a2" "a3" "a4" "a5" "a6" >> assumption }
  { apply planted_contents }
qed

theorem derived_planted: !(a0:num -> num) (a1:num) (a2:num) (a3:num). (spec_derived a0 a1 a2 a3) = 1 ==> (spec_planted a0 a1 a2 a3) = 1
proof
  intro; apply spec_derived_holds "spec_planted" "a0" "a1" "a2" "a3" { apply planted_rules } { assumption }
qed
