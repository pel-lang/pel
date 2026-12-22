define chain (change:num -> num -> num -> bool) (h:num -> num) p start n result =
  ?trace:num -> num. trace 0 = start /\ trace n = result /\
    (!j. j < n ==> change (trace j) (h (p + j)) (trace (j + 1)));

theorem chain_path: !change h p start n result.
  folded change h p start n result ==> chain change h p start n result
proof
  apply folded_induct
  { intro; unfold [chain_def]; exists "\j. first"; conjs >> { simp | { intro; arith } } }
  { intro; unfold_at h1 [chain_def]
    unfold [chain_def]; exists "UPDATE trace (i + 1) w"; conjs
    { simp [UPDATE_def] >> { ifs >> { simp | arith } } }
    { simp [UPDATE_def] }
    intro; cases "j = i"
    { simp [UPDATE_def] >> { ifs >> { assumption | arith | simp } } }
    have before "combine_bytes (trace j) (h (p + j)) (trace (j + 1))" { apply h4; arith }
    simp [UPDATE_def] >> { ifs >> { assumption | arith | simp } } }
qed

define matches_fold change start empty invalid (h:num -> num) p n answer =
  ((n = 0 /\ answer = empty) \/
   (0 < n /\ ~(answer = invalid) /\ chain change h p start n answer) \/
   (answer = invalid /\ ?i v. i < n /\ chain change h p start i v /\
     (!w. change v (h (p + i)) w ==> F)));

theorem extract_fold: !change start empty invalid r h answer after.
  fold_law change start empty invalid r h answer after ==>
    matches_fold change start empty invalid h (r 0) (r 1) answer
proof
  intro; unfold_at h1 [fold_law_def]; unfold [matches_fold_def]
  cases h2
  { left; split >> assumption }
  { right; left; conjs >> { assumption | { apply chain_path; assumption } } }
  right; right; split { assumption }
  exists "i"; exists "v"; conjs >> { assumption | { apply chain_path; assumption } }
qed

theorem observed_law: !t keep r v m h laws.
  observed t keep r v m ==> promises keep laws r h t ==> laws r h v m
proof
  apply mach_induct; intro; unfold_at h1 [observed_def]; unfold_at h2 [promises_def, observed_def]
  have same "v = v'" { arith }
  have memory "m = m'" { simp_at h6 [h4]; assumption }
  rewrite [same, memory]; assumption
qed

theorem join_laws: !first second laws effect keep r h t.
  entails effect (promises keep first r h t) ==>
  entails effect (promises keep second r h t) ==>
  (!v m. first r h v m ==> second r h v m ==> laws r h v m) ==>
  entails effect (promises keep laws r h t)
proof
  intro; unfold_at h1 [entails_def]; unfold_at h2 [entails_def]; unfold [entails_def]; intro
  have left_law "promises keep first r h t" { apply h1; assumption }
  have right_law "promises keep second r h t" { apply h2; assumption }
  unfold_at left_law [promises_def]
  unfold [promises_def]; exists "v"; exists "m"; split { assumption }
  apply h3 >> { assumption | { apply observed_law "t" "keep" >> assumption } }
qed
