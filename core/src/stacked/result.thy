theorem words_observed: !t q v m r. observed t 16 q v m ==> (!j. 16 <= j ==> ~scratch j ==> q j = r j) ==> observed t 16 r v m
proof
  apply mach_induct; intro; unfold_at h1 [observed_def]
  have calm "!j. 16 <= j ==> ~scratch j ==> q j = r j" { assumption }
  have kept "!i. 16 <= i ==> ~scratch i ==> x0 i = q i" { assumption }
  have link "q 30 = r 30" { apply calm >> { arith | simp [scratch_def] } }
  unfold [observed_def]; conjs >> { assumption | arith | { intro; have prior "x0 i = q i" { apply kept >> assumption }; have after "q i = r i" { apply calm >> assumption }; arith } }
qed

theorem words_result: !law q r h t after.
  (!j. 16 <= j ==> ~scratch j ==> q j = r j) ==>
  (!v m. law q h v m ==> after r h v m) ==>
  promises 16 law q h t ==> promises 16 after r h t
proof
  intro; unfold_at h3 [promises_def]; unfold [promises_def]
  exists "v"; exists "m"; split
  { apply words_observed "t" "q" "v" "m" "r" >> assumption }
  { apply h2; assumption }
qed
