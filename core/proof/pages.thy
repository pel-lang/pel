theorem allow_tables: !k accepted effect laws image.
  certified k accepted effect laws image ==> certified_data k accepted effect laws image
proof
  intro; unfold_at h1 [certified_def]; unfold [certified_data_def]; split
  { unfold_at h1 [conforms_def]; unfold [conforms_data_def]; intro; apply h1 >> assumption }
  intro; apply h2 >> assumption
qed

theorem to_page: !k n accepted effect laws requested shown claim image.
  certified_data k accepted effect laws image ==>
  viable requested ==>
  (!R W r h. requested R W r h ==> accepted R W r h) ==>
  (!R W r h t. requested R W r h ==> effect r h t ==> promises k laws r h t ==> shown r h t /\ promises n claim r h t) ==>
  complete_data n requested shown claim image
proof
  intro; unfold_at h1 [certified_data_def]
  unfold [complete_data_def]; split { assumption }
  unfold [certified_data_def]; split
  { unfold_at h1 [conforms_data_def]
    unfold [conforms_data_def]; intro
    obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ effect r h u /\ promises k laws r h u"
    { apply h1 >> { assumption | { apply h3; assumption } } }
    exists "u"; split { assumption }; split { assumption }; apply h4 "R" "W" >> assumption }
  intro
  have valid "runs R W (Mach r z c p h nf vf) t /\ effect r h t /\ promises k laws r h t"
  { apply h5 >> { assumption | { apply h3; assumption } } }
  cases valid; split { assumption }; apply h4 "R" "W" >> assumption
qed

theorem shallow: !s n m i. m <= n ==> n <= s ==> DIFF s m + i = DIFF s n + (DIFF n m + i)
proof intro; diffs; arith qed

theorem shallow_permits: !n R s m. permits R (DIFF s n) n ==> m <= n ==> n <= s ==> permits R (DIFF s m) m
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def]; intro
  have same "DIFF s m + i = DIFF s n + (DIFF n m + i)" { apply shallow >> assumption }
  rewrite [same]; apply h1; diffs; arith
qed

theorem shallow_ordinary: !n s m h. ordinary (DIFF s n) n h ==> m <= n ==> n <= s ==> ordinary (DIFF s m) m h
proof
  intro; unfold_at h1 [ordinary_def]; unfold [ordinary_def]; split { diffs; arith }
  intro; have same "DIFF s m + i = DIFF s n + (DIFF n m + i)" { apply shallow >> assumption }
  rewrite [same]; apply h4; diffs; arith
qed

theorem shallow_separate: !n s m a k. separate a k (DIFF s n) n ==> 0 < m ==> m <= n ==> n <= s ==> separate a k (DIFF s m) m
proof
  intro; unfold_at h1 [separate_def]; unfold [separate_def]
  cases "k = 0" { left; assumption }
  cases "a + k <= DIFF s n"
  { right; right; left; diffs; arith }
  { right; right; right; cases h1 >> { diffs; arith } }
qed

theorem shallow_frame: !m s n (a:num -> num) (b:num -> num). (!x. ~byte_in (DIFF s m) m x ==> a x = b x) ==> m <= n ==> n <= s ==>
  (!x. ~byte_in (DIFF s n) n x ==> a x = b x)
proof
  intro; apply h1; intro; apply h4; unfold_at h5 [byte_in_def]; unfold [byte_in_def]; diffs; split >> arith
qed

theorem same_keeping: !t k n (a:num -> num) (b:num -> num) v m. observed t k a v m ==> k <= n ==> 8 <= n ==> (!i. 8 <= i ==> a i = b i) ==> observed t n b v m
proof
  apply mach_induct; intro; unfold_at h1 [observed_def]; unfold [observed_def]
  have back "b 30 = a 30" { have turn "a 30 = b 30" { apply h4; arith }; simp [turn] }
  split { rewrite [back]; assumption }; split { assumption }; split { assumption }
  intro; have one "b i = a i" { have turn "a i = b i" { apply h4; arith }; simp [turn] }
  rewrite [one]; apply h7 >> { assumption | arith }
qed
