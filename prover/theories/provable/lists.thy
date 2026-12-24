
theorem holds_open: !m b n x k l. spec_holds (SUC k) m b n x l = 1 ==> (nodes m b n l 0) = 9 /\ ((nodes m b n l 1) = x \/ spec_holds k m b n x (nodes m b n l 2) = 1)
proof
  intro; have next "SUC k = k + 1" { arith }
  note both spec_holds_unfold; cases both
  have open "spec_holds (k + 1) m b n x l = (if ((spec_field m b n l 0) = 9) then (if ((spec_field m b n l 1) = x) then 1 else (if ((spec_holds k m b n x (spec_field m b n l 2)) = 1) then 1 else 0)) else 0)" { apply h3 }
  unfold_at h1 [next, open]; simp_at h1 [yes]; unfold [nodes_def]
  conjs { assumption }
  { by_cases "spec_field m b n l 1 = x" { left; assumption }
    { right; have no "~(spec_field m b n l 1 = x)" { assumption }; meson } }
qed

theorem holds_member: !k m b n x l. spec_holds k m b n x l = 1 ==> member k (nodes m b n) l (tree (nodes m b n) x)
proof
  apply num_induct
  { intro; note both spec_holds_unfold; cases both; have none "spec_holds 0 m b n x l = 0" { apply h2 }; unfold_at h1 [none]; arith }
  { intro; have o "nodes m b n' l 0 = 9 /\ (nodes m b n' l 1 = x \/ spec_holds n m b n' x (nodes m b n' l 2) = 1)" { apply holds_open; assumption }
    cases o; rewrite [member_def]; split { assumption }
    cases h4 { left; have e "nodes m b n' l 1 = x" { assumption }; rewrite [e] } { right; apply h1; assumption } }
qed

theorem has_hyps: !m b n x h. spec_has m b n x h = 1 ==> hyps (nodes m b n) h (tree (nodes m b n) x)
proof
  intro; unfold_at h1 [spec_has_def]; simp_at h1 [yes]; unfold [hyps_def]
  have next "SUC h = h + 1" { arith }
  rewrite [next]; apply holds_member; assumption
qed

theorem span_open: !m b n l e d h k. spec_span (SUC k) m b n l e d h = 1 ==> ~(l = e) ==> (nodes m b n l 0) = 8 \/ ((nodes m b n l 1) = d \/ spec_has m b n (nodes m b n l 1) h = 1) /\ spec_span k m b n (nodes m b n l 2) e d h = 1
proof
  intro; have next "SUC k = k + 1" { arith }
  note both spec_span_unfold; cases both
  have open "spec_span (k + 1) m b n l e d h = (if (l = e) then 1 else (if ((spec_field m b n l 0) = 8) then 1 else (if ((spec_field m b n l 1) = d) then (if ((spec_span k m b n (spec_field m b n l 2) e d h) = 1) then 1 else 0) else (if ((spec_has m b n (spec_field m b n l 1) h) = 1) then (if ((spec_span k m b n (spec_field m b n l 2) e d h) = 1) then 1 else 0) else 0))))" { apply h4 }
  unfold_at h1 [next, open]; simp_at h1 [yes, h2]; unfold [nodes_def]
  by_cases "spec_field m b n l 0 = 8" { left; assumption }
  { right; have no "~(spec_field m b n l 0 = 8)" { assumption }; simp_at h1 [no]
    by_cases "spec_field m b n l 1 = d" { have one "spec_field m b n l 1 = d" { assumption }; simp_at h1 [one]; split { left; assumption } { assumption } }
    { have two "~(spec_field m b n l 1 = d)" { assumption }; simp_at h1 [two]; cases h1; split { right; assumption } { assumption } } }
qed

theorem has_below: !k m b n c x l. sane m b n c /\ l < c /\ spec_holds k m b n x l = 1 ==> x < c
proof
  apply num_induct
  { intro; note both spec_holds_unfold; cases both; have none "spec_holds 0 m b n x l = 0" { apply h4 }; unfold_at h3 [none]; arith }
  { intro; have o "nodes m b n' l 0 = 9 /\ (nodes m b n' l 1 = x \/ spec_holds n m b n' x (nodes m b n' l 2) = 1)" { apply holds_open; assumption }
    cases o
    have f "spec_fine m b n' l = 1" { apply sane_at "m" "b" "n'" "c" >> assumption }
    have k "nodes m b n' l 1 < l /\ nodes m b n' l 2 < l" { apply kids_list >> assumption }
    cases k
    cases h6 { arith } { apply h1 "m" "b" "n'" "c" "x" "nodes m b n' l 2" >> { assumption | arith } } }
qed

theorem member_open: !j s l p. member j s l p ==> ?i. j = SUC i /\ s l 0 = 9 /\ (tree s (s l 1) = p \/ member i s (s l 2) p)
proof
  intro; use num_cases "j"; cases h2
  { have z "j = 0" { assumption }; unfold_at h1 [z, member_def]; absurd }
  { cases h2; have n "j = SUC m" { assumption }; unfold_at h1 [n, member_def]; exists "m"; conjs >> { assumption | meson } }
qed

theorem span_member: !k j m b n c l d h p. sane m b n c /\ c <= 4294967295 /\ l < c /\ spec_span k m b n l 4294967295 d h = 1 /\ member j (nodes m b n) l p ==>
  hyps (nodes m b n) h p \/ d < c /\ p = tree (nodes m b n) d
proof
  apply num_induct
  { intro; note both spec_span_unfold; cases both; have none "spec_span 0 m b n l 4294967295 d h = 0" { apply h6 }; unfold_at h4 [none]; arith }
  { intro
    have far "~(l = 4294967295)" { arith }
    have o "nodes m b n' l 0 = 8 \/ (nodes m b n' l 1 = d \/ spec_has m b n' (nodes m b n' l 1) h = 1) /\ spec_span n m b n' (nodes m b n' l 2) 4294967295 d h = 1" { apply span_open >> assumption }
    have w "?i. j = SUC i /\ nodes m b n' l 0 = 9 /\ (tree (nodes m b n') (nodes m b n' l 1) = p \/ member i (nodes m b n') (nodes m b n' l 2) p)" { apply member_open; assumption }
    cases w
    have f "spec_fine m b n' l = 1" { apply sane_at "m" "b" "n'" "c" >> assumption }
    have k "nodes m b n' l 1 < l /\ nodes m b n' l 2 < l" { apply kids_list >> assumption }
    cases k
    cases o { arith }
    { have r "(nodes m b n' l 1 = d \/ spec_has m b n' (nodes m b n' l 1) h = 1)" { assumption }
      have t "spec_span n m b n' (nodes m b n' l 2) 4294967295 d h = 1" { assumption }
      have q "(tree (nodes m b n') (nodes m b n' l 1) = p \/ member i (nodes m b n') (nodes m b n' l 2) p)" { assumption }
      cases q
      { have e "tree (nodes m b n') (nodes m b n' l 1) = p" { assumption }
        cases r
        { right; have g "nodes m b n' l 1 = d" { assumption }; split { arith } { unfold_at e [g]; have y "tree (nodes m b n') d = p" { assumption }; rewrite [y] } }
        { left; have g "spec_has m b n' (nodes m b n' l 1) h = 1" { assumption }
          have v "hyps (nodes m b n') h (tree (nodes m b n') (nodes m b n' l 1))" { apply has_hyps; assumption }
          unfold_at v [e]; assumption } }
      { apply h1 "i" "m" "b" "n'" "c" "nodes m b n' l 2" "d" "h" "p"; conjs >> { assumption | arith } } } }
qed

theorem within_hyps: !m b n c l d h p. sane m b n c /\ c <= 4294967295 /\ l < c /\ spec_within m b n l d h = 1 /\ hyps (nodes m b n) l p ==>
  hyps (nodes m b n) h p \/ d < c /\ p = tree (nodes m b n) d
proof
  intro; unfold_at h4 [spec_within_def]; simp_at h4 [yes]; unfold_at h5 [hyps_def]
  apply span_member "l + 1" "SUC l" "m" "b" "n" "c" "l" "d" "h" "p"; conjs >> assumption
qed

theorem within_all: !m b n c l h p. sane m b n c /\ c <= 4294967295 /\ l < c /\ spec_within m b n l 4294967295 h = 1 ==> hyps (nodes m b n) l p ==> hyps (nodes m b n) h p
proof
  intro; have a "hyps (nodes m b n) h p \/ 4294967295 < c /\ p = tree (nodes m b n) 4294967295" { apply within_hyps "m" "b" "n" "c" "l" "4294967295" "h" "p"; conjs >> assumption }
  cases a { assumption } { arith }
qed
