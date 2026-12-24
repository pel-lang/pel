theorem kinds_of: !m b z d e y n h a u w v g t c q. world m b z d e y n h a u w v g t c ==> q < t ==> (is_term (text h a u) q <=> line_kind h a u q <= 5) /\ (is_type (text h a u) q <=> line_kind h a u q = 6 \/ line_kind h a u q = 7) /\ ~(line_kind h a u q = 0)
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have f1 "fits_class h a u is_term 1" { apply terms_fit; assumption }; have f2 "fits_class h a u is_type 2" { apply types_fit; assumption }
  unfold_at f1 [fits_class_def]; unfold_at f2 [fits_class_def]
  conjs >> { { apply kind_never_zero } | { have e "is_term (text h a u) q <=> spec_class (line_kind h a u q) = 1" { apply h7; arith }; rewrite [e, class_one] } | { have e "is_type (text h a u) q <=> spec_class (line_kind h a u q) = 2" { apply h8; arith }; rewrite [e, class_two] } | { probe; fail } }
qed

theorem told_step: !m b z d e y n h a u w v g t c i. world m b z d e y n h a u w v g t c ==> (!j. j < i ==> told m b z d e y n h a u w v g t j) ==> (!j. j < i ==> listed m b z d e y n h a u w v g t j) ==> told m b z d e y n h a u w v g t i /\ listed m b z d e y n h a u w v g t i
proof
  intro; conjs
  { unfold [told_def]; intro; note iz num_cases "f"; cases iz { simp_at h7 [h8, spec_means_text_0]; absurd }
    have ms "spec_means_text (m' + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { have fe "f = m' + 1" { arith }; simp_at h7 [fe]; assumption }
    have ke "(is_term (text h a u) q <=> line_kind h a u q <= 5) /\ (is_type (text h a u) q <=> line_kind h a u q = 6 \/ line_kind h a u q = 7) /\ ~(line_kind h a u q = 0)" { apply kinds_of "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }; cases ke
    have ek "line_kind h a u q = 1 \/ line_kind h a u q = 2 \/ line_kind h a u q = 3 \/ line_kind h a u q = 4 \/ line_kind h a u q = 5 \/ line_kind h a u q = 6 \/ line_kind h a u q = 7" { cases h6 { have le "line_kind h a u q <= 5" { apply iff_to "is_term (text h a u) q" >> assumption }; arith } { have le "line_kind h a u q = 6 \/ line_kind h a u q = 7" { apply iff_to "is_type (text h a u) q" >> assumption }; arith | { cases le { right; right; right; right; right; left; assumption } { right; right; right; right; right; right; assumption } } } }
    cases ek { apply told_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption } { apply told_l "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption } { apply told_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption } { apply told_c "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption } { apply told_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption } { apply told_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption } { apply told_ta "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption } }
  unfold [listed_def]; intro; note iz num_cases "f"; cases iz { simp_at h8 [h9, spec_means_text_0]; absurd }
  have ms "spec_means_text (m' + 1) m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1" { have fe "f = m' + 1" { arith }; simp_at h8 [fe]; assumption }
  apply told_list "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "m'" >> assumption
qed

theorem told_below: !k m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> !i. i < k ==> told m b z d e y n h a u w v g t i /\ listed m b z d e y n h a u w v g t i
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have ih "!i. i < n ==> told m b z d e y n' h a u w v g t i /\ listed m b z d e y n' h a u w v g t i" { apply h1 "m" "b" "z" "d" "e" "y" "n'" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  by_cases "i < n" { apply ih; assumption }
  have e "i = n" { arith }; rewrite [e]
  apply told_step "m" "b" "z" "d" "e" "y" "n'" "h" "a" "u" "w" "v" "g" "t" "c" { assumption } { intro; have x1 "told m b z d e y n' h a u w v g t j /\ listed m b z d e y n' h a u w v g t j" { apply ih; assumption }; cases x1; assumption } { intro; have x1 "told m b z d e y n' h a u w v g t j /\ listed m b z d e y n' h a u w v g t j" { apply ih; assumption }; cases x1; assumption }
qed

theorem all_told: !m b z d e y n h a u w v g t c i. world m b z d e y n h a u w v g t c ==> told m b z d e y n h a u w v g t i
proof
  intro; have tb "!j. j < i + 1 ==> told m b z d e y n h a u w v g t j /\ listed m b z d e y n h a u w v g t j" { note tt told_below "i + 1" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; apply tt }
  have tj "told m b z d e y n h a u w v g t i /\ listed m b z d e y n h a u w v g t i" { apply tb; arith }; cases tj; assumption
qed
