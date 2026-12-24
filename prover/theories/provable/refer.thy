define class_of c = (if c = 1 then is_term else is_type);

theorem mode_kept: !s K v q r. stands_at s q K v r ==> ~opens s q ==> opens s 17008 ==> spec_mode_at r = spec_mode_at q
proof
  intro; unfold_at h1 [stands_at_def]; unfold [spec_mode_at_def]
  by_cases "q < 17008" { have a "r < 17008" { arith }; simp [h8, a] }
  by_cases "r < 17008"
  { have b "opens s 17008 ==> F" { by_cases "q = 17008" { simp_at h2 [h10]; intro; absurd } have n "~opens s 17008" { apply h7 >> arith }; intro; absurd }; absurd | meson }
  simp [h8, h9]
qed

theorem ref_line: !m b z d e y n h a u w v g t c q j k K. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> fits_class h a u K k ==> points (line_kind h a u q) j k ==> number_at (text h a u) q j (spec_ref_in h a u q j) ==>
  refers K (text h a u) q j (spec_line_in q h a u k (spec_ref_in h a u q j)) /\ spec_line_in q h a u k (spec_ref_in h a u q j) < q /\ starts (text h a u) (spec_line_in q h a u k (spec_ref_in h a u q j)) /\ K (text h a u) (spec_line_in q h a u k (spec_ref_in h a u q j)) /\
  spec_mode_at (spec_line_in q h a u k (spec_ref_in h a u q j)) = spec_mode_at q
proof
  intro; have kk "kinds_known h a u t" { apply world_known "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have lt "spec_ref_in h a u q j < spec_tally_in q h a u k" { apply w_refs "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have st "stands_at (text h a u) q K (spec_ref_in h a u q j) (spec_line_in q h a u k (spec_ref_in h a u q j))" { apply line_in_there "q" "h" "a" "u" "t" "K" "k" >> { assumption | arith } }
  have no "~opens (text h a u) q" { unfold_at kk [kinds_known_def]; have e "line_kind h a u q = 8 <=> opens (text h a u) q" { apply h11 >> assumption }; simp_at e [h4]; assumption }
  have mo "spec_mode_at (spec_line_in q h a u k (spec_ref_in h a u q j)) = spec_mode_at q" { apply mode_kept "(text h a u)" "K" "spec_ref_in h a u q j" "q" >> assumption }
  unfold_at st [stands_at_def]; unfold [refers_def]; conjs >> { assumption | { exists "spec_ref_in h a u q j"; conjs >> assumption } }
qed

theorem type_line: !m b z d e y n h a u w v g t c q j. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> points (line_kind h a u q) j 2 ==> number_at (text h a u) q j (spec_ref_in h a u q j) ==>
  refers is_type (text h a u) q j (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ spec_line_in q h a u 2 (spec_ref_in h a u q j) < q /\ starts (text h a u) (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ is_type (text h a u) (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\
  spec_mode_at (spec_line_in q h a u 2 (spec_ref_in h a u q j)) = spec_mode_at q
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  apply ref_line "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { apply types_fit; assumption } }
qed

theorem term_line: !m b z d e y n h a u w v g t c q j. world m b z d e y n h a u w v g t c ==> q < t ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> points (line_kind h a u q) j 1 ==> number_at (text h a u) q j (spec_ref_in h a u q j) ==>
  refers is_term (text h a u) q j (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ spec_line_in q h a u 1 (spec_ref_in h a u q j) < q /\ starts (text h a u) (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ is_term (text h a u) (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\
  spec_mode_at (spec_line_in q h a u 1 (spec_ref_in h a u q j)) = spec_mode_at q
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  apply ref_line "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | { apply terms_fit; assumption } }
qed
