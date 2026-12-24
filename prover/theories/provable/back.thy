define back m b z d e y n h a u w v g t q k o = ((!f i. k = 0 ==> q < t ==> starts (text h a u) q ==> is_term (text h a u) q \/ is_type (text h a u) q ==> spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> o = tree (nodes m b z) i) /\
  (k = 0 ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 11 ==> o = tree (nodes m b z) (spec_kind_node d e y (word_at h a u w v g q 1))) /\
  (!p f i. k = SUC (p + 1) ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==> spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1 ==> o = tree (nodes m b z) i));

theorem back_zero: !m b z d e y n h a u w v g t q o. (!f i. q < t ==> starts (text h a u) q ==> spec_means_text (f + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> o = tree (nodes m b z) i) ==> (q < t ==> ~(line_kind h a u q = 11)) ==> back m b z d e y n h a u w v g t q 0 o
proof
  intro; unfold [back_def]; conjs
  { intro; have mm "spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { assumption }; note iz num_cases "f"; cases iz { have f0 "f = 0" { assumption }; simp_at mm [f0, spec_means_text_0]; absurd }
    have ms "spec_means_text (m' + 1) m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1" { have fe "f = m' + 1" { arith }; simp_at mm [fe]; assumption }
    apply h1 "m'" >> assumption }
  { intro; have nk "~(line_kind h a u q = 11)" { apply h2; assumption }; absurd }
  intro; have no "F" { arith }; absurd
qed

theorem back_at: !m b z d e y n h a u w v g t q o f i. back m b z d e y n h a u w v g t q 0 o ==> q < t ==> starts (text h a u) q ==> is_term (text h a u) q \/ is_type (text h a u) q ==> spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> o = tree (nodes m b z) i
proof intro; unfold_at h1 [back_def]; apply h1 "f" >> { assumption | arith } qed

theorem back_made: !m b z d e y n h a u w v g t q o. back m b z d e y n h a u w v g t q 0 o ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 11 ==> o = tree (nodes m b z) (spec_kind_node d e y (word_at h a u w v g q 1))
proof intro; unfold_at h1 [back_def]; apply h5 >> { assumption | arith } qed

theorem back_list: !m b z d e y n h a u w v g t q o f i p. back m b z d e y n h a u w v g t q (SUC (p + 1)) o ==> q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==> spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1 ==> o = tree (nodes m b z) i
proof intro; unfold_at h1 [back_def]; apply h7 "p" "f" >> { assumption | arith } qed

theorem refers_number: !h a u K q j r. refers K (text h a u) q j r ==> 0 < j ==> number_at (text h a u) q j (spec_ref_in h a u q j)
proof
  intro; unfold_at h1 [refers_def]; have e "v = spec_value_in h a u (spec_start_of j h a u q)" { apply number_read; conjs >> assumption }
  have ee "spec_value_in h a u (spec_start_of j h a u q) = v" { arith }; unfold [spec_ref_in_def]; rewrite [ee]; assumption
qed

theorem use_type: !m b z d e y n h a u w v g t c f q j r o i. world m b z d e y n h a u w v g t c ==> refers is_type (text h a u) q j r ==> back m b z d e y n h a u w v g t r 0 o ==> q < t ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> points (line_kind h a u q) j 2 ==> 0 < j ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q j)) 0 i = 1 ==> o = tree (nodes m b z) i
proof
  intro; have nu "number_at (text h a u) q j (spec_ref_in h a u q j)" { apply refers_number "h" "a" "u" "is_type" "q" "j" "r" >> assumption }
  have kk "kinds_known h a u t" { apply world_known "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fc "fits_class h a u is_type 2" { apply types_fit; assumption }
  have e "spec_line_in q h a u 2 (spec_ref_in h a u q j) = r" { apply refers_line "h" "a" "u" "t" "is_type" >> { assumption | arith } }
  have r "refers is_type (text h a u) q j (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ spec_line_in q h a u 2 (spec_ref_in h a u q j) < q /\ starts (text h a u) (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ is_type (text h a u) (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ spec_mode_at (spec_line_in q h a u 2 (spec_ref_in h a u q j)) = spec_mode_at q"
    { apply type_line "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  simp_at r [e]; simp_at h9 [e]
  have mo "spec_mode_at r = spec_mode_at q" { assumption }; have rq "r < q" { assumption }
  apply back_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "r" "o" "f" >> { assumption | arith | { right; assumption } | { rewrite [mo]; assumption } }
qed

theorem use_term: !m b z d e y n h a u w v g t c f q j r o i. world m b z d e y n h a u w v g t c ==> refers is_term (text h a u) q j r ==> back m b z d e y n h a u w v g t r 0 o ==> q < t ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> points (line_kind h a u q) j 1 ==> 0 < j ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g (spec_line_in q h a u 1 (spec_ref_in h a u q j)) 0 i = 1 ==> o = tree (nodes m b z) i
proof
  intro; have nu "number_at (text h a u) q j (spec_ref_in h a u q j)" { apply refers_number "h" "a" "u" "is_term" "q" "j" "r" >> assumption }
  have kk "kinds_known h a u t" { apply world_known "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  have fc "fits_class h a u is_term 1" { apply terms_fit; assumption }
  have e "spec_line_in q h a u 1 (spec_ref_in h a u q j) = r" { apply refers_line "h" "a" "u" "t" "is_term" >> { assumption | arith } }
  have r "refers is_term (text h a u) q j (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ spec_line_in q h a u 1 (spec_ref_in h a u q j) < q /\ starts (text h a u) (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ is_term (text h a u) (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ spec_mode_at (spec_line_in q h a u 1 (spec_ref_in h a u q j)) = spec_mode_at q"
    { apply term_line "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  simp_at r [e]; simp_at h9 [e]
  have mo "spec_mode_at r = spec_mode_at q" { assumption }; have rq "r < q" { assumption }
  apply back_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "r" "o" "f" >> { assumption | arith | { left; assumption } | { rewrite [mo]; assumption } }
qed
