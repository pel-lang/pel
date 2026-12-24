theorem world_node: !m b z d e y n h a u w v g t c i. world m b z d e y n h a u w v g t c ==> i < n ==> spec_fine m b z i = 1 /\ sane m b z n /\ c = n
proof
  intro; unfold_at h1 [world_def]; have e "c = n" { arith }
  conjs { apply sane_at "m" "b" "z" "c" >> { assumption | arith } } { simp_at h5 [e]; assumption } { assumption }
qed

theorem cell_at: !m b z d e y n h a u w v g t c i. world m b z d e y n h a u w v g t c ==> i < n ==> spec_at_cell m b z (i * 8 + 1) = nodes m b z i 1 /\ spec_at_cell m b z (i * 8 + 2) = nodes m b z i 2 /\ spec_at_cell m b z (i * 8 + 3) = nodes m b z i 3
proof intro; conjs >> { apply cell_node "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> { assumption | arith } } qed

define told m b z d e y n h a u w v g t i = (!f q. q < t ==> starts (text h a u) q ==> is_term (text h a u) q \/ is_type (text h a u) q ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q 0 i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q 0 (tree (nodes m b z) i));

define listed m b z d e y n h a u w v g t i = (!f q p. q < t ==> starts (text h a u) q ==> line_kind h a u q = 7 ==> (!m'. closes_at (text h a u) q m' ==> p + 1 <= m') ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g q (p + 1) i = 1 ==> writes (text h a u) (number_of h a u w v g) 17008 q (p + 1 + 1) (tree (nodes m b z) i));

theorem type_part: !m b z d e y n h a u w v g t c f q j i. world m b z d e y n h a u w v g t c ==> told m b z d e y n h a u w v g t i ==> q < t ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> points (line_kind h a u q) j 2 ==> number_at (text h a u) q j (spec_ref_in h a u q j) ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g (spec_line_in q h a u 2 (spec_ref_in h a u q j)) 0 i = 1 ==>
  ?r. refers is_type (text h a u) q j r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) i)
proof
  intro; have r "refers is_type (text h a u) q j (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ spec_line_in q h a u 2 (spec_ref_in h a u q j) < q /\ starts (text h a u) (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ is_type (text h a u) (spec_line_in q h a u 2 (spec_ref_in h a u q j)) /\ spec_mode_at (spec_line_in q h a u 2 (spec_ref_in h a u q j)) = spec_mode_at q"
    { apply type_line "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  cases r; exists "spec_line_in q h a u 2 (spec_ref_in h a u q j)"; conjs { assumption }
  unfold_at h2 [told_def]; apply h2 "f" { arith } { assumption } { right; assumption } { rewrite [h13]; assumption }
qed

theorem term_part: !m b z d e y n h a u w v g t c f q j i. world m b z d e y n h a u w v g t c ==> told m b z d e y n h a u w v g t i ==> q < t ==> starts (text h a u) q ==> ~(line_kind h a u q = 8) ==> points (line_kind h a u q) j 1 ==> number_at (text h a u) q j (spec_ref_in h a u q j) ==>
  spec_means_text f m b z d e y (spec_mode_at q) n h a u w v g (spec_line_in q h a u 1 (spec_ref_in h a u q j)) 0 i = 1 ==>
  ?r. refers is_term (text h a u) q j r /\ writes (text h a u) (number_of h a u w v g) 17008 r 0 (tree (nodes m b z) i)
proof
  intro; have r "refers is_term (text h a u) q j (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ spec_line_in q h a u 1 (spec_ref_in h a u q j) < q /\ starts (text h a u) (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ is_term (text h a u) (spec_line_in q h a u 1 (spec_ref_in h a u q j)) /\ spec_mode_at (spec_line_in q h a u 1 (spec_ref_in h a u q j)) = spec_mode_at q"
    { apply term_line "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  cases r; exists "spec_line_in q h a u 1 (spec_ref_in h a u q j)"; conjs { assumption }
  unfold_at h2 [told_def]; apply h2 "f" { arith } { assumption } { left; assumption } { rewrite [h13]; assumption }
qed
