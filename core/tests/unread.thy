theorem ends_somewhere: !s m l x k t. writes s m l x k t ==> ?j. closes_at s x j
proof
  apply writes_induct >> { intro; { assumption | meson | { probe; fail } } }
qed

theorem two_blanks: !s m l x n t. wide s x n /\ s (x + n) = 32 /\ ~(32 < s (x + n + 1)) ==> ~writes s m l x 0 t
proof
  intro; note e ends_somewhere "s" "m" "l" "x" "0" "t"; use e; note g ends_stuck "j" "s" "x" "n"; absurd
qed

theorem two_blanks_hold: !s l x n. wide s x n /\ s (x + n) = 32 /\ ~(32 < s (x + n + 1)) ==> ~line_holds s l x
proof
  intro; unfold_at h4 [line_holds_def]; note g ends_stuck "3" "s" "x" "n"; absurd
qed

theorem only_digits: !s x k p i v. place k s x p /\ (!j. j <= i ==> 32 < s (p + j)) /\ (s (p + i) < 48 \/ 57 < s (p + i)) ==> ~number_at s x k v
proof
  intro; unfold_at h4 [number_at_def]; have e "p' = p" { apply place_unique "k" "s" "x" >> assumption }
  simp_at h5 [e]; simp_at h6 [e]; unfold_at h5 [wide_def]
  by_cases "i < n" { note d h6 "i"; cases h3 { arith } arith }
  have g "32 < s (p + n)" { apply h2 >> arith }; absurd
qed

theorem only_digits_hold: !s l x p i. place 3 s x p /\ (!j. j <= i ==> 32 < s (p + j)) /\ (s (p + i) < 48 \/ 57 < s (p + i)) ==> ~line_holds s l x
proof
  intro; unfold_at h4 [line_holds_def, refers_def]; note g only_digits "s" "x" "3" "p" "i" "v"; absurd
qed

theorem only_c: !s x. line_of_kind (Byte 99 End) s x ==> ~line_of_kind (Byte 116 (Byte 118 End)) s x /\ ~line_of_kind (Byte 116 (Byte 97 End)) s x /\ ~line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s x /\ ~line_of_kind (Byte 118 End) s x /\ ~line_of_kind (Byte 98 End) s x /\ ~line_of_kind (Byte 97 End) s x /\ ~line_of_kind (Byte 108 End) s x
proof
  intro; unfold_at h1 [line_of_kind_def, says_def]; simp [line_of_kind_def, says_def, h1, h2, h3]
qed

theorem only_l: !s x. line_of_kind (Byte 108 End) s x ==> ~line_of_kind (Byte 116 (Byte 118 End)) s x /\ ~line_of_kind (Byte 116 (Byte 97 End)) s x /\ ~line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s x /\ ~line_of_kind (Byte 118 End) s x /\ ~line_of_kind (Byte 98 End) s x /\ ~line_of_kind (Byte 97 End) s x /\ ~line_of_kind (Byte 99 End) s x
proof
  intro; unfold_at h1 [line_of_kind_def, says_def]; simp [line_of_kind_def, says_def, h1, h2, h3]
qed

theorem defined_before: !s m l x k t. writes s m l x k t ==> k = 0 ==> line_of_kind (Byte 99 End) s x ==>
  !p. place 1 s x p /\ ~says (Byte 61 End) s p /\ ~says (Byte 64 End) s p /\ ~says (Byte 37 (Byte 83 End)) s p /\ ~says (Byte 37 (Byte 90 End)) s p ==>
  ?y j. y < x /\ named_by s x 1 y j /\ (line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) s y \/ line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s y)
proof
  apply writes_induct >> { intro; { arith | { use only_c "s" "x"; absurd } | { have e "p' = p" { apply place_unique "1" "s" "x" >> assumption }; simp_at h9 [e]; absurd } | { have e "p' = p" { apply place_unique "1" "s" "x" >> assumption }; simp_at h10 [e]; absurd } | { have e "p' = p" { apply place_unique "1" "s" "x" >> assumption }; simp_at h12 [e]; absurd } | { have e "p' = p" { apply place_unique "1" "s" "x" >> assumption }; simp_at h13 [e]; absurd } | meson | { probe; fail } } }
qed

theorem body_has_the_type: !s m l x t. line_of_kind (Byte 108 End) s x /\ writes s m l x 0 t ==>
  ?y a b f. refers is_type s x 1 y /\ writes s m l y 0 (Arrow a b) /\ t = Lam a f /\ typeof f = b
proof
  intro; note c writes_cases "s" "m" "l" "x" "0" "t"; use c
  cases c { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  cases h3 { { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } } }
  { arith | { simp_at h1 [h3, h6]; use only_l "s'" "x'"; absurd } | { rewrite [h3, h4, h5, h6]; exists "y" "a" "b" "f"; conjs >> assumption } | { probe; fail } }
qed
