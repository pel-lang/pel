theorem kind_never_zero: !h a n p. ~(line_kind h a n p = 0)
proof intro; unfold_at h1 [line_kind_def]; note z kind_zero "spec_key h a n p"; absurd qed

theorem class_two: !k. spec_class k = 2 <=> k = 6 \/ k = 7
proof
  intro; unfold [spec_class_def]; by_cases "k <= 5" { have a "~(k = 6)" { arith }; have b "~(k = 7)" { arith }; simp [h1, a, b] }
  by_cases "k <= 7" { have a "k = 6 \/ k = 7" { arith }; simp [h1, h2, a] }
  have a "~(k = 6)" { arith }; have b "~(k = 7)" { arith }; simp [h1, h2, a, b]
  by_cases "14 <= k" { by_cases "k = 35" { simp [h4] } simp [h3, h4] }
  by_cases "k = 12" { simp [h4] } by_cases "k = 13" { simp [h5] } simp [h3, h4, h5]
qed

theorem class_one: !k. spec_class k = 1 <=> k <= 5
proof
  intro; unfold [spec_class_def]; by_cases "k <= 5" { simp [h1] }
  by_cases "k <= 7" { simp [h1, h2] }
  simp [h1, h2]
  by_cases "14 <= k" { by_cases "k = 35" { simp [h4] } simp [h3, h4] }
  by_cases "k = 12" { simp [h4] } by_cases "k = 13" { simp [h5] } simp [h3, h4, h5]
qed

theorem types_fit: !h a n. clean h a n ==> fits_class h a n is_type 2
proof
  intro; unfold [fits_class_def]; conjs { simp }
  intro; unfold [is_type_def]
  have a "says (Byte 116 (Byte 118 End)) (text h a n) p <=> line_kind h a n p = 6" { apply says_tv; conjs >> assumption }
  have b "says (Byte 116 (Byte 97 End)) (text h a n) p <=> line_kind h a n p = 7" { apply says_ta; conjs >> assumption }
  rewrite [a, b, class_two]
qed

theorem terms_fit: !h a n. clean h a n ==> fits_class h a n is_term 1
proof
  intro; unfold [fits_class_def]; conjs { simp }
  intro; unfold [is_term_def]
  have vx "says (Byte 118 End) (text h a n) p <=> line_kind h a n p = 3" { apply says_v; conjs >> assumption }
  have cx "says (Byte 99 End) (text h a n) p <=> line_kind h a n p = 4" { apply says_c; conjs >> assumption }
  have bx "says (Byte 98 End) (text h a n) p <=> line_kind h a n p = 5" { apply says_b; conjs >> assumption }
  have ax "says (Byte 97 End) (text h a n) p <=> line_kind h a n p = 1" { apply says_a; conjs >> assumption }
  have lx "says (Byte 108 End) (text h a n) p <=> line_kind h a n p = 2" { apply says_l; conjs >> assumption }
  rewrite [vx, cx, bx, ax, lx, class_one]; note z kind_never_zero "h" "a" "n" "p"
  split { intro; { arith | { cases h3 >> arith } } } { intro; arith }
qed
