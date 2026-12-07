theorem hl_alt_add_left: !m n k. m + (n + k) = n + (m + k)
proof meson [hl_ADD_AC] qed

theorem hl_alt_arith_add_0r: !n. n + 0 = n
proof apply hl_ADD_0 qed

theorem hl_alt_arith_mult_0r: !n. n * 0 = 0
proof apply hl_MULT_0 qed

theorem hl_alt_mult_suc: !m n. m * SUC n = m + m * n
proof apply hl_MULT_SUC qed

theorem hl_alt_arith_mult_comm: !m n. m * n = n * m
proof apply hl_MULT_SYM qed

theorem hl_alt_mult_add: !a b c. (a + b) * c = a * c + b * c
proof apply hl_RIGHT_ADD_DISTRIB qed

theorem hl_alt_arith_mult_add: !c a b. c * (a + b) = c * a + c * b
proof apply hl_LEFT_ADD_DISTRIB qed

theorem hl_alt_arith_mult_assoc: !a b c. a * (b * c) = (a * b) * c
proof apply hl_MULT_ASSOC qed

theorem hl_alt_arith_zero_le: !n. 0 <= n
proof apply hl_LE_0 qed

theorem hl_alt_arith_le_refl: !n. n <= n
proof apply hl_LE_REFL qed

theorem hl_alt_le_trans: !a b c. a <= b ==> b <= c ==> a <= c
proof meson [hl_LE_TRANS] qed

theorem hl_alt_add_eq_zero: !m n. m + n = 0 <=> m = 0 /\ n = 0
proof apply hl_ADD_EQ_0 qed

theorem hl_alt_arith_antisym: !m n. m <= n ==> n <= m ==> m = n
proof meson [hl_LE_ANTISYM] qed

theorem hl_alt_arith_le_add: !a b c d. a <= b ==> c <= d ==> a + c <= b + d
proof meson [hl_LE_ADD2] qed

theorem hl_alt_arith_le_mul: !k a b. a <= b ==> k * a <= k * b
proof meson [hl_LE_MULT_LCANCEL] qed

theorem hl_alt_arith_lt_le: !a b. a < b <=> SUC a <= b
proof meson [hl_LE_SUC_LT] qed

theorem hl_alt_add_cancel: !k m n. k + m = k + n <=> m = n
proof apply hl_EQ_ADD_LCANCEL qed

theorem hl_alt_arith_le_cancel: !a m n. a + m <= a + n <=> m <= n
proof apply hl_LE_ADD_LCANCEL qed

theorem hl_alt_arith_not_lt: !a b. ~(a < b) <=> b <= a
proof apply hl_NOT_LT qed

theorem hl_alt_arith_not_le: !a b. ~(a <= b) <=> b < a
proof apply hl_NOT_LE qed

theorem hl_alt_arith_assoc: !a b c. (a + b) + c = a + (b + c)
proof meson [hl_ADD_ASSOC] qed

theorem hl_alt_add_eq_self: !n k. n = n + k <=> k = 0
proof meson [hl_EQ_ADD_LCANCEL_0] qed

theorem hl_alt_plus_one_suc: !n. n + 1 = SUC n
proof meson [hl_ADD1] qed

theorem hl_alt_arith_ne: !a b. ~(a = b) ==> a < b \/ b < a
proof meson [hl_LT_CASES] qed
theorem hl_alt_set_in_empty: !(x:'a). set_in x set_empty <=> F
proof intro; rewrite [hl_NOT_IN_EMPTY] qed

theorem hl_alt_set_in_union: !(x:'a) s t. set_in x (set_union s t) <=> set_in x s \/ set_in x t
proof intro; rewrite [hl_IN_UNION] qed

theorem hl_alt_set_in_inter: !(x:'a) s t. set_in x (set_inter s t) <=> set_in x s /\ set_in x t
proof intro; rewrite [hl_IN_INTER] qed

theorem hl_alt_set_in_diff: !(x:'a) s t. set_in x (set_diff s t) <=> set_in x s /\ ~set_in x t
proof intro; rewrite [hl_IN_DIFF] qed

theorem hl_alt_set_in_remove: !(x:'a) s y. set_in x (set_remove s y) <=> ~(x = y) /\ set_in x s
proof intro; rewrite [hl_IN_DELETE]; split { intro; split >> assumption } { intro; split >> assumption } qed

theorem hl_alt_set_subset_in: !(s:'a -> bool) t. set_subset s t <=> (!x. set_in x s ==> set_in x t)
proof apply hl_SUBSET qed

theorem hl_alt_set_eq: !(s:'a -> bool) t. s = t <=> (!x. set_in x s <=> set_in x t)
proof apply hl_EXTENSION qed

theorem hl_hard_mult_lt: !a b c d. a < c /\ b < d ==> a * b < c * d
proof meson [hl_LT_MULT2] qed

theorem hl_hard_div_div: !m n p. 0 < n /\ 0 < p ==> DIV (DIV m n) p = DIV m (n * p)
proof
  intro
  have a "~(n = 0)" { arith }
  have b "~(p = 0)" { arith }
  have c "~(n * p = 0)" { rewrite [hl_MULT_EQ_0]; meson }
  use hl_DIV_DIV "m" "n" "p"
  use hl_div_eq "m" "n"; use hl_div_eq "DIV m n" "p"; use hl_div_eq "m" "n * p"
  meson
qed

theorem hl_hard_bit_field: !g. MOD (DIV g 64) 64 = DIV (MOD g 4096) 64
proof
  intro
  use hl_DIV_MOD "g" "64" "64"
  have a "hl_DIV g 64 = DIV g 64" { apply hl_div_eq; simp }
  have b "hl_MOD (DIV g 64) 64 = MOD (DIV g 64) 64" { apply hl_mod_eq; simp }
  have c "hl_MOD g 4096 = MOD g 4096" { apply hl_mod_eq; simp }
  have d "hl_DIV (MOD g 4096) 64 = DIV (MOD g 4096) 64" { apply hl_div_eq; simp }
  simp_at h1 [a, b, c, d]
  assumption
qed
