theorem hl_alt_mult_assoc: !a b c. a * (b * c) = (a * b) * c
proof intro; rewrite [hl_MULT_ASSOC] qed

theorem hl_use_simp: !m n p. (m + n) * p + 0 = m * p + n * p
proof intro; simp [hl_RIGHT_ADD_DISTRIB] qed

theorem hl_use_arith: !a b. a * b + 1 <= b * a + 2
proof intro; note c hl_MULT_SYM "a" "b"; arith qed

theorem hl_use_meson: !(v:hl_1) w. v = w
proof intro; meson [hl_one] qed

theorem hl_use_auto: !m n. m = n ==> ~(m < n)
proof auto [hl_LT_REFL] qed
