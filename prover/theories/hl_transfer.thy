theorem hl_sub_diff: !m n. n <= m ==> hl_sub m n = DIFF m n
proof
  intro
  use hl_SUB_ADD "m" "n"
  use arith_diff "m" "n" "hl_sub m n"
  have q "DIFF m n = hl_sub m n" { apply h3; rewrite [add_comm]; assumption }
  rewrite [q]
qed

theorem hl_sub_zero: !m n. m <= n ==> hl_sub m n = 0
proof intro; rewrite [hl_SUB_EQ_0]; assumption qed

theorem hl_div_eq: !m n. ~(n = 0) ==> hl_DIV m n = DIV m n
proof
  intro
  use hl_DIVISION "m" "n"
  use arith_div "m" "n" "hl_DIV m n" "hl_MOD m n"
  have q "DIV m n = hl_DIV m n" { apply h4 { meson } { assumption } }
  rewrite [q]
qed

theorem hl_mod_eq: !m n. ~(n = 0) ==> hl_MOD m n = MOD m n
proof
  intro
  use hl_DIVISION "m" "n"
  use arith_mod "m" "n" "hl_DIV m n" "hl_MOD m n"
  have q "MOD m n = hl_MOD m n" { apply h4 { meson } { assumption } }
  rewrite [q]
qed

theorem hl_ge_le: !m n. hl_ge m n <=> n <= m
proof rewrite [hl_GE]; intro; simp qed

theorem hl_gt_lt: !m n. hl_gt m n <=> n < m
proof rewrite [hl_GT]; intro; simp qed

theorem hl_exp_pow2: !n. hl_EXP 2 n = pow2 n
proof apply num_induct { simp [hl_EXP] } { intro; simp [hl_EXP] } qed

theorem hl_insert_eq: !(x:'a) s. hl_INSERT x s = set_insert s x
proof intro; apply set_ext; intro; rewrite [hl_IN_INSERT, set_in_insert] qed
