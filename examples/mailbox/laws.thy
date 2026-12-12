define public_ring h i = sq_at h (8 + MOD (sq_at h 1 + i) 256);
define public_history a b =
  (!i. i < sq_len a ==> sq_at a i < 256) /\
  (!j. j < sq_len b ==> sq_at b j = sq_at a j);
define public_queue h a b =
  spec_queue h /\ public_history a b /\
  sq_len a = sq_len b + sq_at h 6 + sq_at h 0 + sq_at h 4 /\
  (sq_at h 6 = 1 ==> sq_at h 7 = sq_at a (sq_len b)) /\
  (!i. i < sq_at h 0 ==> public_ring h i = sq_at a (sq_len b + sq_at h 6 + i)) /\
  (sq_at h 4 = 1 ==> sq_at h 5 = sq_at a (sq_len b + sq_at h 6 + sq_at h 0));

theorem mail_mod: !x. MOD x 256 < 256
proof intro; have b "0 < 256" { arith }; use div_mod "x" "256"; assumption qed

theorem mail_zero: !x. x < 256 ==> MOD (x + 0) 256 = x
proof intro; apply arith_mod "x + 0" "256" "0" "x" >> arith qed

theorem mail_shift: !x i. MOD (MOD (x + 1) 256 + i) 256 = MOD (x + (i + 1)) 256
proof
  intro; have b "0 < 256" { arith }
  use div_mod "x + 1" "256"
  use div_mod "MOD (x + 1) 256 + i" "256"
  have t "MOD (x + (i + 1)) 256 = MOD (MOD (x + 1) 256 + i) 256"
    { apply arith_mod "x + (i + 1)" "256" "DIV (x + 1) 256 + DIV (MOD (x + 1) 256 + i) 256" "MOD (MOD (x + 1) 256 + i) 256" >> arith }
  rewrite [t]
qed

theorem mail_distinct: !x i j. i < j /\ j < 256 ==> ~(MOD (x + i) 256 = MOD (x + j) 256)
proof
  intro; have b "0 < 256" { arith }
  use div_mod "x + i" "256"; use div_mod "x + j" "256"
  cases "DIV (x + i) 256 < DIV (x + j) 256" >> arith
qed
