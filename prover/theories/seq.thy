datatype seq = SNil | SCons num seq;

primrec sq_len: sq_len SNil = 0 /\ (!x s. sq_len (SCons x s) = sq_len s + 1);

primrec sq_at:
  (!(i:num). sq_at SNil i = 0) /\
  (!x s i. sq_at (SCons x s) i = (if i = 0 then x else sq_at s (DIFF i 1)));

theorem sq_of_exists: ?g. (!(f:num -> num). g 0 f = SNil) /\
  (!n f. g (SUC n) f = SCons (f 0) (g n (\i. f (i + 1))))
proof
  use num_rec "\(f:num -> num). SNil" "\(g:(num -> num) -> seq) (n:num) (f:num -> num). SCons (f 0) (g (\i. f (i + 1)))"
  exists "g"; split >> intro >> simp
qed

specify sq_of_raw sq_of sq_of_exists;

theorem sq_suc_plus: !n. SUC n = n + 1
proof intro; rewrite [plus_one_suc] qed

theorem sq_of_zero: !f. sq_of 0 f = SNil
proof intro; simp [sq_of_raw] qed

theorem sq_of_suc: !n f. sq_of (SUC n) f = SCons (f 0) (sq_of n (\i. f (i + 1)))
proof intro; simp [sq_of_raw] qed

theorem sq_len_of [simp]: !n f. sq_len (sq_of n f) = n
proof
  apply num_induct
  { intro; simp [sq_of_zero, sq_len_def] }
  { intro; simp [sq_of_suc, sq_len_def, h1, plus_one_suc] }
qed

theorem sq_at_of: !n f i. i < n ==> sq_at (sq_of n f) i = f i
proof
  apply num_induct
  { intro; arith }
  { intro; rewrite [sq_of_suc, sq_at_def]
    cases "i = 0"
    { simp [h3] }
    { have h4 "i < n + 1" { rewrite [plus_one_suc]; assumption }
      have b "DIFF i 1 < n" { have ds "i = 1 + DIFF i 1" { apply diff_spec; arith }; arith }
      have e "sq_at (sq_of n (\i. f (i + 1))) (DIFF i 1) = f (DIFF i 1 + 1)" { note t h1 "\i. (f:num -> num) (i + 1)" "DIFF i 1"; apply t; assumption }
      have d "DIFF i 1 + 1 = i" { have ds "i = 1 + DIFF i 1" { apply diff_spec; arith }; arith }
      simp [h3, e, d] } }
qed

theorem sq_at_out: !s i. sq_len s <= i ==> sq_at s i = 0
proof
  apply seq_induct
  { intro; simp [sq_at_def] }
  { intro; unfold_at h2 [sq_len_def]; rewrite [sq_at_def]
    have n "~(i = 0)" { arith }
    have b "sq_len x1 <= DIFF i 1" { have ds "i = 1 + DIFF i 1" { apply diff_spec; arith }; arith }
    have e "sq_at x1 (DIFF i 1) = 0" { apply h1; assumption }
    simp [n, e] }
qed

theorem sq_at_of_out: !n f i. n <= i ==> sq_at (sq_of n f) i = 0
proof intro; apply sq_at_out; rewrite [sq_len_of]; assumption qed

theorem sq_of_cong: !n f g. (!i. i < n ==> f i = g i) ==> sq_of n f = sq_of n g
proof
  apply num_induct
  { intro; simp [sq_of_zero] }
  { intro; rewrite [sq_of_suc]
    unfold_at h2 [sq_suc_plus]
    have a "(f:num -> num) 0 = g 0" { apply h2; arith }
    have b "sq_of n (\i. (f:num -> num) (i + 1)) = sq_of n (\i. g (i + 1))" { apply h1; intro; apply h2; arith }
    rewrite [a, b] }
qed

theorem sq_of_at: !s. sq_of (sq_len s) (sq_at s) = s
proof
  apply seq_induct
  { simp [sq_len_def, sq_of_zero] }
  { intro; have e "sq_len x1 + 1 = SUC (sq_len x1)" { apply plus_one_suc }
    rewrite [sq_len_def, e, sq_of_suc]
    have a "sq_at (SCons x0 x1) 0 = x0" { simp [sq_at_def] }
    have b "sq_of (sq_len x1) (\i. sq_at (SCons x0 x1) (i + 1)) = sq_of (sq_len x1) (sq_at x1)"
      { apply sq_of_cong; intro; simp [sq_at_def]
        have z "~(i + 1 = 0)" { arith }
        have d "DIFF (i + 1) 1 = i" { apply arith_diff; arith }
        simp [z, d] }
    rewrite [a, b, h1] }
qed

theorem sq_ext: !a b. sq_len a = sq_len b /\ (!i. i < sq_len a ==> sq_at a i = sq_at b i) ==> a = b
proof
  intro
  have c "sq_of (sq_len a) (sq_at a) = sq_of (sq_len a) (sq_at b)" { apply sq_of_cong; assumption }
  have ea "sq_of (sq_len a) (sq_at a) = a" { apply sq_of_at }
  have eb "sq_of (sq_len b) (sq_at b) = b" { apply sq_of_at }
  have l "sq_len a = sq_len b" { assumption }
  have t "sq_of (sq_len a) (sq_at b) = b" { rewrite [l]; assumption }
  unfold_at c [ea, t]; assumption
qed


theorem sq_at_of_if [simp]: !n f i. sq_at (sq_of n f) i = (if i < n then f i else 0)
proof
  intro; cases "i < n"
  { have e "sq_at (sq_of n f) i = f i" { apply sq_at_of; assumption }; simp [e, h1] }
  { have e "sq_at (sq_of n f) i = 0" { apply sq_at_of_out; arith }; simp [e, h1] }
qed

theorem sq_len_nil [simp]: sq_len SNil = 0
proof simp [sq_len_def] qed

theorem sq_at_nil [simp]: !i. sq_at SNil i = 0
proof intro; simp [sq_at_def] qed

define sq_push s x = sq_of (sq_len s + 1) (\i. if i < sq_len s then sq_at s i else x);

define sq_cat a b = sq_of (sq_len a + sq_len b) (\i. if i < sq_len a then sq_at a i else sq_at b (DIFF i (sq_len a)));

define sq_sub s a b = sq_of (DIFF b a) (\i. sq_at s (a + i));

theorem sq_len_push [simp]: !s x. sq_len (sq_push s x) = sq_len s + 1
proof intro; simp [sq_push_def] qed

theorem sq_at_push [simp]: !s x i. sq_at (sq_push s x) i = (if i < sq_len s then sq_at s i else if i = sq_len s then x else 0)
proof
  intro; simp [sq_push_def]
  cases "i < sq_len s"
  { have a "i < sq_len s + 1" { arith }; simp [h1, a] }
  { cases "i = sq_len s"
    { have a "sq_len s < sq_len s + 1" { arith }; have n "~(sq_len s < sq_len s)" { arith }; simp [h2, a, n] }
    { have a "~(i < sq_len s + 1)" { arith }; simp [h1, h2, a] } }
qed

theorem sq_len_cat [simp]: !a b. sq_len (sq_cat a b) = sq_len a + sq_len b
proof intro; simp [sq_cat_def] qed

theorem sq_at_cat [simp]: !a b i. sq_at (sq_cat a b) i = (if i < sq_len a then sq_at a i else sq_at b (DIFF i (sq_len a)))
proof
  intro; simp [sq_cat_def]
  cases "i < sq_len a"
  { have c "i < sq_len a + sq_len b" { arith }; simp [h1, c] }
  { cases "i < sq_len a + sq_len b"
    { simp [h1, h2] }
    { have d "i = sq_len a + DIFF i (sq_len a)" { apply diff_spec; arith }
      have o "sq_at b (DIFF i (sq_len a)) = 0" { apply sq_at_out; arith }
      simp [h1, h2, o] } }
qed

theorem sq_len_sub [simp]: !s a b. sq_len (sq_sub s a b) = DIFF b a
proof intro; simp [sq_sub_def] qed

theorem sq_at_sub [simp]: !s a b i. sq_at (sq_sub s a b) i = (if i < DIFF b a then sq_at s (a + i) else 0)
proof intro; simp [sq_sub_def] qed

theorem sq_of_eq: !n f b. sq_len b = n /\ (!i. i < n ==> f i = sq_at b i) ==> sq_of n f = b
proof
  intro; apply sq_ext
  { simp; rewrite [h1] }
  { intro; unfold_at h3 [sq_len_of]; have e "(f:num -> num) i = sq_at b i" { apply h2; assumption }; simp [h3, e] }
qed

theorem sq_eq_of: !n f b. sq_len b = n /\ (!i. i < n ==> f i = sq_at b i) ==> b = sq_of n f
proof intro; have e "sq_of n f = b" { apply sq_of_eq >> assumption }; rewrite [e] qed

theorem sq_of_snoc: !n f. sq_of (n + 1) f = sq_push (sq_of n f) (f n)
proof
  intro; apply sq_ext
  { simp }
  { intro; unfold_at h1 [sq_len_of]; simp [h1]
    cases "i < n"
    { simp [h2] }
    { have e "i = n" { arith }; have nn "~(n < n)" { arith }; simp [h2, e, nn] } }
qed

theorem sq_sub_of: !n m f. n <= m ==> sq_sub (sq_of m f) 0 n = sq_of n f
proof
  intro; apply sq_ext
  { simp; apply arith_diff; arith }
  { intro; unfold_at h2 [sq_len_sub]; have d "DIFF n 0 = n" { apply arith_diff; arith }
    have a "i < n" { unfold_at h2 [d]; assumption }
    have b "i < m" { arith }
    have z "0 + i = i" { arith }
    simp [d, a, b, z] }
qed

theorem sq_sub_snoc: !s a b. a <= b ==> sq_sub s a (b + 1) = sq_push (sq_sub s a b) (sq_at s b)
proof
  intro
  have d "b = a + DIFF b a" { apply diff_spec; assumption }
  have e "DIFF (b + 1) a = DIFF b a + 1" { apply arith_diff; arith }
  apply sq_ext
  { simp [e] }
  { intro; unfold_at h2 [sq_len_sub, e]; simp [e, h2]
    cases "i < DIFF b a"
    { simp [h3] }
    { have q "i = DIFF b a" { arith }; have w "a + DIFF b a = b" { arith }; have nn "~(DIFF b a < DIFF b a)" { arith }; simp [h3, q, w, nn] } }
qed

theorem sq_sub_cong: !s t a b. a <= b /\ (!i. a <= i /\ i < b ==> sq_at s i = sq_at t i) ==> sq_sub s a b = sq_sub t a b
proof
  intro; unfold [sq_sub_def]; apply sq_of_cong; intro
  have d "b = a + DIFF b a" { apply diff_spec; assumption }; apply h2; arith
qed

theorem sq_sub_all: !s. sq_sub s 0 (sq_len s) = s
proof
  intro
  have d "DIFF (sq_len s) 0 = sq_len s" { apply arith_diff; arith }
  apply sq_ext
  { simp [d] }
  { intro; unfold_at h1 [sq_len_sub, d]; have z "0 + i = i" { arith }; simp [d, h1, z] }
qed

theorem sq_sub_compose: !s a b i j.
  i <= j ==> a + j <= b ==>
  sq_sub (sq_sub s a b) i j = sq_sub s (a + i) (a + j)
proof
  intro
  have d "DIFF (a + j) (a + i) = DIFF j i" { apply arith_diff; diffs; arith }
  apply sq_ext
  { simp [d] }
  { intro; unfold_at h3 [sq_len_sub]
    have inb "i + i' < DIFF b a" { diffs; arith }
    have add "a + (i + i') = a + i + i'" { arith }
    simp [d, h3, inb, add] }
qed

theorem sq_sub_prefix: !s b i j.
  i <= j ==> j <= b ==> sq_sub (sq_sub s 0 b) i j = sq_sub s i j
proof
  intro
  use sq_sub_compose "s" "0" "b" "i" "j"
  simp_at h3 [arith_add_0l]
  apply h3 >> assumption
qed

theorem sq_cat_nil [simp]: !a. sq_cat a SNil = a
proof
  intro; apply sq_ext
  { simp }
  { intro; unfold_at h1 [sq_len_cat, sq_len_nil]; have a1 "i < sq_len a" { arith }; simp [a1] }
qed

theorem sq_cat_push: !a b x. sq_cat a (sq_push b x) = sq_push (sq_cat a b) x
proof
  intro; apply sq_ext
  { simp; arith }
  { intro; unfold_at h1 [sq_len_cat, sq_len_push]; simp
    cases "i < sq_len a"
    { have c "i < sq_len a + sq_len b" { arith }; simp [h2, c] }
    { have d "i = sq_len a + DIFF i (sq_len a)" { apply diff_spec; arith }
      cases "i < sq_len a + sq_len b"
      { have c "DIFF i (sq_len a) < sq_len b" { arith }; simp [h2, h3, c] }
      { have c "~(DIFF i (sq_len a) < sq_len b)" { arith }
        have e1 "DIFF i (sq_len a) = sq_len b" { arith }
        have e2 "i = sq_len a + sq_len b" { arith }
        simp [h2, h3, c, e1, e2]
        have n1 "~(sq_len a + sq_len b < sq_len a)" { arith }
        have n2 "~(sq_len a + sq_len b < sq_len a + sq_len b)" { arith }
        have n3 "DIFF (sq_len a + sq_len b) (sq_len a) = sq_len b" { apply arith_diff; arith }
        have n4 "~(sq_len b < sq_len b)" { arith }
        simp [n1, n2, n3, n4] } } }
qed

theorem sq_eq_len: !(a:seq) b. a = b ==> sq_len a = sq_len b
proof intro; rewrite [h1] qed

theorem sq_eq_at: !(a:seq) b. a = b ==> (!i. sq_at a i = sq_at b i)
proof intro; rewrite [h1] qed

theorem sq_at_index: !(s:seq) i j. i = j ==> sq_at s i = sq_at s j
proof intro; rewrite [h1] qed
