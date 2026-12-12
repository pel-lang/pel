define ledger_live (v:num -> num) i = ~(v i = 256);
define ledger_assign (v:num -> num) (k:num) (x:num) i = if i = k then x else v i;
define ledger_empty (i:num) = 256;
define ledger_zero (i:num) = 0;

theorem ledger_rank_exists: ?c. (!v. c 0 v = 0) /\
  (!n v. c (SUC n) v = c n v + (if ledger_live v n then 1 else 0))
proof
  use num_rec "\(v:num -> num). 0" "\(a:(num -> num) -> num) (n:num) v. a v + (if ledger_live v n then 1 else 0)"
  exists "g"; split >> intro >> simp
qed

specify ledger_rank_rule ledger_rank ledger_rank_exists;

define ledger_ok v (g:num -> num) = ledger_rank 256 v <= 255 /\
  (!i. i < 256 ==> v i <= 256 /\ g i <= 255 /\ (ledger_live v i ==> 0 < g i));
define ledger_tail h t = !i. 1023 <= i /\ i < sq_len t ==> sq_at t i = sq_at h i;
define ledger_handle v (g:num -> num) k u = ledger_live v k /\ g k = u;
define ledger_sound rep = !h v g. rep h v g ==> ledger_ok v g /\ 1023 <= sq_len h;

theorem ledger_empty_rank: !n. ledger_rank n ledger_empty = 0
proof
  apply num_induct
  { simp [ledger_rank_rule] }
  { intro; simp [ledger_rank_rule, ledger_live_def, ledger_empty_def] }
qed

theorem ledger_empty_ok: ledger_ok ledger_empty ledger_zero
proof simp [ledger_ok_def, ledger_empty_rank, ledger_live_def, ledger_empty_def, ledger_zero_def] qed

theorem ledger_rank_step: !v i. ledger_rank (i + 1) v = ledger_rank i v + (if ledger_live v i then 1 else 0)
proof intro; have e "i + 1 = SUC i" { rewrite [sq_suc_plus] }; rewrite [e]; rewrite [ledger_rank_rule] qed

theorem ledger_mono: !n i v. i <= n ==> ledger_rank i v <= ledger_rank n v
proof
  apply num_induct
  { intro; have z "i = 0" { arith }; rewrite [z]; arith }
  { intro
    have le "i <= SUC n" { assumption }; unfold_at le [sq_suc_plus]
    cases "i = SUC n"
    { have eq "i = SUC n" { assumption }; rewrite [eq]; arith }
    { have ne "~(i = SUC n)" { assumption }; unfold_at ne [sq_suc_plus]
      have prev "ledger_rank i v <= ledger_rank n v" { apply h1; arith }
      rewrite [ledger_rank_rule]; arith } }
qed

theorem ledger_strict: !n i v. i < n /\ ledger_live v i ==> ledger_rank i v < ledger_rank n v
proof
  intro
  have m "ledger_rank (i + 1) v <= ledger_rank n v" { apply ledger_mono; arith }
  simp_at m [ledger_rank_step, h2]; arith
qed

theorem ledger_here: !v k x. ledger_assign v k x k = x
proof simp [ledger_assign_def] qed

theorem ledger_other: !v k x i. ~(i = k) ==> ledger_assign v k x i = v i
proof intro; simp [ledger_assign_def, h1] qed

theorem ledger_copy: !n v w. (!i. i < n ==> (ledger_live v i <=> ledger_live w i)) ==>
  ledger_rank n w = ledger_rank n v
proof
  apply num_induct
  { intro; simp [ledger_rank_rule] }
  { intro
    have a "ledger_live v n <=> ledger_live w n" { apply h2; rewrite [sq_suc_plus]; arith }
    have b "ledger_rank n w = ledger_rank n v" { apply h1; intro1; intro1; apply h2; rewrite [sq_suc_plus]; arith }
    simp [ledger_rank_rule, a, b] }
qed

theorem ledger_plus: !n v w k.
  k < n /\ ~ledger_live v k /\ ledger_live w k /\
  (!i. i < n /\ ~(i = k) ==> (ledger_live v i <=> ledger_live w i)) ==>
  ledger_rank n w = ledger_rank n v + 1
proof
  apply num_induct
  { intro; arith }
  { intro
    have lt "k < SUC n" { assumption }; unfold_at lt [sq_suc_plus]
    have a "~ledger_live v k" { assumption }
    have b "ledger_live w k" { assumption }
    have c "!i. i < SUC n /\ ~(i = k) ==> (ledger_live v i <=> ledger_live w i)" { assumption }
    cases "n = k"
    { have d "n = k" { assumption }
      have e "ledger_rank n w = ledger_rank n v" { apply ledger_copy; intro; apply c >> { { rewrite [sq_suc_plus]; arith } | arith } }
      rewrite [ledger_rank_rule]; rewrite [e]; rewrite [d]; simp [a, b] }
    { have d "ledger_live v n <=> ledger_live w n" { apply c >> { { rewrite [sq_suc_plus]; arith } | arith } }
      have e "ledger_rank n w = ledger_rank n v + 1" { apply h1 "v" "w" "k" >> { assumption | arith | { intro; apply c >> { { rewrite [sq_suc_plus]; arith } | arith } } } }
      rewrite [ledger_rank_rule]; rewrite [d, e]; arith } }
qed

theorem ledger_before: !n v k x. n <= k ==> ledger_rank n (ledger_assign v k x) = ledger_rank n v
proof
  intro; apply ledger_copy; intro
  have e "~(i = k)" { arith }; simp [ledger_live_def, ledger_assign_def, e]
qed

theorem ledger_add: !n v k x. k < n /\ ~ledger_live v k /\ x < 256 ==>
  ledger_rank n (ledger_assign v k x) = ledger_rank n v + 1
proof
  intro; apply ledger_plus "n" "v" "ledger_assign v k x" "k"
  { assumption }
  { assumption }
  { unfold [ledger_live_def]; rewrite [ledger_here]; arith }
  { intro; have e "~(i = k)" { assumption }; simp [ledger_live_def, ledger_assign_def, e] }
qed

theorem ledger_sub: !n v k. k < n /\ ledger_live v k ==>
  ledger_rank n v = ledger_rank n (ledger_assign v k 256) + 1
proof
  intro; apply ledger_plus "n" "ledger_assign v k 256" "v" "k"
  { assumption }
  { simp [ledger_live_def, ledger_here] }
  { assumption }
  { intro; have e "~(i = k)" { assumption }; simp [ledger_live_def, ledger_assign_def, e] }
qed

theorem ledger_stay: !n v k x. ledger_live v k /\ x < 256 ==>
  ledger_rank n (ledger_assign v k x) = ledger_rank n v
proof
  intro; apply ledger_copy; intro
  cases "i = k"
  { have a "i = k" { assumption }; rewrite [a]; simp [h1, ledger_here, ledger_live_def]; arith }
  { have e "~(i = k)" { assumption }; simp [ledger_live_def, ledger_assign_def, e] }
qed

theorem ledger_bounds: !v g i. ledger_ok v g /\ i < 256 ==>
  v i <= 256 /\ g i <= 255 /\ (ledger_live v i ==> 0 < g i)
proof unfold [ledger_ok_def]; intro; apply h2; assumption qed

theorem ledger_alloc: !v g k x. ledger_ok v g /\ k < 256 /\ x < 256 /\
  ~ledger_live v k /\ ~(ledger_rank 256 v = 255) /\ ~(g k = 255) ==>
  ledger_ok (ledger_assign v k x) (ledger_assign g k (g k + 1))
proof
  intro
  have a "ledger_rank 256 (ledger_assign v k x) = ledger_rank 256 v + 1" { apply ledger_add >> assumption }
  have b "ledger_rank 256 v <= 255" { unfold_at h1 [ledger_ok_def]; assumption }
  use ledger_bounds "v" "g" "k"
  unfold [ledger_ok_def]; split
  { arith }
  { intro; cases "i = k"
    { have e "i = k" { assumption }; rewrite [e]; rewrite [ledger_here]; conjs >> { arith | { intro; arith } } }
    { have e "~(i = k)" { assumption }
      have left "ledger_assign v k x i = v i" { apply ledger_other; assumption }
      have right "ledger_assign g k (g k + 1) i = g i" { apply ledger_other; assumption }
      unfold [ledger_live_def]; rewrite [left, right]
      use ledger_bounds "v" "g" "i"
      unfold_at h14 [ledger_live_def]; conjs >> assumption } }
qed

theorem ledger_drop: !v g k. ledger_ok v g /\ k < 256 /\ ledger_live v k ==>
  ledger_ok (ledger_assign v k 256) g
proof
  intro
  have a "ledger_rank 256 v = ledger_rank 256 (ledger_assign v k 256) + 1" { apply ledger_sub >> assumption }
  have b "ledger_rank 256 v <= 255" { unfold_at h1 [ledger_ok_def]; assumption }
  unfold [ledger_ok_def]; split
  { arith }
  { intro; use ledger_bounds "v" "g" "i"
    cases "i = k"
    { have e "i = k" { assumption }; use ledger_bounds "v" "g" "k"; simp [ledger_live_def, ledger_assign_def, e] }
    { have e "~(i = k)" { assumption }
      have l "ledger_assign v k 256 i = v i" { apply ledger_other; assumption }
      have lg "ledger_live (ledger_assign v k 256) i <=> ledger_live v i" { unfold [ledger_live_def]; rewrite [l] }
      rewrite [lg, l]; conjs >> assumption } }
qed

theorem ledger_store: !v g k x. ledger_ok v g /\ k < 256 /\ x < 256 /\ ledger_live v k ==>
  ledger_ok (ledger_assign v k x) g
proof
  intro
  have a "ledger_rank 256 (ledger_assign v k x) = ledger_rank 256 v" { apply ledger_stay >> assumption }
  have b "ledger_rank 256 v <= 255" { unfold_at h1 [ledger_ok_def]; assumption }
  unfold [ledger_ok_def]; split
  { arith }
  { intro; use ledger_bounds "v" "g" "i"
    cases "i = k"
    { have e "i = k" { assumption }
      use ledger_bounds "v" "g" "k"
      have p "0 < g k" { apply h12; assumption }
      rewrite [e]; rewrite [ledger_here]; conjs >> { arith | { intro; arith } } }
    { have e "~(i = k)" { assumption }
      have l "ledger_assign v k x i = v i" { apply ledger_other; assumption }
      have lg "ledger_live (ledger_assign v k x) i <=> ledger_live v i" { unfold [ledger_live_def]; rewrite [l] }
      rewrite [lg, l]; conjs >> assumption } }
qed

theorem ledger_old: !s k v i. ~(i = k) ==> sq_at (sq_put s k v) i = sq_at s i
proof intro; rewrite [sq_at_put_if]; simp [h1] qed

theorem ledger_new: !s k v. k < sq_len s ==> sq_at (sq_put s k v) k = v
proof intro; rewrite [sq_at_put_if]; simp [h1] qed

theorem ledger_keep: !h k x. k < 1023 ==> ledger_tail h (sq_put h k x)
proof unfold [ledger_tail_def]; intro; apply ledger_old; arith qed
