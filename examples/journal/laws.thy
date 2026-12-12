
define public_result (x:num) (tag:num) = if tag = 0 then 256 else x;
define public_value h k = public_result (sq_at h (262 + k)) (sq_at h (6 + k));
define public_entry s n k (prior:num) =
  if k = sq_at s (3 * n)
  then public_result (sq_at s (3 * n + 1)) (sq_at s (3 * n + 2))
  else prior;

theorem journal_exists: ?c. (!s k. c 0 s k = 256) /\
  (!n s k. c (SUC n) s k = public_entry s n k (c n s k))
proof
  use num_rec "\(s:seq) (k:num). 256" "\(a:seq -> num -> num) (n:num) s k. public_entry s n k (a s k)"
  exists "g"; split >> intro >> simp
qed

specify journal_rule public_journal journal_exists;

define public_replay s k = public_journal (DIV (sq_len s) 3) s k;
define public_map h s = !k. k < 256 ==> public_value h k = public_replay s k;
define public_prefix s t = sq_len s <= sq_len t /\ (!i. i < sq_len s ==> sq_at s i = sq_at t i);
define public_checkpoint d t u = public_prefix d u /\ public_prefix u t;
define public_disk s n = sq_sub s 0 n;
define public_record q = sq_len q = 3 /\ sq_at q 0 < 256 /\ sq_at q 1 < 256 /\ spec_record (sq_at q 1) (sq_at q 2);
define public_closed h = 518 <= sq_len h /\ sq_at h 0 = 0;
define public_scanned h s = spec_recovering h /\ sq_len s = 3 * DIV (sq_len s) 3 + sq_at h 1 /\
  (1 <= sq_at h 1 ==> sq_at h 2 = sq_at s (3 * DIV (sq_len s) 3) /\ sq_at h 2 < 256) /\
  (sq_at h 1 = 2 ==> sq_at h 3 = sq_at s (3 * DIV (sq_len s) 3 + 1) /\ sq_at h 3 < 256) /\
  public_map h s;
define public_aligned s = sq_len s = 3 * DIV (sq_len s) 3;
define public_ready h s = spec_available h /\ public_aligned s /\ public_map h s;
define public_writing h s q = spec_appending h /\ public_aligned s /\ public_record q /\
  sq_at h 2 = sq_at q 0 /\ sq_at h 3 = sq_at q 1 /\ sq_at h 4 = sq_at q 2 /\ public_map h s;
define public_snapshot s q i = sq_cat s (public_disk q i);
define public_fault h s = sq_at h 0 = 4 /\ spec_readable h /\ ~spec_available h /\ spec_closable h /\ public_map h s;

theorem journal_div: !n m. m < 3 ==> DIV (3 * n + m) 3 = n
proof intro; apply arith_div "3 * n + m" "3" "n" "m" >> arith qed

theorem journal_step: !n s k.
  public_journal (n + 1) s k = public_entry s n k (public_journal n s k)
proof
  intro; have a "n + 1 = SUC n" { rewrite [sq_suc_plus] }; rewrite [a, journal_rule]
qed

theorem journal_same: !n s t k. (!i. i < 3 * n ==> sq_at s i = sq_at t i) ==>
  public_journal n s k = public_journal n t k
proof
  apply num_induct
  { intro; rewrite [journal_rule] }
  { intro
    have a "sq_at s (3 * n) = sq_at t (3 * n)" { apply h2; rewrite [sq_suc_plus]; arith }
    have b "sq_at s (3 * n + 1) = sq_at t (3 * n + 1)" { apply h2; rewrite [sq_suc_plus]; arith }
    have c "sq_at s (3 * n + 2) = sq_at t (3 * n + 2)" { apply h2; rewrite [sq_suc_plus]; arith }
    have d "public_journal n s k = public_journal n t k" { apply h1; intro; apply h2; rewrite [sq_suc_plus]; arith }
    rewrite [journal_rule]; unfold [public_entry_def]; rewrite [a, b, c, d] }
qed

theorem journal_count: !s n a. sq_len s = 3 * n + a /\ a < 3 ==> DIV (sq_len s) 3 = n
proof intro; rewrite [h1]; apply journal_div; assumption qed

theorem journal_cut: !s n. n <= sq_len s ==> public_prefix (public_disk s n) s /\ sq_len (public_disk s n) = n
proof
  intro; unfold [public_prefix_def, public_disk_def]; rewrite [sq_len_sub]; diffs; conjs
  { arith }
  { intro; rewrite [sq_at_sub]; ifs; simp [] }
  { arith }
qed

theorem journal_stable: !s t n k.
  public_prefix s t /\ DIV (sq_len s) 3 = n /\ DIV (sq_len t) 3 = n ==>
  public_replay t k = public_replay s k
proof
  intro; unfold [public_replay_def]; rewrite [h2, h3]
  have d "sq_len s = 3 * DIV (sq_len s) 3 + MOD (sq_len s) 3 /\ MOD (sq_len s) 3 < 3" { apply div_mod; arith }
  unfold_at h1 [public_prefix_def]
  apply journal_same; intro; have e "sq_at s i = sq_at t i" { apply h4; arith }; rewrite [e]
qed

theorem journal_repair: !s n. n = 3 * DIV (sq_len s) 3 ==>
  public_prefix (public_disk s n) s /\ public_aligned (public_disk s n) /\
  sq_len (public_disk s n) = n /\ (!k. public_replay (public_disk s n) k = public_replay s k)
proof
  intro
  have d "sq_len s = 3 * DIV (sq_len s) 3 + MOD (sq_len s) 3 /\ MOD (sq_len s) 3 < 3" { apply div_mod; arith }
  have le "n <= sq_len s" { arith }; use journal_cut "s" "n"
  have count "DIV (sq_len (public_disk s n)) 3 = DIV (sq_len s) 3"
    { apply journal_count "public_disk s n" "DIV (sq_len s) 3" "0" >> arith }
  conjs
  { assumption }
  { unfold [public_aligned_def]; arith }
  { assumption }
  { intro
    have a "public_replay s k = public_replay (public_disk s n) k"
      { apply journal_stable "public_disk s n" "s" "DIV (sq_len s) 3" "k" >> { assumption | arith } }
    rewrite [a] }
qed

theorem journal_tail: !s q n k. public_aligned s /\ n < 3 ==>
  public_replay (public_snapshot s q n) k = public_replay s k
proof
  intro; unfold_at h1 [public_aligned_def]; unfold [public_snapshot_def, public_disk_def]
  apply journal_stable "s" "sq_cat s (sq_sub q 0 n)" "DIV (sq_len s) 3" "k"
  { unfold [public_prefix_def]; split { rewrite [sq_len_cat]; arith } { intro; simp [sq_at_cat] } }
  { arith }
  { apply journal_count "sq_cat s (sq_sub q 0 n)" "DIV (sq_len s) 3" "n"
    { rewrite [sq_len_cat, sq_len_sub]; diffs; arith }
    { assumption } }
qed

theorem journal_append: !s q k. public_aligned s /\ sq_len q = 3 ==>
  public_replay (sq_cat s q) k =
    (if k = sq_at q 0 then public_result (sq_at q 1) (sq_at q 2) else public_replay s k)
proof
  intro; unfold_at h1 [public_aligned_def]
  have count "DIV (sq_len (sq_cat s q)) 3 = DIV (sq_len s) 3 + 1"
    { apply journal_count "sq_cat s q" "DIV (sq_len s) 3 + 1" "0" >> { { rewrite [sq_len_cat]; arith } | arith } }
  have a "public_journal (DIV (sq_len s) 3) (sq_cat s q) k = public_journal (DIV (sq_len s) 3) s k"
    { apply journal_same; intro; rewrite [sq_at_cat]; ifs; simp [] }
  have b "!i. i < 3 ==> sq_at (sq_cat s q) (3 * DIV (sq_len s) 3 + i) = sq_at q i"
    { intro; rewrite [sq_at_cat]; diffs; ifs; alike_num }
  have l "sq_at (sq_cat s q) (3 * DIV (sq_len s) 3) = sq_at q 0"
    { rewrite [sq_at_cat]; diffs; ifs; alike_num }
  have m "sq_at (sq_cat s q) (3 * DIV (sq_len s) 3 + 1) = sq_at q 1" { apply b; arith }
  have n "sq_at (sq_cat s q) (3 * DIV (sq_len s) 3 + 2) = sq_at q 2" { apply b; arith }
  unfold [public_replay_def]; rewrite [count]; rewrite [journal_step]; unfold [public_entry_def]; rewrite [a, l, m, n]
qed

define journal_update h k x op = sq_put (sq_put h (6 + k) op) (262 + k) x;

theorem journal_metadata: !h j x k. j < 6 ==> public_value (sq_put h j x) k = public_value h k
proof intro; unfold [public_value_def]; rewrite [sq_at_put_if]; ifs; simp [] qed

theorem journal_keep: !h j x s. j < 6 /\ public_map h s ==> public_map (sq_put h j x) s
proof unfold [public_map_def]; intro; have e "public_value (sq_put h j x) k = public_value h k" { apply journal_metadata; assumption }; rewrite [e]; apply h2; assumption qed

theorem journal_store: !h key x op k. 518 <= sq_len h /\ key < 256 /\ k < 256 ==>
  public_value (journal_update h key x op) k = (if k = key then public_result x op else public_value h k)
proof
  intro; unfold [public_value_def, journal_update_def]
  cases "k = key"
  { have e "k = key" { assumption }; rewrite [e]; rewrite [sq_at_put_if, sq_len_put]; ifs; simp [] }
  { rewrite [sq_at_put_if, sq_len_put]; ifs; simp [] }
qed

theorem journal_commit: !h s q. 518 <= sq_len h /\ public_map h s /\ public_aligned s /\ public_record q ==>
  public_map (journal_update h (sq_at q 0) (sq_at q 1) (sq_at q 2)) (sq_cat s q) /\ public_aligned (sq_cat s q)
proof
  intro; unfold_at h4 [public_record_def]
  split
  { unfold [public_map_def]; intro
    have v "public_value h k = public_replay s k" { unfold_at h2 [public_map_def]; apply h2; assumption }
    have a "public_value (journal_update h (sq_at q 0) (sq_at q 1) (sq_at q 2)) k = (if k = sq_at q 0 then public_result (sq_at q 1) (sq_at q 2) else public_value h k)" { apply journal_store >> assumption }
    use journal_append "s" "q" "k"; rewrite [a, v, h9] }
  { unfold_at h3 [public_aligned_def]
    have count "DIV (sq_len (sq_cat s q)) 3 = DIV (sq_len s) 3 + 1"
      { apply journal_count "sq_cat s q" "DIV (sq_len s) 3 + 1" "0" >> { { rewrite [sq_len_cat]; arith } | arith } }
    unfold [public_aligned_def]; rewrite [count, sq_len_cat]; arith }
qed

theorem journal_durable: !s u. public_checkpoint s s u ==> u = s
proof
  unfold [public_checkpoint_def, public_prefix_def]; intro
  apply sq_ext { arith } { intro; apply h4; assumption }
qed

theorem journal_extend: !s x. public_prefix s (sq_push s x)
proof
  intro; unfold [public_prefix_def]; split { rewrite [sq_len_push]; arith } { intro; simp [sq_at_push] }
qed

theorem journal_next: !s x a k. sq_len s = 3 * DIV (sq_len s) 3 + a /\ a < 2 ==>
  public_replay (sq_push s x) k = public_replay s k
proof
  intro; apply journal_stable "s" "sq_push s x" "DIV (sq_len s) 3" "k"
  { apply journal_extend }
  { arith }
  { apply journal_count "sq_push s x" "DIV (sq_len s) 3" "a + 1" >> { { rewrite [sq_len_push]; arith } | arith } }
qed

theorem journal_last: !s op k. sq_len s = 3 * DIV (sq_len s) 3 + 2 ==>
  public_replay (sq_push s op) k =
    (if k = sq_at s (3 * DIV (sq_len s) 3)
      then public_result (sq_at s (3 * DIV (sq_len s) 3 + 1)) op else public_replay s k)
proof
  intro
  have n "DIV (sq_len (sq_push s op)) 3 = DIV (sq_len s) 3 + 1"
    { apply journal_count "sq_push s op" "DIV (sq_len s) 3 + 1" "0" >> { { rewrite [sq_len_push]; arith } | arith } }
  have a "public_journal (DIV (sq_len s) 3) (sq_push s op) k = public_journal (DIV (sq_len s) 3) s k"
    { apply journal_same; intro; rewrite [sq_at_push]; ifs; simp [] }
  unfold [public_replay_def]; rewrite [n]; rewrite [journal_step]; unfold [public_entry_def]
  rewrite [a, sq_at_push]; ifs; simp []
qed

theorem journal_fault: !h s. 518 <= sq_len h /\ public_map h s ==> public_fault (sq_put h 0 4) s
proof
  intro; have l "0 < sq_len h" { arith }
  unfold [public_fault_def, spec_available_def, spec_readable_def, spec_closable_def]
  simp [sq_len_put, sq_at_put_if, l]; apply journal_keep >> { assumption | arith }
qed
