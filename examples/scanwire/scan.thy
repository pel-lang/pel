theorem wire_prefix: !n a b h. n <= sq_len a ==>
  spec_scan h (sq_cat a b) n = spec_scan h a n /\
  spec_responses h (sq_cat a b) n = spec_responses h a n
proof
  apply num_induct
  { intro; simp [spec_scan_zero, spec_responses_zero] }
  { intro
    have lt "n < sq_len a" { unfold_at h2 [sq_suc_plus]; arith }
    have le "n <= sq_len a" { arith }
    use h1 "a" "b" "h"
    rewrite [sq_suc_plus, spec_scan_next, spec_responses_next]
    simp [lt] }
qed

theorem wire_cat: !n a b h.
  spec_scan h (sq_cat a b) (sq_len a + n) = spec_scan (spec_scan h a (sq_len a)) b n /\
  spec_responses h (sq_cat a b) (sq_len a + n) =
    sq_cat (spec_responses h a (sq_len a)) (spec_responses (spec_scan h a (sq_len a)) b n)
proof
  apply num_induct
  { intro; have z "sq_len a + 0 = sq_len a" { arith }
    rewrite [z, spec_scan_zero, spec_responses_zero, sq_cat_nil]
    apply wire_prefix; arith }
  { intro; use h1 "a" "b" "h"
    have e "sq_len a + SUC n = (sq_len a + n) + 1" { rewrite [sq_suc_plus]; arith }
    have z "sq_at (sq_cat a b) (sq_len a + n) = sq_at b n"
      { rewrite [sq_at_cat]; diffs; ifs; alike_num }
    rewrite [e]; rewrite [sq_suc_plus]; rewrite [spec_scan_next, spec_responses_next]
    rewrite [z, sq_cat_push]; simp [] }
qed

theorem wire_two: !a b o p h t u x v w y.
  pel_main_ensures a o h t u x /\ pel_main_ensures b p u v w y ==>
  x + y = sq_len (sq_cat a b) /\
  w = spec_scan h (sq_cat a b) (x + y) /\
  sq_cat (sq_sub t 0 x) (sq_sub v 0 y) = spec_responses h (sq_cat a b) (x + y)
proof
  unfold [pel_main_ensures_def]; intro
  rewrite [h3, h7]
  use wire_cat "sq_len b" "a" "b" "h"
  simp []
qed

primrec public_read:
  (public_read Quiet = SNil) /\
  (!n (b:num -> num) t. public_read (Got n b t) = sq_cat (public_read t) (sq_of n b)) /\
  (!k (y:num -> num) t. public_read (Put k y t) = public_read t) /\
  (!c t. public_read (Exit c t) = public_read t) /\
  (!k n (y:num -> num) t. public_read (Sys k n y t) = public_read t);

primrec public_sent:
  (public_sent Quiet = SNil) /\
  (!n (b:num -> num) t. public_sent (Got n b t) = public_sent t) /\
  (!k (y:num -> num) t. public_sent (Put k y t) = sq_cat (public_sent t) (sq_of k y)) /\
  (!c t. public_sent (Exit c t) = public_sent t) /\
  (!k n (y:num -> num) t. public_sent (Sys k n y t) = public_sent t);

define public_zero = \(s:num -> num). (!i. i < 1048576 ==> s i = 0);
define public_initial = sq_of 1048576 (\i. 0);
define public_state a = spec_scan public_initial a (sq_len a);
define public_reply a = spec_responses public_initial a (sq_len a);
define public_turn = \a b (s:num -> num) k (y:num -> num) (d:num -> num).
  ?o s0 u u2. (!i. i < 1048576 ==> s i = s0 i) /\ (!i. i < 1048576 ==> y i = u i) /\
    (!i. i < 1048576 ==> d i = u2 i) /\ program_ensures a b 1048576 o 1048576 s0 u u2 k;

theorem wire_turn: !n b s k y d. public_turn n b s k y d ==>
  k = n /\ sq_of 1048576 d = spec_scan (sq_of 1048576 s) (sq_of n b) n /\
  sq_of k y = spec_responses (sq_of 1048576 s) (sq_of n b) n
proof
  unfold [public_turn_def, program_ensures_def, pel_main_ensures_def]; intro
  have start "sq_of 1048576 s = sq_of 1048576 s0" { apply sq_of_cong; assumption }
  have end "sq_of 1048576 d = t2" { apply sq_of_eq { assumption } { intro
    have e "d i = (u2:num -> num) i" { apply h3; assumption }
    rewrite [e]; apply h7; assumption } }
  have val "k = n" { unfold_at h9 [sq_len_of]; assumption }
  have sent "sq_of k y = sq_sub t 0 k"
    { apply sq_of_eq { rewrite [sq_len_sub]; diffs; arith }
      { intro
        have e "y i = (u:num -> num) i" { apply h2; arith }
        have f "u i = sq_at t i" { apply h5; arith }
        rewrite [e, f, sq_at_sub]; diffs; ifs; { alike_num | simp [] } } }
  rewrite [start, sent, end]; rewrite [h10, h11]; rewrite [val]; simp []
qed

define public_pending t n b s j y =
  ?a. public_read t = sq_cat a (sq_of n b) /\ public_sent t = sq_cat (public_reply a) (sq_of j y) /\
      sq_of 1048576 s = public_state a;
define public_done t s =
  public_sent t = public_reply (public_read t) /\ sq_of 1048576 s = public_state (public_read t);

theorem wire_done: !t n b s j y d.
  public_pending t n b s j y /\ public_turn n b s j y d ==> public_done t d
proof
  intro; use wire_turn "n" "b" "s" "j" "y" "d"
  unfold_at h1 [public_pending_def, public_state_def, public_reply_def]
  use wire_cat "sq_len (sq_of n b)" "a" "sq_of n b" "public_initial"
  unfold [public_done_def, public_reply_def, public_state_def]
  rewrite [h1, h6]; rewrite [sq_len_cat]; rewrite [h8, h9]
  rewrite [h4, h5]; simp [sq_len_of]
qed

theorem wire_start: !t s. t = Quiet /\ public_zero s ==> public_done t s
proof
  intro
  have z "sq_of 1048576 s = public_initial"
    { unfold_at h2 [public_zero_def]; unfold [public_initial_def]; apply sq_of_cong; assumption }
  unfold [public_done_def, public_reply_def, public_state_def]
  rewrite [h1, z]; simp [public_read_def, public_sent_def]
qed

theorem wire_more: !j m k (x:num -> num) (y:num -> num).
  j = m + k /\ (!i. i < k ==> y (m + i) = x i) ==>
  sq_of j y = sq_cat (sq_of m y) (sq_of k x)
proof
  intro; apply sq_ext
  { simp [h1] }
  { intro; unfold_at h3 [sq_len_of]
    rewrite [sq_at_of_if, sq_at_cat, sq_len_of, sq_at_of_if]
    cases "i < m"
    { ifs; simp [] }
    { have e "i = m + DIFF i m" { apply diff_spec; arith }
      have lt "DIFF i m < k" { arith }
      have same "y i = x (DIFF i m)" { have r "y (m + DIFF i m) = x (DIFF i m)" { apply h2; assumption }; have s "y i = y (m + DIFF i m)" { alike_num }; rewrite [s, r] }
      ifs; simp [] } }
qed

theorem wire_assoc: !a b c. sq_cat (sq_cat a b) c = sq_cat a (sq_cat b c)
proof
  intro; apply sq_ext
  { rewrite [sq_len_cat]; arith }
  { intro; rewrite [sq_at_cat, sq_len_cat]
    cases "i < sq_len a"
    { ifs; simp [] }
    { cases "i < sq_len a + sq_len b"
      { diffs; ifs; simp [] }
      { diffs; ifs; { simp [] | alike_num } } } }
qed

theorem wire_chat: !t n b s j y. chat t public_turn public_zero n b s j y ==> public_pending t n b s j y
proof
  apply trace_induct
  { intro; unfold_at h1 [chat_def]; absurd }
  { intro; unfold_at h2 [chat_def]
    have prior "public_done x2 s"
    { have d "x2 = Quiet /\ public_zero s \/ (?n1 b1 s1 k1 y1. chat x2 public_turn public_zero n1 b1 s1 k1 y1 /\ public_turn n1 b1 s1 k1 y1 s)"
        { assumption }
      cases d
      { apply wire_start >> assumption }
      { apply wire_done "x2" "n1" "b1" "s1" "k1" "y1" "s"
        { apply h1; assumption } { assumption } } }
    have v "sq_of n b = sq_of x0 x1"
      { have e "n = x0" { assumption }; rewrite [e]; apply sq_of_cong; assumption }
    have z "j = 0" { assumption }
    unfold_at prior [public_done_def]
    unfold [public_pending_def]; exists "public_read x2"
    rewrite [public_read_def, public_sent_def, v, z, sq_of_zero, sq_cat_nil]; conjs >> { assumption | simp [] } }
  { intro; unfold_at h2 [chat_def]
    have prior "public_pending x2 n b s m y" { apply h1; assumption }
    have v "sq_of j y = sq_cat (sq_of m y) (sq_of x0 x1)" { apply wire_more >> assumption }
    unfold_at prior [public_pending_def]
    unfold [public_pending_def]; exists "a"; rewrite [public_read_def, public_sent_def, v]
    rewrite [h6, wire_assoc]; conjs >> { assumption | simp [] } }
  { intro; unfold_at h2 [chat_def]; absurd }
  { intro; unfold_at h2 [chat_def]; absurd }
qed

theorem wire_calm: !t s. calm public_turn public_zero t s ==> public_done t s
proof
  intro; unfold_at h1 [calm_def]; cases h1
  { apply wire_start >> assumption }
  { apply wire_done "t" "n" "b" "s1" "k" "y" "s" { apply wire_chat; assumption } { assumption } }
qed

theorem wire_fair_open: !t. fair public_turn public_zero t ==> ~ended t
proof
  intro; unfold_at h1 [fair_def]; cases h1
  { have e "t = Quiet" { assumption }; unfold_at h2 [e, ended_def]; absurd }
  { have f "~closed t" { apply chat_open "t" "public_turn" "public_zero" "n" "b" "s" "j" "y"; assumption }
    have cl "closed t" { apply ended_closed; assumption }; absurd }
qed

define public_prefix t = (?rest. public_reply (public_read t) = sq_cat (public_sent t) rest);

theorem wire_before: !t n b s j y.
  public_pending t n b s j y /\
  (0 < j ==> ?k d. j <= k /\ public_turn n b s k y d) ==>
  public_prefix t
proof
  intro; unfold_at h1 [public_pending_def]
  have join "public_reply (public_read t) = sq_cat (public_reply a) (spec_responses (public_state a) (sq_of n b) n)"
    { unfold [public_reply_def, public_state_def]
      use wire_cat "n" "a" "sq_of n b" "public_initial"
      rewrite [h1]; rewrite [sq_len_cat, sq_len_of]; assumption }
  unfold [public_prefix_def]
  cases "j = 0"
  { exists "spec_responses (public_state a) (sq_of n b) n"
    have z "j = 0" { assumption }
    rewrite [join, h3]; rewrite [z, sq_of_zero, sq_cat_nil] }
  { obtain "?k d. j <= k /\ public_turn n b s k y d" { apply h2; arith }
    use wire_turn "n" "b" "s" "k" "y" "d"
    have splitout "sq_of k y = sq_cat (sq_of j y) (sq_of (DIFF k j) (\i. y (j + i)))"
      { apply wire_more >> { diffs; arith | { intro; simp [] } } }
    have sent "spec_responses (public_state a) (sq_of n b) n = sq_of k y"
      { rewrite [h10, h4] }
    exists "sq_of (DIFF k j) (\i. y (j + i))"
    rewrite [join, h3]; rewrite [sent, splitout, wire_assoc] }
qed

theorem wire_partial: !t. fair public_turn public_zero t ==> public_prefix t
proof
  intro; unfold_at h1 [fair_def]; cases h1
  { have z "t = Quiet" { assumption }
    unfold [public_prefix_def, public_reply_def]; exists "SNil"
    simp [z, public_read_def, public_sent_def] }
  { apply wire_before "t" "n" "b" "s" "j" "y" { apply wire_chat; assumption } { assumption } }
qed

theorem wire_result: !t. kept_state public_turn public_zero t ==>
  public_prefix t /\ (ended t ==> public_sent t = public_reply (public_read t))
proof
  intro1; take "kept"; unfold_at kept [kept_state_def]; cases h1
  { split { apply wire_partial; assumption }
    { intro; have e "~ended t" { apply wire_fair_open; assumption }; absurd } }
  { have e "t = Exit c t0" { assumption }
    split
    { have part "public_prefix t0" { apply wire_partial; assumption }
      unfold_at part [public_prefix_def]
      unfold [public_prefix_def]; exists "rest"
      rewrite [e, public_read_def, public_sent_def]; assumption }
    { intro; have last "ended t" { assumption }
      unfold_at last [e, ended_def]
      have good "c = 0 ==> (?x t1 s. t0 = Got 0 x t1 /\ calm public_turn public_zero t1 s)" { assumption }
      use good
      have eof "t0 = Got 0 x t1" { assumption }
      use wire_calm "t1" "s"
      have done "public_done t1 s" { assumption }
      unfold_at done [public_done_def]
      rewrite [e, eof, public_read_def, public_sent_def, sq_of_zero, sq_cat_nil]; assumption } }
qed
