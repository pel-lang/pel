
define public_closed h = 260 <= sq_len h /\ sq_at h 0 = 0;
define public_kind h t = spec_opened t /\ sq_at t 0 = sq_at h 0;
define public_data h = sq_sub h 5 (5 + sq_at h 2);
define public_wire h = sq_sub h 4 (5 + sq_at h 4);
define public_prefix q n = sq_sub q 0 n;
define public_rest q n = sq_sub q n (sq_len q);
define public_pending h = public_rest (public_wire h) (sq_at h 3);

theorem stream_length: !s a n. sq_len (sq_sub s a (a + n)) = n
proof intro; rewrite [sq_len_sub]; diffs; arith qed

theorem stream_nth: !s a n i. i < n ==> sq_at (sq_sub s a (a + n)) i = sq_at s (a + i)
proof intro; rewrite [sq_at_sub]; diffs; ifs; simp [] qed

theorem stream_data_length: !h. sq_len (public_data h) = sq_at h 2
proof intro; unfold [public_data_def]; rewrite [stream_length] qed

theorem stream_wire_length: !h. sq_len (public_wire h) = sq_at h 4 + 1
proof intro; unfold [public_wire_def]; rewrite [sq_len_sub]; diffs; arith qed

theorem stream_wire_0: !h. sq_at h 2 = sq_at h 4 ==> sq_at (public_wire h) 0 = sq_len (public_data h)
proof
  intro; rewrite [stream_data_length]; unfold [public_wire_def]; rewrite [sq_at_sub]; diffs
  ifs; simp []
qed

theorem stream_take: !q n. sq_len (public_prefix q n) = n
proof unfold [public_prefix_def]; intro; rewrite [sq_len_sub]; diffs; arith qed

theorem stream_drop: !q n. n <= sq_len q ==> sq_len (public_rest q n) + n = sq_len q
proof unfold [public_rest_def]; intro; rewrite [sq_len_sub]; diffs; arith qed

theorem stream_cut: !q n. n <= sq_len q ==> sq_cat (public_prefix q n) (public_rest q n) = q
proof
  intro; use stream_drop "q" "n"; apply sq_ext
  { rewrite [sq_len_cat, stream_take]; arith }
  { intro; rewrite [sq_at_cat, stream_take]
    cases "i < n"
    { ifs; unfold [public_prefix_def]; rewrite [sq_at_sub]; diffs; ifs; { simp [] | alike_num } }
    { have l "i < sq_len q" { have c "i < sq_len (sq_cat (public_prefix q n) (public_rest q n))" { assumption }; unfold_at c [sq_len_cat, stream_take]; arith }
      ifs; unfold [public_rest_def]; rewrite [sq_at_sub]; diffs; ifs; { simp [] | alike_num } } }
qed

theorem stream_assoc: !a b c. sq_cat (sq_cat a b) c = sq_cat a (sq_cat b c)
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

theorem stream_wire: !h. sq_at h 2 = sq_at h 4 ==>
  public_wire h = SCons (sq_len (public_data h)) (public_data h)
proof
  intro; apply sq_ext
  { rewrite [sq_len_def, stream_data_length, stream_wire_length]; arith }
  { intro; rewrite [sq_at_def]
    cases "i = 0"
    { have e "i = 0" { assumption }; rewrite [e]; simp [stream_wire_0] }
    { have l "i < sq_at h 4 + 1" { unfold_at h2 [stream_wire_length]; assumption }
      ifs; unfold [public_data_def, public_wire_def]; rewrite [sq_at_sub]; diffs; ifs; alike_num } }
qed

theorem stream_unchanged: !h t. (!i. 4 <= i ==> sq_at t i = sq_at h i) ==> public_wire t = public_wire h
proof
  intro
  have n "sq_at t 4 = sq_at h 4" { apply h1; arith }
  unfold [public_wire_def]; rewrite [n]; apply sq_sub_cong >> { arith | { intro; apply h1; assumption } }
qed

theorem stream_rest_twice: !q n m. n + m <= sq_len q ==>
  public_rest (public_rest q n) m = public_rest q (n + m)
proof
  intro
  have a "n <= sq_len q" { arith }; use stream_drop "q" "n"
  have b "m <= sq_len (public_rest q n)" { arith }; use stream_drop "public_rest q n" "m"; use stream_drop "q" "n + m"
  apply sq_ext { arith }
  { intro; unfold [public_rest_def]; rewrite [sq_at_sub, sq_len_sub]; diffs; ifs; alike_num }
qed

theorem stream_full: !q n. sq_len q = n ==> public_prefix q n = q
proof intro; unfold [public_prefix_def]; have e "n = sq_len q" { arith }; rewrite [e, sq_sub_all] qed

theorem stream_pending_size: !h. spec_sending h ==>
  sq_len (public_pending h) + sq_at h 3 = sq_at h 4 + 1
proof
  unfold [spec_sending_def, public_pending_def]; intro
  have p "sq_at h 3 <= sq_len (public_wire h)" { rewrite [stream_wire_length]; arith }
  use stream_drop "public_wire h" "sq_at h 3"; unfold_at h5 [stream_wire_length]; assumption
qed
