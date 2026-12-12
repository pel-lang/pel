define public_bytes a = !i. i < sq_len a ==> sq_at a i < 256;
define public_encode a = spec_frames 0 a (sq_len a);
define public_decode a = spec_frames 1 a (sq_len a);

theorem delta_one: !p x d e. p < 256 /\ x < 256 /\ d + e = 1 ==>
  spec_remember p x d < 256 /\ spec_transform p x d < 256 /\
  spec_remember p (spec_transform p x d) e = spec_remember p x d /\
  spec_transform p (spec_transform p x d) e = x
proof
  intro
  have modes "(d = 0 /\ e = 1) \/ (d = 1 /\ e = 0)"
    { cases "d = 0" { left; split >> arith } { right; split >> arith } }
  cases modes >> cases "x < p" >> cases "p + x < 256" >> { simp [spec_remember_def, spec_transform_def, spec_difference_def, spec_integrate_def]
    conjs >> { arith | { diffs; arith } | { ifs >> { arith | { diffs; arith } } } } }
qed

theorem delta_len: !n d a. sq_len (spec_frames d a n) = n
proof
  apply num_induct
  { intro; simp [spec_frames_zero] }
  { intro; rewrite [sq_suc_plus, spec_frames_next, sq_len_push]; simp [] }
qed

theorem delta_at: !n d a i. i < n ==>
  sq_at (spec_frames d a n) i = spec_transform (spec_initial d a i) (sq_at a i) d
proof
  apply num_induct
  { intro; arith }
  { intro; rewrite [sq_suc_plus, spec_frames_next, sq_at_push, delta_len]
    cases "i < n" { simp []; apply h1; assumption }
      { have same "i = n" { unfold_at h2 [sq_suc_plus]; arith }
        have never "~n < n" { arith }; simp [same, never] } }
qed

theorem delta_prefix: !n a d e. n <= sq_len a /\ public_bytes a /\ d + e = 1 ==>
  spec_initial d a n < 256 /\
  spec_initial e (spec_frames d a (sq_len a)) n = spec_initial d a n /\
  spec_frames e (spec_frames d a (sq_len a)) n = sq_sub a 0 n
proof
  apply num_induct
  { intro; simp [sq_sub_def, sq_of_zero, spec_frames_zero, spec_initial_zero] }
  { intro
    have lt "n < sq_len a" { unfold_at h2 [sq_suc_plus]; arith }
    have le "n <= sq_len a" { arith }
    use h1 "a" "d" "e"
    have byte "sq_at a n < 256" { unfold_at h3 [public_bytes_def]; apply h3; assumption }
    use delta_one "spec_initial d a n" "sq_at a n" "d" "e"
    note last delta_at "sq_len a" "d" "a" "n"
    have zero "0 <= n" { arith }
    use sq_sub_snoc "a" "0" "n"
    rewrite [sq_suc_plus, spec_initial_next, spec_frames_next]
    simp [] }
qed

theorem delta_both: !a. public_bytes a ==>
  public_decode (public_encode a) = a /\ public_encode (public_decode a) = a
proof
  intro
  have n "sq_len a <= sq_len a" { arith }
  have f "0 + 1 = 1" { arith }; have b "1 + 0 = 1" { arith }
  use delta_prefix "sq_len a" "a" "0" "1"
  use delta_prefix "sq_len a" "a" "1" "0"
  unfold [public_decode_def, public_encode_def]
  rewrite [delta_len]
  simp [sq_sub_all]
qed

theorem delta_closed: !a d e. public_bytes a /\ d + e = 1 ==> public_bytes (spec_frames d a (sq_len a))
proof
  intro; unfold [public_bytes_def]; rewrite [delta_len]; intro
  have le "i <= sq_len a" { arith }
  use delta_prefix "i" "a" "d" "e"
  have byte "sq_at a i < 256" { unfold_at h1 [public_bytes_def]; apply h1; assumption }
  use delta_one "spec_initial d a i" "sq_at a i" "d" "e"
  use delta_at "sq_len a" "d" "a" "i"; simp []
qed

define public_lossless = !a. public_bytes a ==>
  public_bytes (public_encode a) /\ public_bytes (public_decode a) /\
  sq_len (public_encode a) = sq_len a /\ sq_len (public_decode a) = sq_len a /\
  public_decode (public_encode a) = a /\ public_encode (public_decode a) = a;

theorem delta_lossless: public_lossless
proof
  unfold [public_lossless_def]; intro; use delta_both "a"
  split { unfold [public_encode_def]; apply delta_closed "a" "0" "1" >> { assumption | arith } }
  split { unfold [public_decode_def]; apply delta_closed "a" "1" "0" >> { assumption | arith } }
  split { unfold [public_encode_def]; apply delta_len }
  split { unfold [public_decode_def]; apply delta_len }
  split >> assumption
qed

define public_mode d = (!h c. spec_reply h c = spec_transform (sq_at h 0) c d) /\
  (!h c. spec_advance h c = sq_put h 0 (spec_remember (sq_at h 0) c d));

theorem delta_scan: !n a d. public_mode d ==>
  sq_len (spec_scan public_initial a n) = 1048576 /\
  sq_at (spec_scan public_initial a n) 0 = spec_initial d a n /\
  spec_responses public_initial a n = spec_frames d a n
proof
  apply num_induct
  { intro; simp [public_initial_def, spec_initial_zero, spec_frames_zero, spec_scan_zero, spec_responses_zero] }
  { intro; use h1 "a" "d"; unfold_at h2 [public_mode_def]
    rewrite [sq_suc_plus, spec_scan_next, spec_initial_next, spec_responses_next, spec_frames_next]
    simp [sq_at_put_if] }
qed

theorem delta_result: !d t. public_mode d /\ kept_state public_turn public_zero t ==>
  public_lossless /\
  (?rest. spec_frames d (public_read t) (sq_len (public_read t)) = sq_cat (public_sent t) rest) /\
  (ended t ==> public_sent t = spec_frames d (public_read t) (sq_len (public_read t)))
proof
  intro; use wire_result "t"
  use delta_scan "sq_len (public_read t)" "public_read t" "d"
  have match "public_reply (public_read t) = spec_frames d (public_read t) (sq_len (public_read t))"
    { unfold [public_reply_def]; assumption }
  split { apply delta_lossless }
  have before "public_prefix t" { assumption }
  unfold_at before [public_prefix_def, match]
  split { exists "rest"; assumption }
  { intro; unfold_at h4 [match]; apply h4; assumption }
qed
