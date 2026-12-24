theorem flag_set: !p x. ((if p then x else 0) = 1) <=> p /\ x = 1
proof intro; cases "p" >> simp qed

theorem flag_clear: !x. x < 2 ==> ~(x = 1) ==> x = 0
proof intro; arith [arith_zero_le] qed

theorem conditional_flag: !p x. x < 2 ==> (if p then x else 0) < 2
proof intro; cases "p" >> simp qed

theorem read_number: !n h a. 0 < n ==> load n h a = h a + 256 * load (DIFF n 1) h (a + 1)
proof
  intro
  have step "!k m. k = SUC m ==> load k h a = h a + 256 * load m h (a + 1)" { intro; rewrite [h2, load_def] }
  apply step; rewrite [arith_suc_add]; diffs; arith
qed

theorem read_bound: !base count i n h cap.
  ordinary base count h ==> i + n <= count ==> octet_limit n = cap ==>
  load n h (base + i) < cap
proof
  intro
  have part "ordinary (base + i) n h" { apply ordinary_view "base" "count" >> assumption }
  have bound "load n h (base + i) < octet_limit n"
  { apply packed_bound; unfold_at part [ordinary_def]; assumption }
  unfold_at bound [h3]; assumption
qed

theorem pow2_three: pow2 3 = 8
proof simp [pow2_num] qed

theorem wide_access: !sz kind t n m R W r z c p h nf vf.
  ago (Ldsr sz kind t n m 3 0) R W r z c p h nf vf =
    amem (pow2 sz) kind t n (WADD (r n) (MOD (if m = 31 then 0 else r m) WORD)) r r R W z c p h nf vf
proof
  intro
  have once "!x. MOD (MOD x WORD) WORD = MOD x WORD"
  { intro; apply within_word; use div_mod "x" "WORD" { unfold [WORD_def]; arith }; assumption }
  have wide "pow2 64 = WORD" { rewrite [pow2_64, WORD_def] }
  have fixed "0 * sz = 0" { arith }
  have one "!x. x * 1 = x" { intro; arith }
  simp [ago_def, aget_def, alim_def, aext_def, pow2_three, wide, fixed, one, once]
qed

theorem near_access: !sz kind t n off R W r z c p h nf vf.
  ago (Ldst sz kind t n 0 off) R W r z c p h nf vf = amem (pow2 sz) kind t n (WADD (r n) off) r r R W z c p h nf vf
proof intro; simp [ago_def, aaddr_def, awb_def] qed

theorem scaled_access: !sz kind t n m R W r z c p h nf vf.
  ago (Ldsr sz kind t n m 3 1) R W r z c p h nf vf =
    amem (pow2 sz) kind t n (WADD (r n) (MOD (MOD (if m = 31 then 0 else r m) WORD * pow2 sz) WORD)) r r R W z c p h nf vf
proof
  intro
  have once "!x. MOD (MOD x WORD) WORD = MOD x WORD"
  { intro; apply within_word; use div_mod "x" "WORD" { unfold [WORD_def]; arith }; assumption }
  have wide "pow2 64 = WORD" { rewrite [pow2_64, WORD_def] }
  have single "1 * sz = sz" { arith }
  simp [ago_def, aget_def, alim_def, aext_def, pow2_three, wide, single, once]
qed

theorem both_true: !a b. a ==> b ==> (a /\ b) = T
proof intro; simp qed

theorem access_ok: !(R:num -> bool) r n a k.
  ~(n = 31) ==> a + k <= WORD ==> (!j. j < k ==> R (a + j)) ==> aok R r n a k = T
proof intro; unfold [aok_def]; apply both_true >> { assumption | { left; assumption } } qed

theorem match_last: !h a b (yes:'a) no.
  (if h a = b then yes else no) = (if load 1 h a = b then yes else no)
proof
  intro
  have first "!m n. m = SUC n ==> load m h a = h a + 256 * load n h (a + 1)" { intro; rewrite [h1, load_def] }
  have one "load 1 h a = h a + 256 * load 0 h (a + 1)" { apply first; arith }
  have get "load 1 h a = h a" { rewrite [one, load_def]; simp }
  rewrite [get]
qed

theorem match_more: !h a b width n next high whole (yes:'a) no.
  width = SUC n ==> next = a + 1 ==> b < 256 ==> h a < 256 ==>
  whole = b + 256 * high ==>
  (if h a = b then if load n h next = high then yes else no else no) =
  (if load width h a = whole then yes else no)
proof
  intro
  have unfold_word "load width h a = h a + 256 * load n h next" { rewrite [h1, h2, load_def] }
  cases "load n h next < high"
  { have different "~(load width h a = whole)" { arith }
    have high_diff "~(load n h next = high)" { arith }; rewrite [different, high_diff, select_no, cond_same] }
  cases "high < load n h next"
  { have different "~(load width h a = whole)" { arith }
    have high_diff "~(load n h next = high)" { arith }; rewrite [different, high_diff, select_no, cond_same] }
  have same "load n h next = high" { arith }
  cases "h a = b"
  { have match "load width h a = whole" { arith }
    have equal "(h a = b) <=> T" { simp }
    rewrite [equal, same, match, reflexive, select_yes] }
  { have different "~(load width h a = whole)" { arith }
    have unequal "~(h a = b)" { assumption }
    rewrite [unequal, different, select_no] }
qed
