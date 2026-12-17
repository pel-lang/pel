define vimm8 (lo:num) hi = \(i:num). MOD (lo + 32 * hi) 256;

define vadd8 (x:num -> num) y = \i. MOD (x i + y i) 256;

define vge8 (x:num -> num) y = \i. if MOD (y i) 256 <= MOD (x i) 256 then 255 else 0;

define vst8 (f:num -> num) = \i. MOD (f i) 256;

theorem cs_vimm8: !p1 f p d n m r z c A Q. f p = Vimm8 d n m ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (vimm8 n m)) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vimm8 d n m" "r" "z" "c" "A" "p1" "setv r d (vimm8 n m)" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | { intro; exists "h" "nf" "vf"; simp [go_def, vimm8_def, h2] } }
qed

theorem cs_vadd8: !p1 f p d n m r z c A Q. f p = Vadd8 d n m ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (vadd8 (lane_read r n) (lane_read r m))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vadd8 d n m" "r" "z" "c" "A" "p1" "setv r d (vadd8 (lane_read r n) (lane_read r m))" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"
      have eq "setv r d (\i. MOD (lanes r n i + lanes r m i) 256) = setv r d (vadd8 (lane_read r n) (lane_read r m))" {
        apply setv_same; intro; simp [vadd8_def, lane_read_def, lane_clip_def] }
      rewrite [go_def, eq, h2]; conjs >> { assumption | { intro; simp } } } }
qed

theorem cs_vge8: !p1 f p d n m r z c A Q. f p = Vge8 d n m ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (vge8 (lane_read r n) (lane_read r m))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vge8 d n m" "r" "z" "c" "A" "p1" "setv r d (vge8 (lane_read r n) (lane_read r m))" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"
      have eq "setv r d (\i. if MOD (lanes r m i) 256 <= MOD (lanes r n i) 256 then 255 else 0) = setv r d (vge8 (lane_read r n) (lane_read r m))" {
        apply setv_same; intro; simp [vge8_def, lane_read_def, lane_clip_def] }
      rewrite [go_def, eq, h2]; conjs >> { assumption | { intro; simp } } } }
qed

define vblock s i w = \j. if j < w then sq_at s (i + j) else 0;

theorem lane_load_part: !w xs k a n s i U V D E h R W.
  stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==>
  rwperm R W D E ==> i + w <= n ==> !j. j < w ==>
  WADD (a + i) j = a + (i + j) /\ R (WADD (a + i) j) /\ h (WADD (a + i) j) = sq_at s (i + j)
proof
  intro
  have rd "a + n < WORD /\ (D (a + (i + j)) \/ E (a + (i + j))) /\ h (a + (i + j)) = sq_at s (i + j)" {
    apply stars_rd "xs" "k" "a" "n" "s" "i + j" "U" "V" "D" "E" "h" >> { assumption | arith } }
  cases rd
  have ad "WADD (a + i) j = a + (i + j)" { apply wadd_small >> arith }
  rewrite [ad]; conjs >> { simp | assumption | { apply perm_read "R" "W" "D" "E" >> assumption } }
qed

theorem cs_vload_part: !w k a n s i p1 f p t b x r z c xs U V Q. f p = Vector (Vldr w t b x) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + w <= n ==> 0 < w ==>
  tri f (cst p1 (setv r t (vblock s i w)) z c (stars xs U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go "f" "p" "Vector (Vldr w t b x)" "r" "z" "c" "stars xs U V" "p1" "setv r t (vblock s i w)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" {
      apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases rd; arith } } }
    have rr "!j. j < w ==> WADD (a + i) j = a + (i + j) /\ R (WADD (a + i) j) /\ h (WADD (a + i) j) = sq_at s (i + j)" {
      apply lane_load_part "w" "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" "R" "W" >> assumption }
    have ok "(!j. j < w ==> R (WADD (a + i) j)) <=> T" {
      split >> intro { simp } { note e rr "j"; cases e; assumption } }
    have same "setv r t (\j. if j < w then h (WADD (a + i) j) else 0) = setv r t (vblock s i w)" {
      apply setv_same; intro
      cases "i' < w"
      { have tru "i' < w <=> T" { simp }; note e rr "i'"; cases e; rewrite [vblock_def, tru, cond_true]; assumption }
      { simp [vblock_def] } }
    exists "h" "nf" "vf"
    rewrite [go_def, vgo_def, ad, ok, cond_true, same, h2]
    conjs >> { assumption | { intro; simp } } } }
qed

theorem cs_vstore: !w k a n s i ys p1 f p t b x r z c xs U V Q. f p = Vstore w t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + w <= n ==> 0 < w ==> w <= 16 ==>
  pset xs k (Mu a n (sq_splice s i w (vst8 (lane_read r t)))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Mu a n (sq_splice s i w (vst8 (lane_read r t)))) = ys" { assumption }
  apply cst_go "f" "p" "Vstore w t b x" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >>
    { assumption | { simp [tame_def] } | {
      intro
      have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i"
        { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith | { left; assumption } } }
      have auth "!q. a + i <= q /\ q < a + i + w ==> D q"
        { apply block_permitted "xs" "k" "a" "n" "s" "i" "w" "U" "V" "D" "E" "h" >> assumption }
      have ok "(a + i + w < WORD /\ (!q. a + i <= q /\ q < a + i + w ==> W q)) <=> T"
        { split { intro; simp } { intro; split { cases rd; arith } {
          intro; apply perm_write "R" "W" "D" "E" >> { assumption | { apply auth >> assumption } } } } }
      have wr "stars (pset xs k (Mu a n (sq_splice s i w (vst8 (lane_read r t))))) U V D E (splice h (a + i) w (vst8 (lane_read r t)))"
        { apply stars_splice >> assumption }
      have eq "splice h (a + i) w (\j. MOD (lanes r t j) 256) = splice h (a + i) w (vst8 (lane_read r t))" {
        apply ext_eq; intro
        cases "a + i <= x' /\ x' < a + i + w"
        { have e "DIFF x' (a + i) < 16" { note dx diff_spec "x'" "a + i"; arith }
          simp [splice_in, vst8_def, lane_read_def, lane_clip_def] }
        { simp [splice_out] } }
      unfold_at wr [ey]
      exists "splice h (a + i) w (vst8 (lane_read r t))" "nf" "vf"
      rewrite [go_def, h4, ok, cond_true, eq, h2]
      conjs >> { assumption | simp | { intro; apply splice_out; intro; have yes "D q" { apply auth >> assumption }; absurd } } } }
qed

theorem lane_mod: !x. MOD x 256 < 256
proof intro; have p "0 < 256" { simp }; note t div_mod "x" "256"; arith qed

theorem lane_small: !x. x < 256 ==> MOD x 256 = x
proof intro; apply arith_mod "x" "256" "0" >> arith qed

theorem lane_twice: !x. MOD (MOD x 256) 256 = MOD x 256
proof intro; apply lane_small; apply lane_mod qed

define lane_adjust x start width shift =
  MOD (x + (if MOD (x + MOD start 256) 256 <= MOD width 256 then MOD shift 256 else 0)) 256;

theorem lane_mask: !x n. MIN (MOD x 256) (if n then 255 else 0) = (if n then MOD x 256 else 0)
proof
  intro
  have a "MOD x 256 <= 255" { note v lane_mod "x"; arith }
  cases "n:bool"
  { simp [MIN_def] }
  { simp [MIN_def]; cases "MOD x 256 <= 0" >> { simp; arith | simp } }
qed

theorem lane_adjusted: !w s i t j a b c d e f. w <= 16 ==>
  sq_at (sq_splice t i w
    (vst8 (lane_clip (vadd8 (lane_clip (vblock s i w))
      (lane_clip (lane_and (lane_clip (vimm8 e f))
        (lane_clip (vge8 (lane_clip (vimm8 c d))
          (lane_clip (vadd8 (lane_clip (vblock s i w)) (lane_clip (vimm8 a b)))))))))))) j =
   (if i <= j /\ j < i + w /\ j < sq_len t
    then lane_adjust (sq_at s j) (a + 32 * b) (c + 32 * d) (e + 32 * f)
    else sq_at t j)
proof
  intro
  cases "j < sq_len t"
  { cases "i <= j /\ j < i + w"
    { have eq "i + DIFF j i = j" { note tr diff_spec "j" "i"; arith }
      have lt "DIFF j i < w" { arith }
      have lb "DIFF j i < 16" { arith }
      simp [sq_splice_def, splice_in, vst8_def, lane_clip_def, vadd8_def, vblock_def, vimm8_def, lane_and_def, vge8_def, lane_twice, lane_mask, lane_adjust_def] }
    { simp [sq_splice_def, splice_out] } }
  { have e "sq_at t j = 0" { apply sq_at_out; arith }
    simp [sq_splice_def, e] }
qed

theorem lane_interval: !x lo hi start width.
  x < 256 ==> lo <= hi ==> hi < 256 ==> width + lo = hi ==>
  (lo + start = 256 \/ lo = 0 /\ start = 0) ==>
  (MOD (x + MOD start 256) 256 <= MOD width 256 <=> lo <= x /\ x <= hi)
proof
  intro
  have w "MOD width 256 = width" { apply lane_small; arith }
  rewrite [w]
  cases "lo = 0"
  { have a "MOD start 256 = 0"
      { cases h5 { apply arith_mod "start" "256" "1" >> arith } { apply arith_mod "start" "256" "0" >> arith } }
    have b "MOD (x + 0) 256 = x" { apply arith_mod "x + 0" "256" "0" >> arith }
    rewrite [a, b]; split { intro; split >> arith } { intro; arith } }
  { have base "lo + start = 256" { cases h5 { assumption } { absurd } }
    have a "MOD start 256 = start" { apply lane_small; arith }
    rewrite [a]
    cases "x < lo"
    { have e "MOD (x + start) 256 = x + start" { apply lane_small; arith }
      rewrite [e]; split { intro; split >> arith } { intro; arith } }
    { have enough "lo <= x" { arith }
      note dt diff_spec "x" "lo"
      have e "MOD (x + start) 256 = DIFF x lo" { apply arith_mod "x + start" "256" "1" >> arith }
      rewrite [e]; split { intro; split >> arith } { intro; arith } } }
qed

theorem lane_shift: !x lo hi start width shift.
  x < 256 ==> lo <= hi ==> hi < 256 ==> width + lo = hi ==>
  (lo + start = 256 \/ lo = 0 /\ start = 0) ==> shift < 256 ==>
  lane_adjust x start width shift = (if lo <= x /\ x <= hi then MOD (x + shift) 256 else x)
proof
  intro
  have a "(MOD (x + MOD start 256) 256 <= MOD width 256 <=> lo <= x /\ x <= hi)"
    { apply lane_interval >> assumption }
  have b "MOD shift 256 = shift" { apply lane_small; assumption }
  have c "MOD (x + 0) 256 = x" { apply arith_mod "x + 0" "256" "0" >> arith }
  rewrite [lane_adjust_def, a, b]
  cases "lo <= x /\ x <= hi" >> simp [c, lane_small]
qed

theorem lane_sub: !lo hi d start width shift x.
  lo <= hi ==> hi < 256 ==> width + lo = hi ==>
  (lo + start = 256 \/ lo = 0 /\ start = 0) ==> shift < 256 ==> d + shift = 256 ==> d <= lo ==>
  x < 256 ==> lane_adjust x start width shift = (if lo <= x /\ x <= hi then DIFF x d else x)
proof
  intro
  note rule lane_shift "x" "lo" "hi" "start" "width" "shift"
  rewrite [rule]
  cases "lo <= x /\ x <= hi"
  { have enough "d <= x" { arith }
    note t diff_spec "x" "d"
    have e "MOD (x + shift) 256 = DIFF x d" { apply arith_mod "x + shift" "256" "1" >> arith }
    simp [e] }
  { simp }
qed

theorem lane_add: !lo hi start width shift x.
  lo <= hi ==> hi < 256 ==> width + lo = hi ==>
  (lo + start = 256 \/ lo = 0 /\ start = 0) ==> hi + shift < 256 ==>
  x < 256 ==> lane_adjust x start width shift = (if lo <= x /\ x <= hi then x + shift else x)
proof
  intro
  have b "shift < 256" { arith }
  note rule lane_shift "x" "lo" "hi" "start" "width" "shift"
  rewrite [rule]
  cases "lo <= x /\ x <= hi"
  { have e "MOD (x + shift) 256 = x + shift" { apply lane_small; arith }
    simp [e] }
  { simp }
qed

theorem lane_preserved [simp]: !r x v n. x < 64 ==> lane_read (UPDATE r x v) n = lane_read r n
proof
  intro
  apply ext_eq; intro
  have a "~(64 + 16 * n + x' = x)" { arith }
  simp [lane_read_def, lane_clip_def, lanes_def, slice_def, UPDATE_def, a]
qed

define vdup8 (x:num) = \(i:num). MOD x 256;

theorem cs_vdup8: !p1 f p d n r z c A Q. f p = Vdup8 d n ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (vdup8 (r n))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vdup8 d n" "r" "z" "c" "A" "p1" "setv r d (vdup8 (r n))" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | { intro; exists "h" "nf" "vf"; simp [go_def, vdup8_def, h2] } }
qed

theorem lane_capped: !w s i t j cap. w <= 16 ==>
  sq_at (sq_splice t i w
    (vst8 (lane_clip (lane_and (lane_clip (vblock s i w)) (lane_clip (vdup8 cap)))))) j =
   (if i <= j /\ j < i + w /\ j < sq_len t
    then MOD (MIN (sq_at s j) (MOD cap 256)) 256
    else sq_at t j)
proof
  intro
  cases "j < sq_len t"
  { cases "i <= j /\ j < i + w"
    { have eq "i + DIFF j i = j" { note tr diff_spec "j" "i"; arith }
      have lt "DIFF j i < w" { arith }
      have lb "DIFF j i < 16" { arith }
      simp [sq_splice_def, splice_in, vst8_def, lane_clip_def, vblock_def, vdup8_def, lane_and_def] }
    { simp [sq_splice_def, splice_out] } }
  { have e "sq_at t j = 0" { apply sq_at_out; arith }; simp [sq_splice_def, e] }
qed

theorem lane_cap: !x cap. x < 256 ==> cap < 256 ==>
  MOD (MIN x (MOD cap 256)) 256 = (if x <= cap then x else cap)
proof intro; cases "x <= cap" >> { simp [lane_small, MIN_def] } qed

theorem vdup8_after_update [simp]: !r n v m. ~(n = m) ==> vdup8 (UPDATE r n v m) = vdup8 (r m)
proof intro; have d "~(m = n)" { arith }; simp [UPDATE_def] qed


define lane_replace x key delta =
  MOD (x + (if x = MOD key 256 then MOD delta 256 else 0)) 256;

theorem lane_match: !x key delta. x < 256 ==> key < 256 ==> delta < 256 ==>
  lane_replace x key delta = (if x = key then MOD (key + delta) 256 else x)
proof
  intro; cases "x = key" >> { simp [lane_replace_def, lane_small] }
qed

theorem lane_masked: !w s i t j a b c d. w <= 16 ==>
  sq_at (sq_splice t i w (vst8 (lane_clip (vadd8 (lane_clip (vblock s i w)) (lane_clip (lane_and (lane_clip (vimm8 c d)) (lane_clip (vequal (lane_clip (vblock s i w)) (lane_clip (vimm8 a b)))))))))) j =
   (if i <= j /\ j < i + w /\ j < sq_len t
    then lane_replace (sq_at s j) (a + 32 * b) (c + 32 * d)
    else sq_at t j)
proof
  intro
  cases "j < sq_len t"
  { cases "i <= j /\ j < i + w"
    { have eq "i + DIFF j i = j" { note tr diff_spec "j" "i"; arith }
      have lt "DIFF j i < w" { arith }
      have lb "DIFF j i < 16" { arith }
      simp [sq_splice_def, splice_in, vst8_def, lane_clip_def, vadd8_def, vblock_def, vimm8_def, lane_and_def, vequal_def, lane_twice, lane_mask, lane_replace_def] }
    { simp [sq_splice_def, splice_out] } }
  { have e "sq_at t j = 0" { apply sq_at_out; arith }
    simp [sq_splice_def, e] }
qed

theorem lane_full: !w s i t j a b. w <= 16 ==>
  sq_at (sq_splice t i w (vst8 (lane_clip (vadd8 (lane_clip (vblock s i w)) (lane_clip (vequal (lane_clip (vblock s i w)) (lane_clip (vimm8 a b)))))))) j =
   (if i <= j /\ j < i + w /\ j < sq_len t
    then lane_replace (sq_at s j) (a + 32 * b) 255
    else sq_at t j)
proof
  intro
  cases "j < sq_len t"
  { cases "i <= j /\ j < i + w"
    { have eq "i + DIFF j i = j" { note tr diff_spec "j" "i"; arith }
      have lt "DIFF j i < w" { arith }
      have lb "DIFF j i < 16" { arith }
      simp [sq_splice_def, splice_in, vst8_def, lane_clip_def, vadd8_def, vblock_def, vimm8_def, lane_and_def, vequal_def, lane_twice, lane_mask, lane_replace_def] }
    { simp [sq_splice_def, splice_out] } }
  { have e "sq_at t j = 0" { apply sq_at_out; arith }
    simp [sq_splice_def, e] }
qed
