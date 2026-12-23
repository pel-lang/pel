theorem compare_word: !x k. x < WORD ==> k < 4096 ==>
  (MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0 <=> x = k) /\ (alim 1 <= asum 1 1 (MOD x (alim 1)) k T <=> k <= x)
proof
  intro
  have limit "alim 1 = WORD" { simp [alim_def] }
  have own "MOD x WORD = x" { apply within_word; assumption }
  have small "MOD k WORD = k" { apply within_word; simp [WORD_def]; arith }
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have flip "asum 1 1 (MOD x WORD) k T = x + DIFF WORD k"
  { unfold [asum_def, anot_def]; rewrite [limit, own, small, select_yes, select_no]; { arith | { diffs; arith } | { rewrite [big]; diffs; arith } } }
  rewrite [limit]; rewrite [flip]
  cases "k <= x"
  { have wrap "WSUB x k = DIFF x k" { apply checked_sub >> assumption }
    unfold_at wrap [WSUB_def]
    have wrap "MOD (x + DIFF WORD k) WORD = DIFF x k" { assumption }
    rewrite [wrap]; split >> split >> intro >> { arith | { diffs; arith } } }
  { have wrap "MOD (x + DIFF WORD k) WORD = x + DIFF WORD k" { apply within_word; { arith | { diffs; arith } } }
    rewrite [wrap]; split >> split >> intro >> { arith | { diffs; arith } } }
qed

theorem compare_small: !k n x q f R W r z c p h nf vf P.
  f p = Ext (AddI 1 1 1 31 n k) ==> r n = x ==> x < WORD ==> k < 4096 ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (x = k) (k <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0 <=> x = k) /\ (alim 1 <= asum 1 1 (MOD x (alim 1)) k T <=> k <= x)" { apply compare_word >> assumption }
  cases both
  have same "(MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0) = (x = k)" { assumption }
  have more "(alim 1 <= asum 1 1 (MOD x (alim 1)) k T) = (k <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have own "r n = x" { assumption }
  apply enter "Ext (AddI 1 1 1 31 n k)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, agetsp_def, own, same, more, pc]
  simp; assumption
qed

theorem empty_test: !n x q off f R W r z c p h nf vf P.
  f p = Cbz n off ==> r n = x ==> (if x = 0 then WADD p off else WADD p 4) = q ==>
  returns f R W (Mach r z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  apply enter "Cbz n off" { assumption }
  rewrite [go_def, h2, h3]; assumption
qed

theorem filled_test: !n x q off f R W r z c p h nf vf P.
  f p = Ext (Cbr 1 1 n off) ==> ~(n = 31) ==> r n = x ==> x < WORD ==> (if x = 0 then WADD p 4 else WADD p off) = q ==>
  returns f R W (Mach r z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have own "(n = 31) = F" { simp }
  have small "MOD x WORD = x" { apply within_word; assumption }
  have next "(if ~(x = 0) then WADD p off else WADD p 4) = q"
  { cases "x = 0"
    { have same "x = 0" { assumption }; unfold_at h5 [same]; rewrite [same]; simp_at h5; simp; assumption }
    { have other "(x = 0) = F" { simp }; unfold_at h5 [other]; rewrite [other]; simp_at h5; simp; assumption } }
  apply enter "Ext (Cbr 1 1 n off)" { assumption }
  rewrite [go_def, ago_def, aget_def, alim_def, own, select_no, h3]; simp [small, next]; assumption
qed

theorem word_top: !x. x < WORD ==> x <= 18446744073709551615
proof
  intro; unfold_at h1 [WORD_def]; arith
qed

theorem compare_joined: !im v k n x q f R W r z c p h nf vf P.
  f p = Ext (Ccmp 1 1 im n v 1 4) ==> (if im = 1 then v else MOD (if v = 31 then 0 else r v) WORD) = k ==>
  ~(n = 31) ==> r n = x ==> x < WORD ==> k < 4096 ==> WADD p 4 = q ==>
  (!e a b. returns f R W (Mach r (z \/ x = k) e q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0 <=> x = k) /\ (alim 1 <= asum 1 1 (MOD x (alim 1)) k T <=> k <= x)" { apply compare_word >> assumption }
  cases both
  have same "(MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0) = (x = k)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have own "r n = x" { assumption }
  have other "(if im = 1 then v else aget 1 r v) = k" { simp [aget_def, alim_def]; assumption }
  have low "(n = 31) = F" { simp }
  have wide "alim 1 = WORD" { simp [alim_def] }
  have here "aget 1 r n = MOD x (alim 1)" { rewrite [aget_def, low, own, select_no] }
  apply enter "Ext (Ccmp 1 1 im n v 1 4)" { assumption }
  cases "(z:bool)"
  { have yes "z = T" { simp }
    have bit "(afield 4 2 1 = 1) = T" { simp [afield_def, pow2_num] }
    rewrite [go_def, ago_def, aholds_def, yes, bit, pc]; simp
    have next "!e a b. returns f R W (Mach r (z \/ x = k) e q h a b) P" { assumption }
    have full "(z \/ x = k) = T" { simp }
    unfold_at next [full]
    have on "!e a b. returns f R W (Mach r T e q h a b) P" { assumption }
    apply on }
  { have no "z = F" { simp }
    have next "!e a b. returns f R W (Mach r (z \/ x = k) e q h a b) P" { assumption }
    have full "(z \/ x = k) = (x = k)" { simp }
    unfold_at next [full]
    have on "!e a b. returns f R W (Mach r (x = k) e q h a b) P" { assumption }
    rewrite [go_def, ago_def, aholds_def, no, other, here, pc]; simp
    unfold_at same [wide]
    have flat "(MOD (asum 1 1 (MOD x WORD) k T) WORD = 0) = (x = k)" { assumption }
    rewrite [flat]; apply on }
qed

theorem difference_below: !a b. WSUB a b < WORD
proof intro; unfold [WSUB_def]; have two "0 < WORD" { unfold [WORD_def]; arith }; note m div_mod "a + DIFF WORD b" "WORD"; arith qed

theorem outside_range: !x lo hi w. x < WORD ==> lo < hi ==> hi < WORD ==> hi = lo + w ==>
  (w <= WSUB x lo <=> x < lo \/ hi <= x)
proof
  intro
  cases "lo <= (x:num)"
  { have d "WSUB x lo = DIFF x lo" { apply checked_sub >> assumption }
    have part "x = lo + DIFF x lo" { apply diff_spec; assumption }
    rewrite [d]; split
    { intro; right; arith }
    { intro; have side "x < lo \/ hi <= x" { assumption }; cases side >> arith } }
  { have whole "WORD = lo + DIFF WORD lo" { apply diff_spec; arith }
    have d "WSUB x lo = x + DIFF WORD lo" { unfold [WSUB_def]; apply arith_mod "x + DIFF WORD lo" "WORD" "0" "x + DIFF WORD lo" >> arith }
    rewrite [d]; split
    { intro; left; arith }
    { intro; arith } }
qed

theorem outside_taken: !x lo hi w. x < WORD ==> lo < hi ==> hi < WORD ==> hi = lo + w ==>
  x < lo \/ hi <= x ==> w <= WSUB x lo
proof
  intro
  have both "w <= WSUB x lo <=> x < lo \/ hi <= x" { apply outside_range >> assumption }
  rewrite [both]; assumption
qed

theorem outside_passed: !x lo hi w. x < WORD ==> lo < hi ==> hi < WORD ==> hi = lo + w ==>
  lo <= x ==> x < hi ==> ~(w <= WSUB x lo)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have both "w <= WSUB x lo <=> x < lo \/ hi <= x" { apply outside_range >> assumption }
  rewrite [both]; intro
  have side "x < lo \/ hi <= x" { assumption }
  cases side >> arith
qed

theorem shifted_word: !x s. x * pow2 s < WORD ==> x < WORD ==> MOD (MOD x WORD * pow2 s) WORD = x * pow2 s
proof
  intro
  have small "MOD x WORD = x" { apply within_word; assumption }
  rewrite [small]; apply within_word; assumption
qed

theorem choose_room: !d m s off start x q p1 p2 f R W r z c p h nf vf P.
  f p = Adr d off ==> f p1 = Ext (AddR 1 0 0 0 d d m s) ==> f p2 = Ext (Breg 0 d) ==>
  WADD p 4 = p1 ==> WADD p1 4 = p2 ==> WADD p off = start ==>
  ~(d = 31) ==> ~(m = 31) ==> ~(m = d) ==> r m = x ==> x < WORD ==>
  start + x * pow2 s = q ==> q < WORD ==>
  returns f R W (Mach (UPDATE (UPDATE r d start) d q) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have dn "(d = 31) = F" { simp }
  have mn "(m = 31) = F" { simp }
  have md "(m = d) = F" { simp }
  have low "x * pow2 s < WORD" { arith }
  have first "start < WORD" { arith }
  have part "MOD (MOD x WORD * pow2 s) WORD = x * pow2 s" { apply shifted_word >> assumption }
  have keep "MOD start WORD = start" { apply within_word; assumption }
  have whole "MOD q WORD = q" { apply within_word; assumption }
  have near "WADD p 4 = p1" { assumption }
  have next "WADD p1 4 = p2" { assumption }
  have spot "WADD p off = start" { assumption }
  have own "r m = x" { assumption }
  have sum "start + x * pow2 s = q" { assumption }
  apply enter "Adr d off" { assumption }
  rewrite [go_def, near, spot]
  apply enter "Ext (AddR 1 0 0 0 d d m s)" { assumption }
  have added "!R W z c p h nf vf. ago (AddR 1 0 0 0 d d m s) R W (UPDATE r d start) z c p h nf vf = Mach (UPDATE (UPDATE r d start) d q) z c (WADD p 4) h nf vf"
  { intro; rewrite [ago_def]
    simp [aadd_def, aput_def, aget_def, ashift_def, asum_def, alim_def, UPDATE_def, dn, mn, md, own, keep, part, sum, whole, add_zero] }
  rewrite [go_def, added, next]
  apply enter "Ext (Breg 0 d)" { assumption }
  have gone "!R W z c p h nf vf. ago (Breg 0 d) R W (UPDATE (UPDATE r d start) d q) z c p h nf vf = Mach (UPDATE (UPDATE r d start) d q) z c q h nf vf"
  { intro; rewrite [ago_def]; simp [aget_def, alim_def, UPDATE_def, dn, whole] }
  rewrite [go_def, gone]; assumption
qed
