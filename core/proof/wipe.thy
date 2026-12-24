theorem wipe_twice: !m. MOD (m + m) 2 = 0
proof intro; apply arith_mod "m + m" "2" "m" "0" { arith } { arith } qed

theorem wipe_bits: !k x. bitw xor_bit k x x = 0
proof
  apply num_induct
  { intro; rewrite [bitw_def] }
  { intro; rewrite [bitw_def]; simp [h1, xor_bit_def, wipe_twice] }
qed

theorem wipe_xor: !x. BXOR x x = 0
proof intro; unfold [BXOR_def]; apply wipe_bits qed

theorem wipe_none: vb4 0 = (\i. 0)
proof
  apply ext_eq; intro; unfold [vb4_def]
  have a "DIV 0 (pow2 (8 * MOD x 4)) = 0" { apply arith_div "0" "pow2 (8 * MOD x 4)" "0" "0" { arith } { apply pow2_pos } }
  rewrite [a]; simp
qed

theorem wipe_lane: !f R W d q r z c p h nf vf P.
  f p = Vector (Veor d d d) ==> WADD p 4 = q ==>
  returns f R W (Mach (setv r d (\i. 0)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Vector (Veor d d d)" { assumption }
  rewrite [go_def, vgo_def, h2, wipe_xor, wipe_none]; assumption
qed

theorem wipe_lanes: !n p d r. !f R W z c h nf vf P.
  (!k. k < n ==> f (p + 4 * k) = Vector (Veor (d + k) (d + k) (d + k))) ==>
  p + 4 * n < WORD ==>
  (!u. (!i. 64 + 16 * d <= i ==> i < 64 + 16 * (d + n) ==> u i = 0) ==>
    (!i. i < 64 + 16 * d \/ 64 + 16 * (d + n) <= i ==> u i = r i) ==>
    returns f R W (Mach u z c (p + 4 * n) h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  apply num_induct
  { intro
    have now "returns f R W (Mach r z c (p + 4 * 0) h nf vf) P" { apply h3 { intro; arith } { intro; rewrite [reflexive] } }
    have same "p + 0 = p" { arith }
    unfold_at now [same]; assumption }
  { intro
    have first "f (p + 4 * 0) = Vector (Veor (d + 0) (d + 0) (d + 0))" { apply h2; arith }
    have s0 "p + 0 = p" { arith }
    have s1 "d + 0 = d" { arith }
    unfold_at first [s0, s1]
    apply wipe_lane "f" "R" "W" "d" "p + 4" { assumption } { apply wadd_small >> arith }
    apply h1 "p + 4" "d + 1"
    { intro
      have next "f (p + 4 * (k + 1)) = Vector (Veor (d + (k + 1)) (d + (k + 1)) (d + (k + 1)))" { apply h2; arith }
      have s2 "p + 4 * (k + 1) = p + 4 + 4 * k" { arith }
      have s3 "d + (k + 1) = d + 1 + k" { arith }
      unfold_at next [s2, s3]; assumption }
    { arith }
    { intro
      have e "p + 4 + 4 * n = p + 4 * SUC n" { arith }
      rewrite [e]; apply h4
      { intro; cases "i < 64 + 16 * (d + 1)"
        { have a "u i = setv r d (\i. 0) i" { apply h7; left; assumption }
          rewrite [a]; unfold [setv_def, splice_def]; have b "64 + 16 * d <= i /\ i < 64 + 16 * d + 16" { split >> arith }; simp [b] }
        { apply h6 >> arith } }
      { intro
        have a "u i = setv r d (\i. 0) i" { apply h7; cases h8 { left; arith } { right; arith } }
        rewrite [a]; apply setv_other; cases h8 { left; arith } { right; arith } } } }
qed

theorem wipe_words: !n p d r. !f R W z c h nf vf P.
  (!k. k < n ==> f (p + 4 * k) = Movz (d + k) 0) ==>
  p + 4 * n < WORD ==>
  (!u. (!i. d <= i ==> i < d + n ==> u i = 0) ==>
    (!i. i < d \/ d + n <= i ==> u i = r i) ==>
    returns f R W (Mach u z c (p + 4 * n) h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  apply num_induct
  { intro
    have now "returns f R W (Mach r z c (p + 4 * 0) h nf vf) P" { apply h3 { intro; arith } { intro; rewrite [reflexive] } }
    have same "p + 0 = p" { arith }
    unfold_at now [same]; assumption }
  { intro
    have first "f (p + 4 * 0) = Movz (d + 0) 0" { apply h2; arith }
    have s0 "p + 0 = p" { arith }
    have s1 "d + 0 = d" { arith }
    unfold_at first [s0, s1]
    apply enter "Movz d 0" { assumption }
    have s4 "WADD p 4 = p + 4" { apply wadd_small >> arith }
    rewrite [go_def, s4]
    apply h1 "p + 4" "d + 1"
    { intro
      have next "f (p + 4 * (k + 1)) = Movz (d + (k + 1)) 0" { apply h2; arith }
      have s2 "p + 4 * (k + 1) = p + 4 + 4 * k" { arith }
      have s3 "d + (k + 1) = d + 1 + k" { arith }
      unfold_at next [s2, s3]; assumption }
    { arith }
    { intro
      have e "p + 4 + 4 * n = p + 4 * SUC n" { arith }
      rewrite [e]; apply h4
      { intro; cases "i = d"
        { have a "u i = UPDATE r d 0 i" { apply h7; left; arith }
          rewrite [a]; rewrite [h10]; simp [UPDATE_def] }
        { apply h6 >> arith } }
      { intro
        have a "u i = UPDATE r d 0 i" { apply h7; cases h8 { left; arith } { right; arith } }
        have b "~(i = d)" { intro; cases h8 >> arith }
        rewrite [a]; simp [UPDATE_def, b] } } }
qed

theorem wipe_store: !n h a x. store n h a 0 x = (if a <= x /\ x < a + n then 0 else h x)
proof
  apply num_induct
  { intro; rewrite [store_def]; have none "~(a <= x /\ x < a)" { intro; arith }; simp [none] }
  { intro; rewrite [store_def]
    have low "MOD 0 256 = 0" { simp }
    have high "DIV 0 256 = 0" { simp }
    rewrite [low, high, h1]
    cases "x = a"
    { have out "~(a + 1 <= x /\ x < a + 1 + n)" { intro; arith }
      have in "a <= x /\ x < a + SUC n" { split >> arith }
      have left "(if a + 1 <= x /\ x < a + 1 + n then 0 else UPDATE h a 0 x) = UPDATE h a 0 x" { apply take_no { assumption } { rewrite [reflexive] } }
      have right "(if a <= x /\ x < a + SUC n then 0 else h x) = 0" { apply take_yes >> { arith | rewrite [reflexive] } }
      rewrite [left, right]; rewrite [UPDATE_def]; apply take_yes { assumption } { rewrite [reflexive] } }
    { cases "a + 1 <= x /\ x < a + 1 + n"
      { have in "a <= x /\ x < a + SUC n" { split >> arith }
        have left "(if a + 1 <= x /\ x < a + 1 + n then 0 else UPDATE h a 0 x) = 0" { apply take_yes >> { arith | rewrite [reflexive] } }
        have right "(if a <= x /\ x < a + SUC n then 0 else h x) = 0" { apply take_yes >> { arith | rewrite [reflexive] } }
        rewrite [left, right] }
      { have out "~(a <= x /\ x < a + SUC n)" { intro; have now "a + 1 <= x /\ x < a + 1 + n" { split >> arith }; absurd }
        have left "(if a + 1 <= x /\ x < a + 1 + n then 0 else UPDATE h a 0 x) = UPDATE h a 0 x" { apply take_no { assumption } { rewrite [reflexive] } }
        have right "(if a <= x /\ x < a + SUC n then 0 else h x) = h x" { apply take_no { assumption } { rewrite [reflexive] } }
        rewrite [left, right]; rewrite [UPDATE_def]; apply take_no { assumption } { rewrite [reflexive] } } } }
qed

theorem wipe_load: !n g a. (!i. a <= i ==> i < a + n ==> g i = 0) ==> load n g a = 0
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have a0 "g a = 0" { apply h2 >> arith }
    have a1 "load n g (a + 1) = 0" { apply h1; intro; apply h2 >> arith }
    rewrite [a0, a1] }
qed

theorem wipe_pair: !f R W r z c p q h nf vf P a.
  f p = Wide (Wtwin 2 0 0 0 3 0) ==> WADD p 4 = q ==> r 3 = a ==> a + 32 < WORD ==>
  (!x. a <= x ==> x < a + 32 ==> W x) ==>
  (!i. 64 <= i ==> i < 80 ==> r i = 0) ==>
  returns f R W (Mach r z c q (store 16 (store 16 h a 0) (a + 16) 0) nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Wide (Wtwin 2 0 0 0 3 0)" { assumption }
  have size "pow2 4 = 16" { simp [pow2_num] }
  have sign "wsign 7 0 = 0" { unfold [wsign_def, wtop_def]; apply take_no { intro; note some pow2_pos "6"; arith } { rewrite [reflexive] } }
  have none "MOD 0 WORD = 0" { apply arith_mod "0" "WORD" "0" "0" { arith } { simp [WORD_def] } }
  have here "WADD (r 3) 0 = a" { rewrite [h3]; apply wadd_small >> arith }
  have low "wlane 16 (lanes r 0) 0 = 0"
  { unfold [wlane_def]; apply wipe_load; intro; unfold [lanes_def, slice_def]
    have zero "r (64 + i) = 0" { apply h6 >> arith }
    rewrite [zero]; simp }
  have fits "aok W r 3 a 32"
  { unfold [aok_def]; split { left; simp } { split { arith } { intro; apply h5 >> arith } } }
  have store "~(0 = 1)" { arith }
  have flat "WADD a 0 = a" { apply wadd_small >> arith }
  rewrite [go_def, wgo_def, sign]; rewrite [size]; rewrite [none, h3, flat]; rewrite [wpair_def]; rewrite [low, h2]
  simp [store, fits]; assumption
qed

theorem wipe_sub: !a b s. a = s + b ==> a < WORD ==> b <= WORD ==> WSUB a b = s
proof
  intro; unfold [WSUB_def]; note away diff_spec "WORD" "b"
  cases "b = 0"
  { have all "DIFF WORD b = WORD" { rewrite [h4]; diffs; arith }; rewrite [all]; apply arith_mod "a + WORD" "WORD" "1" "s" >> arith }
  { apply arith_mod "a + DIFF WORD b" "WORD" "1" "s" >> arith }
qed

theorem wipe_turns: !t r h. !f R W z c q nf vf P a.
  f q = Subi 3 3 32 /\ f (q + 4) = Wide (Wtwin 2 0 0 0 3 0) /\ f (q + 8) = Subi 2 2 1 /\
    f (q + 12) = Ext (Cbr 1 1 2 18446744073709551604) ==>
  q + 16 < WORD ==> r 2 = SUC t ==> r 3 = a + 32 * SUC t ==> a + 32 * SUC t < WORD ==>
  (!x. a <= x ==> x < a + 32 * SUC t ==> W x) ==>
  (!i. 64 <= i ==> i < 80 ==> r i = 0) ==>
  (!u m. u 2 = 0 ==> (!i. ~(i = 2) ==> ~(i = 3) ==> u i = r i) ==>
    (!x. a <= x ==> x < a + 32 * SUC t ==> m x = 0) ==>
    (!x. x < a \/ a + 32 * SUC t <= x ==> m x = h x) ==>
    returns f R W (Mach u z c (q + 16) m nf vf) P) ==>
  returns f R W (Mach r z c q h nf vf) P
proof
  apply num_induct
  { intro; cases h1
    have limit "WORD = 18446744073709551616" { simp [WORD_def] }
    apply enter "Subi 3 3 32" { assumption }
    have p4 "WADD q 4 = q + 4" { apply wadd_small >> arith }
    have back "WSUB (r 3) 32 = a" { apply wipe_sub >> arith }
    rewrite [go_def, p4, back]
    apply wipe_pair "f" "R" "W" "UPDATE r 3 a" "z" "c" "q + 4" "q + 8" "h" "nf" "vf" "P" "a"
    { assumption } { apply wadd_small >> arith } { simp [UPDATE_def] } { arith }
    { intro; apply h9 >> arith }
    { intro; have off "~(i = 3)" { intro; arith }; have same "UPDATE r 3 a i = r i" { simp [UPDATE_def, off] }; rewrite [same]; apply h10 >> assumption }
    apply enter "Subi 2 2 1" { assumption }
    have p12 "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
    have down "WSUB (UPDATE r 3 a 2) 1 = 0" { have same "UPDATE r 3 a 2 = r 2" { simp [UPDATE_def] }; rewrite [same]; apply wipe_sub >> arith }
    rewrite [go_def, p12, down]
    apply enter "Ext (Cbr 1 1 2 18446744073709551604)" { assumption }
    have p16 "WADD (q + 12) 4 = q + 16" { apply wadd_small >> arith }
    have zero "aget 1 (UPDATE (UPDATE r 3 a) 2 0) 2 = 0" { simp [aget_def, alim_def, UPDATE_def] }
    rewrite [go_def, ago_def, zero, p16]; simp
    apply h11
    { simp [UPDATE_def] }
    { intro; simp [UPDATE_def, h12, h13] }
    { intro; rewrite [wipe_store]; cases "a + 16 <= x" { apply take_yes >> { arith | rewrite [reflexive] } } { apply take_no { intro; arith } { apply take_yes >> { arith | rewrite [reflexive] } } } }
    { intro; rewrite [wipe_store]; apply take_no { intro; cases h12 >> arith } { apply take_no { intro; cases h12 >> arith } { rewrite [reflexive] } } } }
  { intro; cases h2
    have limit "WORD = 18446744073709551616" { simp [WORD_def] }
    apply enter "Subi 3 3 32" { assumption }
    have p4 "WADD q 4 = q + 4" { apply wadd_small >> arith }
    have back "WSUB (r 3) 32 = a + 32 * SUC n" { apply wipe_sub >> arith }
    rewrite [go_def, p4, back]
    apply wipe_pair "f" "R" "W" "UPDATE r 3 (a + 32 * SUC n)" "z" "c" "q + 4" "q + 8" "h" "nf" "vf" "P" "a + 32 * SUC n"
    { assumption } { apply wadd_small >> arith } { simp [UPDATE_def] } { arith }
    { intro; apply h10 >> arith }
    { intro; have off "~(i = 3)" { intro; arith }; have same "UPDATE r 3 (a + 32 * SUC n) i = r i" { simp [UPDATE_def, off] }; rewrite [same]; apply h11 >> assumption }
    apply enter "Subi 2 2 1" { assumption }
    have p12 "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
    have down "WSUB (UPDATE r 3 (a + 32 * SUC n) 2) 1 = SUC n" { have same "UPDATE r 3 (a + 32 * SUC n) 2 = r 2" { simp [UPDATE_def] }; rewrite [same]; apply wipe_sub >> arith }
    rewrite [go_def, p12, down]
    apply enter "Ext (Cbr 1 1 2 18446744073709551604)" { assumption }
    have p0 "WADD (q + 12) 18446744073709551604 = q" { unfold [WADD_def]; apply arith_mod "q + 12 + 18446744073709551604" "WORD" "1" "q" >> arith }
    have most "aget 1 (UPDATE (UPDATE r 3 (a + 32 * SUC n)) 2 (SUC n)) 2 = SUC n"
    { unfold [aget_def]; have there "UPDATE (UPDATE r 3 (a + 32 * SUC n)) 2 (SUC n) 2 = SUC n" { simp [UPDATE_def] }
      rewrite [there]; have away "~(2 = 31)" { arith }; have cap "alim 1 = WORD" { simp [alim_def] }
      rewrite [cap]; simp [away]; apply arith_mod "SUC n" "18446744073709551616" "0" "SUC n" >> arith }
    have some "~(SUC n = 0)" { arith }
    rewrite [go_def, ago_def, most, p0]
    have turn "(if (SUC n = 0) = F then q else WADD (q + 12) 4) = q" { apply take_yes { simp [some] } { rewrite [reflexive] } }
    rewrite [turn]
    apply h1 "UPDATE (UPDATE r 3 (a + 32 * SUC n)) 2 (SUC n)" "store 16 (store 16 h (a + 32 * SUC n) 0) (a + 32 * SUC n + 16) 0" "f" "R" "W" "z" "c" "q" "nf" "vf" "P" "a"
    { assumption } { assumption } { assumption } { assumption } { assumption } { simp [UPDATE_def] } { simp [UPDATE_def] } { arith }
    { intro; apply h10 >> arith }
    { intro; have two "~(i = 2)" { intro; arith }; have three "~(i = 3)" { intro; arith }
      have same "UPDATE (UPDATE r 3 (a + 32 * SUC n)) 2 (SUC n) i = r i" { simp [UPDATE_def, two, three] }; rewrite [same]; apply h11 >> assumption }
    { intro; apply h12 { assumption }
      { intro; have same "u i = UPDATE (UPDATE r 3 (a + 32 * SUC n)) 2 (SUC n) i" { apply h14 >> assumption }; rewrite [same]; simp [UPDATE_def, h17, h18] }
      { intro; cases "x < a + 32 * SUC n"
        { apply h15 >> assumption }
        { have same "m x = store 16 (store 16 h (a + 32 * SUC n) 0) (a + 32 * SUC n + 16) 0 x" { apply h16; right; arith }
          rewrite [same, wipe_store]; cases "a + 32 * SUC n + 16 <= x" { apply take_yes >> { arith | rewrite [reflexive] } } { apply take_no { intro; arith } { apply take_yes >> { arith | rewrite [reflexive] } } } } }
      { intro; have same "m x = store 16 (store 16 h (a + 32 * SUC n) 0) (a + 32 * SUC n + 16) 0 x" { apply h16; cases h17 { left; arith } { right; arith } }
        rewrite [same, wipe_store]; apply take_no { intro; cases h17 >> arith } { apply take_no { intro; cases h17 >> arith } { rewrite [reflexive] } } } } }
qed

theorem wipe_level: aneg 1 (MOD (asum 1 1 0 0 T) (alim 1)) = F /\ aov 1 1 0 0 T = F
proof
  have limit "alim 1 = 18446744073709551616" { simp [alim_def, WORD_def] }
  have flip "anot 1 0 = 18446744073709551615" { unfold [anot_def]; rewrite [limit]; diffs; arith }
  have full "asum 1 1 0 0 T = 18446744073709551616" { simp [asum_def, flip] }
  have none "MOD 18446744073709551616 18446744073709551616 = 0" { apply arith_mod "18446744073709551616" "18446744073709551616" "1" "0" >> arith }
  have zero "MOD 0 18446744073709551616 = 0" { apply arith_mod "0" "18446744073709551616" "0" "0" >> arith }
  split { rewrite [limit, full, none]; simp [aneg_def, limit] } { unfold [aov_def]; rewrite [limit, full, none, zero]; simp }
qed

theorem wipe_tail: !f R W q r z c h nf vf P a t n.
  (!k. k < 12 ==> f (q + 4 * k) = Movz (4 + k) 0) ==>
  f (q + 48) = Movz 2 n ==> f (q + 52) = Spadd 3 0 ==>
  f (q + 56) = Subi 3 3 32 ==> f (q + 60) = Wide (Wtwin 2 0 0 0 3 0) ==>
  f (q + 64) = Subi 2 2 1 ==> f (q + 68) = Ext (Cbr 1 1 2 18446744073709551604) ==>
  f (q + 72) = Movz 3 0 ==> f (q + 76) = Cmp 2 2 ==> f (q + 80) = Ret ==>
  q + 84 < WORD ==> n = SUC t ==> r 31 = a + 32 * n ==> a + 32 * n < WORD ==>
  (!x. a <= x ==> x < a + 32 * n ==> W x) ==>
  (!i. 64 <= i ==> i < 80 ==> r i = 0) ==>
  (!u m. (!i. 2 <= i ==> i < 16 ==> u i = 0) ==> (!i. i < 2 \/ 16 <= i ==> u i = r i) ==>
    (!x. a <= x ==> x < a + 32 * n ==> m x = 0) ==>
    (!x. x < a \/ a + 32 * n <= x ==> m x = h x) ==> P (Mach u T T (r 30) m F F)) ==>
  returns f R W (Mach r z c q h nf vf) P
proof
  intro
  apply wipe_words "12" "q" "4" "r" "f" "R" "W" { assumption } { arith }
  intro
  have e48 "q + 4 * 12 = q + 48" { arith }
  rewrite [e48]
  apply enter "Movz 2 n" { assumption }
  have p52 "WADD (q + 48) 4 = q + 52" { apply wadd_small >> arith }
  rewrite [go_def, p52]
  apply enter "Spadd 3 0" { assumption }
  have p56 "WADD (q + 52) 4 = q + 56" { apply wadd_small >> arith }
  have u31 "u 31 = r 31" { apply h19; right; arith }
  have top "WADD (UPDATE u 2 n 31) 0 = a + 32 * n" { have same "UPDATE u 2 n 31 = r 31" { simp [UPDATE_def, u31] }; rewrite [same]; apply wadd_small >> arith }
  rewrite [go_def, p56, top]
  apply wipe_turns "t" "UPDATE (UPDATE u 2 n) 3 (a + 32 * n)" "h" "f" "R" "W" "z" "c" "q + 56" "nf" "vf" "P" "a"
  { assumption }
  { have e "q + 56 + 4 = q + 60" { arith }; rewrite [e]; assumption }
  { have e "q + 56 + 8 = q + 64" { arith }; rewrite [e]; assumption }
  { have e "q + 56 + 12 = q + 68" { arith }; rewrite [e]; assumption }
  { arith } { simp [UPDATE_def]; assumption } { simp [UPDATE_def]; arith } { arith }
  { intro; apply h15 >> arith }
  { intro; have a2 "~(i = 2)" { intro; arith }; have a3 "~(i = 3)" { intro; arith }
    have same "u i = r i" { apply h19; right; arith }
    simp [UPDATE_def, a2, a3, same]; apply h16 >> assumption }
  intro
  have e72 "q + 56 + 16 = q + 72" { arith }
  rewrite [e72]
  apply enter "Movz 3 0" { assumption }
  have p76 "WADD (q + 72) 4 = q + 76" { apply wadd_small >> arith }
  rewrite [go_def, p76]
  apply enter "Cmp 2 2" { assumption }
  have p80 "WADD (q + 76) 4 = q + 80" { apply wadd_small >> arith }
  have two "UPDATE u' 3 0 2 = 0" { simp [UPDATE_def]; assumption }
  rewrite [go_def, p80, two]
  have level "aneg 1 (MOD (asum 1 1 0 0 T) (alim 1)) = F /\ aov 1 1 0 0 T = F" { apply wipe_level }
  cases level
  rewrite [h24, h25]
  apply enter "Ret" { assumption }
  rewrite [go_def]
  apply leave
  have far "!i. i < 2 \/ 16 <= i ==> UPDATE u' 3 0 i = r i"
  { intro
    have a2 "~(i = 2)" { intro; cases h26 >> arith }
    have a3 "~(i = 3)" { intro; cases h26 >> arith }
    have s1 "UPDATE u' 3 0 i = u' i" { simp [UPDATE_def, a3] }
    have s2 "u' i = UPDATE (UPDATE u 2 n) 3 (a + 32 * n) i" { apply h21 >> assumption }
    have s3 "UPDATE (UPDATE u 2 n) 3 (a + 32 * n) i = u i" { simp [UPDATE_def, a2, a3] }
    have s4 "u i = r i" { apply h19; cases h26 { left; arith } { right; arith } }
    rewrite [s1, s2, s3, s4] }
  have link "UPDATE u' 3 0 30 = r 30" { apply far; right; arith }
  rewrite [link, reflexive]
  apply h17
  { intro; cases "i = 3" { rewrite [h28]; simp [UPDATE_def] }
    { have s1 "UPDATE u' 3 0 i = u' i" { simp [UPDATE_def, h28] }
      rewrite [s1]; cases "i = 2" { rewrite [h29]; assumption }
      { have s2 "u' i = UPDATE (UPDATE u 2 n) 3 (a + 32 * n) i" { apply h21 >> assumption }
        have s3 "UPDATE (UPDATE u 2 n) 3 (a + 32 * n) i = u i" { simp [UPDATE_def, h28, h29] }
        rewrite [s2, s3]; apply h18 >> arith } } }
  { assumption }
  { rewrite [h12]; assumption }
  { rewrite [h12]; assumption }
qed

theorem wipe_pick: !b (x:mach) y. b ==> (if b then x else y) = x
proof intro; simp qed

theorem wipe_front: !f R W p d r z c h nf vf Q s.
  f p = Subsp 16 ==> f (p + 4) = Strx 30 0 ==> f (p + 8) = Ext (Bl d) ==>
  p + 8 + d < WORD ==> p + 12 < WORD ==> r 31 = s + 16 ==> s + 16 < WORD ==> MOD s 16 = 0 ==>
  (!x. s <= x ==> x < s + 16 ==> W x) ==>
  returns f R W (Mach (UPDATE (UPDATE r 31 s) 30 (p + 12)) z c (p + 8 + d) (store 8 h s (r 30)) nf vf) Q ==>
  returns f R W (Mach r z c p h nf vf) Q
proof
  intro
  have limit "WORD = 18446744073709551616" { simp [WORD_def] }
  apply enter "Subsp 16" { assumption }
  have p4 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have low "WSUB (r 31) 16 = s" { apply wipe_sub >> arith }
  rewrite [go_def, p4, low]
  apply enter "Strx 30 0" { assumption }
  have p8 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have sp "UPDATE r 31 s 31 = s" { simp [UPDATE_def] }
  have link "UPDATE r 31 s 30 = r 30" { simp [UPDATE_def] }
  have flat "s + 0 = s" { arith }
  have fits "MOD s 16 = 0 /\ s + 8 < WORD /\ (!j. j < 8 ==> W (s + j))" { conjs >> { assumption | arith | { intro; apply h9 >> arith } } }
  rewrite [go_def, sp, link, flat, p8]
  have open "(if MOD s 16 = 0 /\ s + 8 < WORD /\ (!j. j < 8 ==> W (s + j)) then Mach (UPDATE r 31 s) z c (p + 8) (store 8 h s (r 30)) nf vf else Mach (UPDATE r 31 s) z c (p + 4) h nf vf) = Mach (UPDATE r 31 s) z c (p + 8) (store 8 h s (r 30)) nf vf" { apply wipe_pick >> { arith | assumption | { intro; apply h9 >> arith } } }
  rewrite [open]
  apply enter "Ext (Bl d)" { assumption }
  have p12 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have to "WADD (p + 8) d = p + 8 + d" { apply wadd_small >> arith }
  rewrite [go_def, ago_def, p12, to]
  assumption
qed

theorem wipe_return: !f R W q r z c h nf vf P s v.
  f q = Ldrx 30 0 ==> f (q + 4) = Addsp 16 ==>
  (!k. k < 8 ==> f (q + 8 + 4 * k) = Vector (Veor (0 + k) (0 + k) (0 + k))) ==>
  (!k. k < 16 ==> f (q + 40 + 4 * k) = Vector (Veor (16 + k) (16 + k) (16 + k))) ==>
  q + 104 < WORD ==> r 31 = s ==> s + 16 < WORD ==> MOD s 16 = 0 ==>
  (!x. s <= x ==> x < s + 16 ==> R x) ==> load 8 h s = v ==>
  (!u. (!i. scratch i ==> u i = 0) ==> u 30 = v ==> u 31 = s + 16 ==>
    (!i. ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> u i = r i) ==>
    returns f R W (Mach u z c (q + 104) h nf vf) P) ==>
  returns f R W (Mach r z c q h nf vf) P
proof
  intro
  have limit "WORD = 18446744073709551616" { simp [WORD_def] }
  apply enter "Ldrx 30 0" { assumption }
  have q4 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have flat "s + 0 = s" { arith }
  have fits "MOD s 16 = 0 /\ s + 8 < WORD /\ (!j. j < 8 ==> R (s + j))" { conjs >> { assumption | arith | { intro; apply h9 >> arith } } }
  rewrite [go_def, h6, flat, q4, h10]
  have open "(if MOD s 16 = 0 /\ s + 8 < WORD /\ (!j. j < 8 ==> R (s + j)) then Mach (UPDATE r 30 v) z c (q + 4) h nf vf else Mach r z c q h nf vf) = Mach (UPDATE r 30 v) z c (q + 4) h nf vf" { apply wipe_pick >> { arith | assumption | { intro; apply h9 >> arith } } }
  rewrite [open]
  apply enter "Addsp 16" { assumption }
  have q8 "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have up "WADD (UPDATE r 30 v 31) 16 = s + 16" { have same "UPDATE r 30 v 31 = s" { simp [UPDATE_def, h6] }; rewrite [same]; apply wadd_small >> arith }
  rewrite [go_def, q8, up]
  apply wipe_lanes "8" "q + 8" "0" "UPDATE (UPDATE r 30 v) 31 (s + 16)" "f" "R" "W" { assumption } { arith }
  intro
  have e40 "q + 8 + 32 = q + 40" { arith }
  rewrite [e40]
  apply wipe_lanes "16" "q + 40" "16" "u" "f" "R" "W" { assumption } { arith }
  intro
  have e104 "q + 40 + 64 = q + 104" { arith }
  rewrite [e104]
  have still "!i. ~scratch i ==> u' i = UPDATE (UPDATE r 30 v) 31 (s + 16) i"
  { intro; unfold_at h16 [scratch_def]
    have out "u' i = u i" { apply h15; cases "i < 320" { left; arith } { right; cases "i < 576" { have in "64 <= i /\ (i < 192 \/ 320 <= i /\ i < 576)" { split { arith } { right; split >> arith } }; absurd } { arith } } }
    have far "u i = UPDATE (UPDATE r 30 v) 31 (s + 16) i" { apply h13; cases "i < 64" { left; arith } { right; cases "i < 192" { have in "64 <= i /\ (i < 192 \/ 320 <= i /\ i < 576)" { split { arith } { left; arith } }; absurd } { arith } } }
    rewrite [out, far] }
  apply h11
  { intro; unfold_at h16 [scratch_def]; cases h16
    cases "i < 192"
    { have out "u' i = u i" { apply h15; left; arith }; rewrite [out]; apply h12 >> arith }
    { apply h14 { cases h17 >> arith } { cases h17 >> arith } } }
  { have here "~scratch 30" { simp [scratch_def] }; have same "u' 30 = UPDATE (UPDATE r 30 v) 31 (s + 16) 30" { apply still; assumption }; rewrite [same]; simp [UPDATE_def] }
  { have here "~scratch 31" { simp [scratch_def] }; have same "u' 31 = UPDATE (UPDATE r 30 v) 31 (s + 16) 31" { apply still; assumption }; rewrite [same]; simp [UPDATE_def] }
  { intro; have same "u' i = UPDATE (UPDATE r 30 v) 31 (s + 16) i" { apply still; assumption }; rewrite [same]; simp [UPDATE_def, h17, h18] }
qed

define wipe1 (n:num) rest = Cons (Subsp 16) (Cons (Strx 30 0) (Cons (Ext (Bl 196)) (Cons (Ldrx 30 0) (Cons (Addsp 16) (Cons (Vector (Veor 0 0 0)) (Cons (Vector (Veor 1 1 1)) (Cons (Vector (Veor 2 2 2)) (Cons (Vector (Veor 3 3 3)) (Cons (Vector (Veor 4 4 4)) (Cons (Vector (Veor 5 5 5)) (Cons (Vector (Veor 6 6 6)) (Cons (Vector (Veor 7 7 7)) (Cons (Vector (Veor 16 16 16)) (Cons (Vector (Veor 17 17 17)) (Cons (Vector (Veor 18 18 18)) (Cons (Vector (Veor 19 19 19)) (Cons (Vector (Veor 20 20 20)) (Cons (Vector (Veor 21 21 21)) (Cons (Vector (Veor 22 22 22)) (Cons (Vector (Veor 23 23 23)) (Cons (Vector (Veor 24 24 24)) (Cons (Vector (Veor 25 25 25)) (Cons (Vector (Veor 26 26 26)) (Cons (Vector (Veor 27 27 27)) (Cons (Vector (Veor 28 28 28)) (Cons (Vector (Veor 29 29 29)) (Cons (Vector (Veor 30 30 30)) (Cons (Vector (Veor 31 31 31)) (Cons (Movz 1 0) (Cons (Movz 4 0) (Cons (Movz 5 0) (Cons (Movz 6 0) (Cons (Movz 7 0) (Cons (Movz 8 0) (Cons (Movz 9 0) (Cons (Movz 10 0) (Cons (Movz 11 0) (Cons (Movz 12 0) (Cons (Movz 13 0) (Cons (Movz 14 0) (Cons (Movz 15 0) (Cons (Movz 2 n) (Cons (Spadd 3 0) (Cons (Subi 3 3 32) (Cons (Wide (Wtwin 2 0 0 0 3 0)) (Cons (Subi 2 2 1) (Cons (Ext (Cbr 1 1 2 18446744073709551604)) (Cons (Movz 3 0) (Cons (Cmp 2 2) (Cons Ret (rest)))))))))))))))))))))))))))))))))))))))))))))))))));

define wiping1 (f:num -> instr) p (n:num) = f p = Subsp 16 /\ f (p + 4) = Strx 30 0 /\ f (p + 8) = Ext (Bl 196) /\ f (p + 12) = Ldrx 30 0 /\ f (p + 16) = Addsp 16 /\ (!k. k < 8 ==> f (p + 20 + 4 * k) = Vector (Veor (0 + k) (0 + k) (0 + k))) /\ (!k. k < 16 ==> f (p + 52 + 4 * k) = Vector (Veor (16 + k) (16 + k) (16 + k))) /\ f (p + 116) = Movz 1 0 /\ (!k. k < 12 ==> f (p + 120 + 4 * k) = Movz (4 + k) 0) /\ f (p + 168) = Movz 2 n /\ f (p + 172) = Spadd 3 0 /\ f (p + 176) = Subi 3 3 32 /\ f (p + 180) = Wide (Wtwin 2 0 0 0 3 0) /\ f (p + 184) = Subi 2 2 1 /\ f (p + 188) = Ext (Cbr 1 1 2 18446744073709551604) /\ f (p + 192) = Movz 3 0 /\ f (p + 196) = Cmp 2 2 /\ f (p + 200) = Ret;

theorem wipe_cut1: !f p n rest. installed (wipe1 n rest) f p ==> wiping1 f p n /\ installed rest f (p + 204)
proof
  intro; unfold_at h1 [wipe1_def, installed_def, add_assoc]
  unfold [wiping1_def]; conjs
    { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro; have which "k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7" { arith }; cases which { have at "f (p + 20 + 0) = Vector (Veor 0 0 0)" { have sum "p + 20 + 0 = p + 20" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 20 + 4) = Vector (Veor 1 1 1)" { have sum "p + 20 + 4 = p + 24" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 20 + 8) = Vector (Veor 2 2 2)" { have sum "p + 20 + 8 = p + 28" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 20 + 12) = Vector (Veor 3 3 3)" { have sum "p + 20 + 12 = p + 32" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 20 + 16) = Vector (Veor 4 4 4)" { have sum "p + 20 + 16 = p + 36" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 20 + 20) = Vector (Veor 5 5 5)" { have sum "p + 20 + 20 = p + 40" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 20 + 24) = Vector (Veor 6 6 6)" { have sum "p + 20 + 24 = p + 44" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 20 + 28) = Vector (Veor 7 7 7)" { have sum "p + 20 + 28 = p + 48" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } }
  { intro; cases "k < 8" { have which "k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7" { arith }; cases which { have at "f (p + 52 + 0) = Vector (Veor 16 16 16)" { have sum "p + 52 + 0 = p + 52" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 4) = Vector (Veor 17 17 17)" { have sum "p + 52 + 4 = p + 56" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 8) = Vector (Veor 18 18 18)" { have sum "p + 52 + 8 = p + 60" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 12) = Vector (Veor 19 19 19)" { have sum "p + 52 + 12 = p + 64" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 16) = Vector (Veor 20 20 20)" { have sum "p + 52 + 16 = p + 68" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 20) = Vector (Veor 21 21 21)" { have sum "p + 52 + 20 = p + 72" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 24) = Vector (Veor 22 22 22)" { have sum "p + 52 + 24 = p + 76" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 28) = Vector (Veor 23 23 23)" { have sum "p + 52 + 28 = p + 80" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } } { have which "k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15" { arith }; cases which { have at "f (p + 52 + 32) = Vector (Veor 24 24 24)" { have sum "p + 52 + 32 = p + 84" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 36) = Vector (Veor 25 25 25)" { have sum "p + 52 + 36 = p + 88" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 40) = Vector (Veor 26 26 26)" { have sum "p + 52 + 40 = p + 92" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 44) = Vector (Veor 27 27 27)" { have sum "p + 52 + 44 = p + 96" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 48) = Vector (Veor 28 28 28)" { have sum "p + 52 + 48 = p + 100" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 52) = Vector (Veor 29 29 29)" { have sum "p + 52 + 52 = p + 104" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 56) = Vector (Veor 30 30 30)" { have sum "p + 52 + 56 = p + 108" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 52 + 60) = Vector (Veor 31 31 31)" { have sum "p + 52 + 60 = p + 112" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } } }
  { assumption }
  { intro; cases "k < 8" { have which "k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7" { arith }; cases which { have at "f (p + 120 + 0) = Movz 4 0" { have sum "p + 120 + 0 = p + 120" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 4) = Movz 5 0" { have sum "p + 120 + 4 = p + 124" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 8) = Movz 6 0" { have sum "p + 120 + 8 = p + 128" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 12) = Movz 7 0" { have sum "p + 120 + 12 = p + 132" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 16) = Movz 8 0" { have sum "p + 120 + 16 = p + 136" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 20) = Movz 9 0" { have sum "p + 120 + 20 = p + 140" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 24) = Movz 10 0" { have sum "p + 120 + 24 = p + 144" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 28) = Movz 11 0" { have sum "p + 120 + 28 = p + 148" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } } { have which "k = 8 \/ k = 9 \/ k = 10 \/ k = 11" { arith }; cases which { have at "f (p + 120 + 32) = Movz 12 0" { have sum "p + 120 + 32 = p + 152" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 36) = Movz 13 0" { have sum "p + 120 + 36 = p + 156" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 40) = Movz 14 0" { have sum "p + 120 + 40 = p + 160" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } { have at "f (p + 120 + 44) = Movz 15 0" { have sum "p + 120 + 44 = p + 164" { arith }; rewrite [sum]; assumption }; rewrite [h55]; simp; assumption } } }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
qed

define wipe2 (n:num) rest = Cons (Subsp 16) (Cons (Strx 30 0) (Cons (Ext (Bl 192)) (Cons (Ldrx 30 0) (Cons (Addsp 16) (Cons (Vector (Veor 0 0 0)) (Cons (Vector (Veor 1 1 1)) (Cons (Vector (Veor 2 2 2)) (Cons (Vector (Veor 3 3 3)) (Cons (Vector (Veor 4 4 4)) (Cons (Vector (Veor 5 5 5)) (Cons (Vector (Veor 6 6 6)) (Cons (Vector (Veor 7 7 7)) (Cons (Vector (Veor 16 16 16)) (Cons (Vector (Veor 17 17 17)) (Cons (Vector (Veor 18 18 18)) (Cons (Vector (Veor 19 19 19)) (Cons (Vector (Veor 20 20 20)) (Cons (Vector (Veor 21 21 21)) (Cons (Vector (Veor 22 22 22)) (Cons (Vector (Veor 23 23 23)) (Cons (Vector (Veor 24 24 24)) (Cons (Vector (Veor 25 25 25)) (Cons (Vector (Veor 26 26 26)) (Cons (Vector (Veor 27 27 27)) (Cons (Vector (Veor 28 28 28)) (Cons (Vector (Veor 29 29 29)) (Cons (Vector (Veor 30 30 30)) (Cons (Vector (Veor 31 31 31)) (Cons (Movz 4 0) (Cons (Movz 5 0) (Cons (Movz 6 0) (Cons (Movz 7 0) (Cons (Movz 8 0) (Cons (Movz 9 0) (Cons (Movz 10 0) (Cons (Movz 11 0) (Cons (Movz 12 0) (Cons (Movz 13 0) (Cons (Movz 14 0) (Cons (Movz 15 0) (Cons (Movz 2 n) (Cons (Spadd 3 0) (Cons (Subi 3 3 32) (Cons (Wide (Wtwin 2 0 0 0 3 0)) (Cons (Subi 2 2 1) (Cons (Ext (Cbr 1 1 2 18446744073709551604)) (Cons (Movz 3 0) (Cons (Cmp 2 2) (Cons Ret (rest))))))))))))))))))))))))))))))))))))))))))))))))));

define wiping2 (f:num -> instr) p (n:num) = f p = Subsp 16 /\ f (p + 4) = Strx 30 0 /\ f (p + 8) = Ext (Bl 192) /\ f (p + 12) = Ldrx 30 0 /\ f (p + 16) = Addsp 16 /\ (!k. k < 8 ==> f (p + 20 + 4 * k) = Vector (Veor (0 + k) (0 + k) (0 + k))) /\ (!k. k < 16 ==> f (p + 52 + 4 * k) = Vector (Veor (16 + k) (16 + k) (16 + k))) /\ (!k. k < 12 ==> f (p + 116 + 4 * k) = Movz (4 + k) 0) /\ f (p + 164) = Movz 2 n /\ f (p + 168) = Spadd 3 0 /\ f (p + 172) = Subi 3 3 32 /\ f (p + 176) = Wide (Wtwin 2 0 0 0 3 0) /\ f (p + 180) = Subi 2 2 1 /\ f (p + 184) = Ext (Cbr 1 1 2 18446744073709551604) /\ f (p + 188) = Movz 3 0 /\ f (p + 192) = Cmp 2 2 /\ f (p + 196) = Ret;

theorem wipe_cut2: !f p n rest. installed (wipe2 n rest) f p ==> wiping2 f p n /\ installed rest f (p + 200)
proof
  intro; unfold_at h1 [wipe2_def, installed_def, add_assoc]
  unfold [wiping2_def]; conjs
    { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro; have which "k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7" { arith }; cases which { have at "f (p + 20 + 0) = Vector (Veor 0 0 0)" { have sum "p + 20 + 0 = p + 20" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } { have at "f (p + 20 + 4) = Vector (Veor 1 1 1)" { have sum "p + 20 + 4 = p + 24" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } { have at "f (p + 20 + 8) = Vector (Veor 2 2 2)" { have sum "p + 20 + 8 = p + 28" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } { have at "f (p + 20 + 12) = Vector (Veor 3 3 3)" { have sum "p + 20 + 12 = p + 32" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } { have at "f (p + 20 + 16) = Vector (Veor 4 4 4)" { have sum "p + 20 + 16 = p + 36" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } { have at "f (p + 20 + 20) = Vector (Veor 5 5 5)" { have sum "p + 20 + 20 = p + 40" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } { have at "f (p + 20 + 24) = Vector (Veor 6 6 6)" { have sum "p + 20 + 24 = p + 44" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } { have at "f (p + 20 + 28) = Vector (Veor 7 7 7)" { have sum "p + 20 + 28 = p + 48" { arith }; rewrite [sum]; assumption }; rewrite [h53]; simp; assumption } }
  { intro; cases "k < 8" { have which "k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7" { arith }; cases which { have at "f (p + 52 + 0) = Vector (Veor 16 16 16)" { have sum "p + 52 + 0 = p + 52" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 4) = Vector (Veor 17 17 17)" { have sum "p + 52 + 4 = p + 56" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 8) = Vector (Veor 18 18 18)" { have sum "p + 52 + 8 = p + 60" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 12) = Vector (Veor 19 19 19)" { have sum "p + 52 + 12 = p + 64" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 16) = Vector (Veor 20 20 20)" { have sum "p + 52 + 16 = p + 68" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 20) = Vector (Veor 21 21 21)" { have sum "p + 52 + 20 = p + 72" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 24) = Vector (Veor 22 22 22)" { have sum "p + 52 + 24 = p + 76" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 28) = Vector (Veor 23 23 23)" { have sum "p + 52 + 28 = p + 80" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } } { have which "k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15" { arith }; cases which { have at "f (p + 52 + 32) = Vector (Veor 24 24 24)" { have sum "p + 52 + 32 = p + 84" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 36) = Vector (Veor 25 25 25)" { have sum "p + 52 + 36 = p + 88" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 40) = Vector (Veor 26 26 26)" { have sum "p + 52 + 40 = p + 92" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 44) = Vector (Veor 27 27 27)" { have sum "p + 52 + 44 = p + 96" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 48) = Vector (Veor 28 28 28)" { have sum "p + 52 + 48 = p + 100" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 52) = Vector (Veor 29 29 29)" { have sum "p + 52 + 52 = p + 104" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 56) = Vector (Veor 30 30 30)" { have sum "p + 52 + 56 = p + 108" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 52 + 60) = Vector (Veor 31 31 31)" { have sum "p + 52 + 60 = p + 112" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } } }
  { intro; cases "k < 8" { have which "k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7" { arith }; cases which { have at "f (p + 116 + 0) = Movz 4 0" { have sum "p + 116 + 0 = p + 116" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 4) = Movz 5 0" { have sum "p + 116 + 4 = p + 120" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 8) = Movz 6 0" { have sum "p + 116 + 8 = p + 124" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 12) = Movz 7 0" { have sum "p + 116 + 12 = p + 128" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 16) = Movz 8 0" { have sum "p + 116 + 16 = p + 132" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 20) = Movz 9 0" { have sum "p + 116 + 20 = p + 136" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 24) = Movz 10 0" { have sum "p + 116 + 24 = p + 140" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 28) = Movz 11 0" { have sum "p + 116 + 28 = p + 144" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } } { have which "k = 8 \/ k = 9 \/ k = 10 \/ k = 11" { arith }; cases which { have at "f (p + 116 + 32) = Movz 12 0" { have sum "p + 116 + 32 = p + 148" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 36) = Movz 13 0" { have sum "p + 116 + 36 = p + 152" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 40) = Movz 14 0" { have sum "p + 116 + 40 = p + 156" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } { have at "f (p + 116 + 44) = Movz 15 0" { have sum "p + 116 + 44 = p + 160" { arith }; rewrite [sum]; assumption }; rewrite [h54]; simp; assumption } } }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
qed

theorem wipe_all1: !f R W p r z c h nf vf P Q a s t n.
  wiping1 f p n ==> p + 204 < WORD ==> n = SUC t ==> r 31 = a + 32 * n ==> s + 16 = r 31 ==> r 31 < WORD ==>
  MOD (r 31) 16 = 0 ==> MOD s 16 = 0 ==> r 30 < WORD ==>
  (!x. a <= x ==> x < r 31 ==> R x /\ W x) ==>
  returns f R W (Mach (UPDATE (UPDATE r 31 s) 30 (p + 12)) z c (p + 204) (store 8 h s (r 30)) nf vf) Q ==>
  (!x. Q x ==> ?u b1 b2 m b3 b4. x = Mach u b1 b2 (p + 12) m b3 b4 /\ u 31 = s /\ load 8 m s = r 30 /\
    (!w e. (!i. 1 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 30 = r 30 ==> w 31 = r 31 ==>
      (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==>
      (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==>
      P (Mach w T T (r 30) e F F))) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; unfold_at h1 [wiping1_def]
  have area "!x. a <= x ==> x < r 31 ==> R x /\ W x" { assumption }
  have ended "!x. Q x ==> ?u b1 b2 m b3 b4. x = Mach u b1 b2 (p + 12) m b3 b4 /\ u 31 = s /\ load 8 m s = r 30 /\ (!w e. (!i. 1 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 30 = r 30 ==> w 31 = r 31 ==> (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==> (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))" { assumption }
  apply follow "Q"
  { have to "p + 8 + 196 = p + 204" { arith }
    apply wipe_front "f" "R" "W" "p" "196" "r" "z" "c" "h" "nf" "vf" "Q" "s"
    { assumption } { assumption } { assumption } { arith } { arith } { arith } { arith } { assumption }
    { intro; have both "R x /\ W x" { apply area >> arith }; cases both; assumption }
    { rewrite [to]; assumption } }
  intro
  have shape "?u b1 b2 m b3 b4. t' = Mach u b1 b2 (p + 12) m b3 b4 /\ u 31 = s /\ load 8 m s = r 30 /\ (!w e. (!i. 1 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 30 = r 30 ==> w 31 = r 31 ==> (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==> (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))" { apply ended; assumption }
  cases shape
  have same "t' = Mach u b1 b2 (p + 12) m b3 b4" { assumption }
  have last "!w e. (!i. 1 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 30 = r 30 ==> w 31 = r 31 ==> (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==> (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==> P (Mach w T T (r 30) e F F)" { assumption }
  rewrite [same]
  apply wipe_return "f" "R" "W" "p + 12" "u" "b1" "b2" "m" "b3" "b4" "P" "s" "r 30"
  { assumption } { have e "p + 12 + 4 = p + 16" { arith }; rewrite [e]; assumption }
  { have e "p + 12 + 8 = p + 20" { arith }; rewrite [e]; assumption }
  { have e "p + 12 + 40 = p + 52" { arith }; rewrite [e]; assumption }
  { arith } { assumption } { arith } { assumption }
  { intro; have both "R x /\ W x" { apply area >> arith }; cases both; assumption }
  { assumption }
  intro_as "v"
  intro
  have calm "!i. scratch i ==> v i = 0" { assumption }
  have link "v 30 = r 30" { assumption }
  have height "v 31 = s + 16" { assumption }
  have others "!i. ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> v i = u i" { assumption }
  have e116 "p + 12 + 104 = p + 116" { arith }
  rewrite [e116]
  apply enter "Movz 1 0" { assumption }
  have p120 "WADD (p + 116) 4 = p + 120" { apply wadd_small >> arith }
  rewrite [go_def, p120]
  apply wipe_tail "f" "R" "W" "p + 120" "UPDATE v 1 0" "b1" "b2" "m" "b3" "b4" "P" "a" "t" "n"
  { assumption }
  { have e "p + 120 + 48 = p + 168" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 52 = p + 172" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 56 = p + 176" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 60 = p + 180" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 64 = p + 184" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 68 = p + 188" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 72 = p + 192" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 76 = p + 196" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 80 = p + 200" { arith }; rewrite [e]; assumption }
  { arith } { assumption } { have up "UPDATE v 1 0 31 = v 31" { simp [UPDATE_def] }; rewrite [up]; arith } { arith }
  { intro; have both "R x /\ W x" { apply area >> arith }; cases both; assumption }
  { intro; have up "UPDATE v 1 0 i = v i" { have not "~(i = 1)" { intro; arith }; simp [UPDATE_def, not] }; rewrite [up]; apply calm; unfold [scratch_def]; split { assumption } { left; arith } }
  intro_as "w"; intro_as "e"; intro
  have zeros "!i. 2 <= i ==> i < 16 ==> w i = 0" { assumption }
  have rest "!i. i < 2 \/ 16 <= i ==> w i = UPDATE v 1 0 i" { assumption }
  have back "UPDATE v 1 0 30 = r 30" { have up "UPDATE v 1 0 30 = v 30" { simp [UPDATE_def] }; rewrite [up]; assumption }
  rewrite [back]
  apply last
  { intro; cases "i = 1" { have at "i = 1" { assumption }; rewrite [at]; have one "w 1 = UPDATE v 1 0 1" { apply rest; left; arith }; rewrite [one]; simp [UPDATE_def] } { apply zeros >> arith } }
  { intro; have in "scratch i" { assumption }; unfold_at in [scratch_def]; have one "w i = UPDATE v 1 0 i" { apply rest; right; arith }; have up "UPDATE v 1 0 i = v i" { have not "~(i = 1)" { intro; arith }; simp [UPDATE_def, not] }; rewrite [one, up]; apply calm; assumption }
  { have one "w 0 = UPDATE v 1 0 0" { apply rest; left; arith }; have up "UPDATE v 1 0 0 = v 0" { simp [UPDATE_def] }; rewrite [one, up]; apply others >> { simp [scratch_def] | arith } }
  { have one "w 30 = UPDATE v 1 0 30" { apply rest; right; arith }; rewrite [one]; assumption }
  { have one "w 31 = UPDATE v 1 0 31" { apply rest; right; arith }; have up "UPDATE v 1 0 31 = v 31" { simp [UPDATE_def] }; rewrite [one, up, height]; arith }
  { intro; have one "w i = UPDATE v 1 0 i" { apply rest; right; assumption }; have up "UPDATE v 1 0 i = v i" { have not "~(i = 1)" { intro; arith }; simp [UPDATE_def, not] }; rewrite [one, up]; apply others >> assumption }
  { have whole "r 31 = a + 32 * n" { arith }; rewrite [whole]; assumption }
  { have whole "r 31 = a + 32 * n" { arith }; rewrite [whole]; assumption }
qed

theorem wipe_all2: !f R W p r z c h nf vf P Q a s t n.
  wiping2 f p n ==> p + 200 < WORD ==> n = SUC t ==> r 31 = a + 32 * n ==> s + 16 = r 31 ==> r 31 < WORD ==>
  MOD (r 31) 16 = 0 ==> MOD s 16 = 0 ==> r 30 < WORD ==>
  (!x. a <= x ==> x < r 31 ==> R x /\ W x) ==>
  returns f R W (Mach (UPDATE (UPDATE r 31 s) 30 (p + 12)) z c (p + 200) (store 8 h s (r 30)) nf vf) Q ==>
  (!x. Q x ==> ?u b1 b2 m b3 b4. x = Mach u b1 b2 (p + 12) m b3 b4 /\ u 31 = s /\ load 8 m s = r 30 /\
    (!w e. (!i. 2 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> w 30 = r 30 ==> w 31 = r 31 ==>
      (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==>
      (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==>
      P (Mach w T T (r 30) e F F))) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; unfold_at h1 [wiping2_def]
  have area "!x. a <= x ==> x < r 31 ==> R x /\ W x" { assumption }
  have ended "!x. Q x ==> ?u b1 b2 m b3 b4. x = Mach u b1 b2 (p + 12) m b3 b4 /\ u 31 = s /\ load 8 m s = r 30 /\ (!w e. (!i. 2 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> w 30 = r 30 ==> w 31 = r 31 ==> (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==> (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))" { assumption }
  apply follow "Q"
  { have to "p + 8 + 192 = p + 200" { arith }
    apply wipe_front "f" "R" "W" "p" "192" "r" "z" "c" "h" "nf" "vf" "Q" "s"
    { assumption } { assumption } { assumption } { arith } { arith } { arith } { arith } { assumption }
    { intro; have both "R x /\ W x" { apply area >> arith }; cases both; assumption }
    { rewrite [to]; assumption } }
  intro
  have shape "?u b1 b2 m b3 b4. t' = Mach u b1 b2 (p + 12) m b3 b4 /\ u 31 = s /\ load 8 m s = r 30 /\ (!w e. (!i. 2 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> w 30 = r 30 ==> w 31 = r 31 ==> (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==> (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))" { apply ended; assumption }
  cases shape
  have same "t' = Mach u b1 b2 (p + 12) m b3 b4" { assumption }
  have last "!w e. (!i. 2 <= i ==> i < 16 ==> w i = 0) ==> (!i. scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> w 30 = r 30 ==> w 31 = r 31 ==> (!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i) ==> (!x. a <= x ==> x < r 31 ==> e x = 0) ==> (!x. x < a \/ r 31 <= x ==> e x = m x) ==> P (Mach w T T (r 30) e F F)" { assumption }
  rewrite [same]
  apply wipe_return "f" "R" "W" "p + 12" "u" "b1" "b2" "m" "b3" "b4" "P" "s" "r 30"
  { assumption } { have e "p + 12 + 4 = p + 16" { arith }; rewrite [e]; assumption }
  { have e "p + 12 + 8 = p + 20" { arith }; rewrite [e]; assumption }
  { have e "p + 12 + 40 = p + 52" { arith }; rewrite [e]; assumption }
  { arith } { assumption } { arith } { assumption }
  { intro; have both "R x /\ W x" { apply area >> arith }; cases both; assumption }
  { assumption }
  intro_as "v"
  intro
  have calm "!i. scratch i ==> v i = 0" { assumption }
  have link "v 30 = r 30" { assumption }
  have height "v 31 = s + 16" { assumption }
  have others "!i. ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> v i = u i" { assumption }
  have e116 "p + 12 + 104 = p + 116" { arith }
  rewrite [e116]
  apply wipe_tail "f" "R" "W" "p + 116" "v" "b1" "b2" "m" "b3" "b4" "P" "a" "t" "n"
  { assumption }
  { have e "p + 116 + 48 = p + 164" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 52 = p + 168" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 56 = p + 172" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 60 = p + 176" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 64 = p + 180" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 68 = p + 184" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 72 = p + 188" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 76 = p + 192" { arith }; rewrite [e]; assumption }
  { have e "p + 116 + 80 = p + 196" { arith }; rewrite [e]; assumption }
  { arith } { assumption } { arith } { arith }
  { intro; have both "R x /\ W x" { apply area >> arith }; cases both; assumption }
  { intro; apply calm; unfold [scratch_def]; split { assumption } { left; arith } }
  intro_as "w"; intro_as "e"; intro
  have zeros "!i. 2 <= i ==> i < 16 ==> w i = 0" { assumption }
  have rest "!i. i < 2 \/ 16 <= i ==> w i = v i" { assumption }
  have back "v 30 = r 30" { assumption }
  rewrite [back]
  apply last
  { assumption }
  { intro; have in "scratch i" { assumption }; unfold_at in [scratch_def]; have one "w i = v i" { apply rest; right; arith }; rewrite [one]; apply calm; assumption }
  { have one "w 0 = v 0" { apply rest; left; arith }; rewrite [one]; apply others >> { simp [scratch_def] | arith } }
  { have one "w 1 = v 1" { apply rest; left; arith }; rewrite [one]; apply others >> { simp [scratch_def] | arith } }
  { have one "w 30 = v 30" { apply rest; right; arith }; rewrite [one]; assumption }
  { have one "w 31 = v 31" { apply rest; right; arith }; rewrite [one, height]; arith }
  { intro; have one "w i = v i" { apply rest; right; assumption }; rewrite [one]; apply others >> assumption }
  { have whole "r 31 = a + 32 * n" { arith }; rewrite [whole]; assumption }
  { have whole "r 31 = a + 32 * n" { arith }; rewrite [whole]; assumption }
qed


theorem wipe_join1: !f R W p r z c h nf vf P (D:(num -> num) -> (num -> num) -> mach -> bool) b t n.
  wiping1 f p n ==> p + 204 < WORD ==> n = SUC t ==> b = 32 * n ==>
  roomy (byte_in (DIFF (r 31) b) b) R W (r 31) b ==> tame (byte_in (DIFF (r 31) b) b) h ==> r 30 < WORD ==>
  (!q old. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> roomy (byte_in (DIFF (r 31) b) b) R W (q 31) (DIFF b 16) ==>
    returns f R W (Mach q z c (p + 204) (veil (byte_in (DIFF (r 31) b) b) old h) nf vf) (D q old)) ==>
  (!q old x. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> D q old x ==> ?u b1 b2 m b3 b4 (a:num -> num). x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4 /\ still (byte_in (DIFF (r 31) b) b) (q 31) a old /\ (!i. 16 <= i ==> ~scratch i ==> u i = q i) /\ (!w e. (!i. 1 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have body "!q old. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> roomy (byte_in (DIFF (r 31) b) b) R W (q 31) (DIFF b 16) ==> returns f R W (Mach q z c (p + 204) (veil (byte_in (DIFF (r 31) b) b) old h) nf vf) (D q old)" { assumption }
  have after "!q old x. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> D q old x ==> ?u b1 b2 m b3 b4 (a:num -> num). x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4 /\ still (byte_in (DIFF (r 31) b) b) (q 31) a old /\ (!i. 16 <= i ==> ~scratch i ==> u i = q i) /\ (!w e. (!i. 1 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))" { assumption }
  have mild "tame (byte_in (DIFF (r 31) b) b) h" { assumption }
  have full "roomy (byte_in (DIFF (r 31) b) b) R W (r 31) b" { assumption }
  have whole "b = 16 + DIFF b 16" { apply diff_spec; arith }
  have parted "roomy (byte_in (DIFF (r 31) b) b) R W (DIFF (r 31) 16) (DIFF b 16) /\ usable (byte_in (DIFF (r 31) b) b) R W (DIFF (r 31) 16) 16 /\ DIFF (r 31) 16 + 16 = r 31"
  { apply roomy_part "(byte_in (DIFF (r 31) b) b)" "R" "W" "r 31" "b" "16" "DIFF b 16" { assumption } { arith } { simp } }
  cases parted
  have under "DIFF (r 31) b + b = r 31" { unfold_at full [roomy_def]; have back "r 31 = b + DIFF (r 31) b" { apply diff_spec; assumption }; arith }
  have spot "roomy (byte_in (DIFF (r 31) b) b) R W (DIFF (r 31) 16) (DIFF b 16)" { assumption }; unfold_at spot [roomy_def]
  unfold_at full [roomy_def, usable_def]
  have open "!x. DIFF (r 31) b <= x ==> x < DIFF (r 31) b + b ==> (byte_in (DIFF (r 31) b) b) x /\ R x /\ W x" { assumption }
  have q31 "UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12) 31 = DIFF (r 31) 16" { simp [UPDATE_def] }
  have q30 "UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12) 30 = p + 12" { simp [UPDATE_def] }
  have calm "!i. ~(i = 30) ==> ~(i = 31) ==> UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12) i = r i"
  { intro; have a "~(i = 30)" { assumption }; have o "~(i = 31)" { assumption }; simp [UPDATE_def, a, o] }
  have soft "tame (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30))"
  { have each "!x. (byte_in (DIFF (r 31) b) b) x ==> h x < 256" { unfold_at mild [tame_def]; assumption }; unfold [tame_def]; intro; apply store_tame; apply each; assumption }
  have still_out "veil (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30)) h = store 8 h (DIFF (r 31) 16) (r 30)"
  { apply ext_eq; intro; cases "(byte_in (DIFF (r 31) b) b) x"
    { apply veil_in; assumption }
    { have out "veil (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30)) h x = h x" { apply veil_out; assumption }
      have far "store 8 h (DIFF (r 31) 16) (r 30) x = h x"
      { apply store_outside; cases "x < DIFF (r 31) 16" { left; assumption } { right; cases "DIFF (r 31) 16 + 8 <= x" { assumption } { have in "(byte_in (DIFF (r 31) b) b) x" { unfold [byte_in_def]; split >> arith }; absurd } } }
      rewrite [out, far] } }
  have cell "load 8 (store 8 h (DIFF (r 31) 16) (r 30)) (DIFF (r 31) 16) = r 30"
  { have flat "DIFF (r 31) 16 + 0 = DIFF (r 31) 16" { arith }
    have same "load 8 (store 8 h (DIFF (r 31) 16 + 0) (r 30)) (DIFF (r 31) 16 + 0) = r 30" { apply store_load_same { rewrite [reflexive] } { note caps read_limits; cases caps; have cap "octet_limit 8 = 18446744073709551616" { assumption }; rewrite [cap]; have max "WORD = 18446744073709551616" { simp [WORD_def] }; arith } }
    unfold_at same [flat]; assumption }
  apply wipe_all1 "f" "R" "W" "p" "r" "z" "c" "h" "nf" "vf" "P" "D (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) (store 8 h (DIFF (r 31) 16) (r 30))" "DIFF (r 31) b" "DIFF (r 31) 16" "t" "n"
  { assumption } { assumption } { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have all "(byte_in (DIFF (r 31) b) b) x /\ R x /\ W x" { apply open >> arith }; cases all; split >> assumption }
  { have ran "returns f R W (Mach (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) z c (p + 204) (veil (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30)) h) nf vf) (D (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) (store 8 h (DIFF (r 31) 16) (r 30)))"
    { apply body { assumption } { assumption } { assumption } { assumption } { rewrite [q31]; assumption } }
    unfold_at ran [still_out]; assumption }
  intro
  have found "?u b1 b2 m b3 b4 (a:num -> num). x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4 /\ still (byte_in (DIFF (r 31) b) b) ((UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) 31) a (store 8 h (DIFF (r 31) 16) (r 30)) /\ (!i. 16 <= i ==> ~scratch i ==> u i = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i) /\ (!w e. (!i. 1 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))"
  { apply after "(UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12))" "(store 8 h (DIFF (r 31) 16) (r 30))" "x" { assumption } { assumption } { assumption } { assumption } { assumption } }
  cases found
  have same "x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4" { assumption }
  have last "!w e. (!i. 1 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F)" { assumption }
  have held "!i. 16 <= i ==> ~scratch i ==> u i = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i" { assumption }
  have stay "still (byte_in (DIFF (r 31) b) b) ((UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) 31) a (store 8 h (DIFF (r 31) 16) (r 30))" { assumption }
  unfold_at stay [q31]
  exists "u"; exists "b1"; exists "b2"; exists "veil (byte_in (DIFF (r 31) b) b) a m"; exists "b3"; exists "b4"
  split { assumption }
  split { have one "u 31 = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) 31" { apply held { arith } { simp [scratch_def] } }; rewrite [one, q31, reflexive] }
  split
  { have one "load 8 (veil (byte_in (DIFF (r 31) b) b) a m) (DIFF (r 31) 16) = load 8 a (DIFF (r 31) 16)" { apply veil_cell; intro; unfold [byte_in_def]; split >> arith }
    have two "load 8 a (DIFF (r 31) 16) = load 8 (store 8 h (DIFF (r 31) 16) (r 30)) (DIFF (r 31) 16)" { apply cell_still "a" "(store 8 h (DIFF (r 31) 16) (r 30))" "(byte_in (DIFF (r 31) b) b)" "DIFF (r 31) 16" { assumption } { arith } }
    rewrite [one, two, cell] }
  intro
  have low "!i. 1 <= i ==> i < 16 ==> w i = 0" { assumption }
  have flat "!i. scratch i ==> w i = 0" { assumption }
  have w30 "w 30 = r 30" { assumption }
  have w31 "w 31 = r 31" { assumption }
  have others "!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i" { assumption }
  have zero "!y. DIFF (r 31) b <= y ==> y < r 31 ==> e y = 0" { assumption }
  have beyond "!y. y < DIFF (r 31) b \/ r 31 <= y ==> e y = veil (byte_in (DIFF (r 31) b) b) a m y" { assumption }
  apply last
  { intro; have which "i < 16 \/ scratch i" { assumption }; cases which { apply low >> assumption } { apply flat; assumption } }
  { assumption }
  { intro; cases "i = 30" { have at "i = 30" { assumption }; rewrite [at]; assumption }
    { cases "i = 31" { have at "i = 31" { assumption }; rewrite [at]; assumption }
      { have one "w i = u i" { apply others >> assumption }; have two "u i = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i" { apply held >> assumption }; have three "(UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i = r i" { apply calm >> assumption }; rewrite [one, two, three] } } }
  { intro; have in "(byte_in (DIFF (r 31) b) b) x'" { assumption }; unfold_at in [byte_in_def]; apply zero >> arith }
  { intro; have one "e x' = veil (byte_in (DIFF (r 31) b) b) a m x'"
    { apply beyond; cases "x' < DIFF (r 31) b" { left; assumption } { right; cases "r 31 <= x'" { assumption } { have in "(byte_in (DIFF (r 31) b) b) x'" { unfold [byte_in_def]; split >> arith }; absurd } } }
    have two "veil (byte_in (DIFF (r 31) b) b) a m x' = m x'" { apply veil_out; assumption }
    rewrite [one, two] }
qed

theorem wipe_join2: !f R W p r z c h nf vf P (D:(num -> num) -> (num -> num) -> mach -> bool) b t n.
  wiping2 f p n ==> p + 200 < WORD ==> n = SUC t ==> b = 32 * n ==>
  roomy (byte_in (DIFF (r 31) b) b) R W (r 31) b ==> tame (byte_in (DIFF (r 31) b) b) h ==> r 30 < WORD ==>
  (!q old. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> roomy (byte_in (DIFF (r 31) b) b) R W (q 31) (DIFF b 16) ==>
    returns f R W (Mach q z c (p + 200) (veil (byte_in (DIFF (r 31) b) b) old h) nf vf) (D q old)) ==>
  (!q old x. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> D q old x ==> ?u b1 b2 m b3 b4 (a:num -> num). x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4 /\ still (byte_in (DIFF (r 31) b) b) (q 31) a old /\ (!i. 16 <= i ==> ~scratch i ==> u i = q i) /\ (!w e. (!i. 2 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have body "!q old. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> roomy (byte_in (DIFF (r 31) b) b) R W (q 31) (DIFF b 16) ==> returns f R W (Mach q z c (p + 200) (veil (byte_in (DIFF (r 31) b) b) old h) nf vf) (D q old)" { assumption }
  have after "!q old x. q 31 = DIFF (r 31) 16 ==> q 30 = p + 12 ==> (!i. ~(i = 30) ==> ~(i = 31) ==> q i = r i) ==> tame (byte_in (DIFF (r 31) b) b) old ==> D q old x ==> ?u b1 b2 m b3 b4 (a:num -> num). x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4 /\ still (byte_in (DIFF (r 31) b) b) (q 31) a old /\ (!i. 16 <= i ==> ~scratch i ==> u i = q i) /\ (!w e. (!i. 2 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))" { assumption }
  have mild "tame (byte_in (DIFF (r 31) b) b) h" { assumption }
  have full "roomy (byte_in (DIFF (r 31) b) b) R W (r 31) b" { assumption }
  have whole "b = 16 + DIFF b 16" { apply diff_spec; arith }
  have parted "roomy (byte_in (DIFF (r 31) b) b) R W (DIFF (r 31) 16) (DIFF b 16) /\ usable (byte_in (DIFF (r 31) b) b) R W (DIFF (r 31) 16) 16 /\ DIFF (r 31) 16 + 16 = r 31"
  { apply roomy_part "(byte_in (DIFF (r 31) b) b)" "R" "W" "r 31" "b" "16" "DIFF b 16" { assumption } { arith } { simp } }
  cases parted
  have under "DIFF (r 31) b + b = r 31" { unfold_at full [roomy_def]; have back "r 31 = b + DIFF (r 31) b" { apply diff_spec; assumption }; arith }
  have spot "roomy (byte_in (DIFF (r 31) b) b) R W (DIFF (r 31) 16) (DIFF b 16)" { assumption }; unfold_at spot [roomy_def]
  unfold_at full [roomy_def, usable_def]
  have open "!x. DIFF (r 31) b <= x ==> x < DIFF (r 31) b + b ==> (byte_in (DIFF (r 31) b) b) x /\ R x /\ W x" { assumption }
  have q31 "UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12) 31 = DIFF (r 31) 16" { simp [UPDATE_def] }
  have q30 "UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12) 30 = p + 12" { simp [UPDATE_def] }
  have calm "!i. ~(i = 30) ==> ~(i = 31) ==> UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12) i = r i"
  { intro; have a "~(i = 30)" { assumption }; have o "~(i = 31)" { assumption }; simp [UPDATE_def, a, o] }
  have soft "tame (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30))"
  { have each "!x. (byte_in (DIFF (r 31) b) b) x ==> h x < 256" { unfold_at mild [tame_def]; assumption }; unfold [tame_def]; intro; apply store_tame; apply each; assumption }
  have still_out "veil (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30)) h = store 8 h (DIFF (r 31) 16) (r 30)"
  { apply ext_eq; intro; cases "(byte_in (DIFF (r 31) b) b) x"
    { apply veil_in; assumption }
    { have out "veil (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30)) h x = h x" { apply veil_out; assumption }
      have far "store 8 h (DIFF (r 31) 16) (r 30) x = h x"
      { apply store_outside; cases "x < DIFF (r 31) 16" { left; assumption } { right; cases "DIFF (r 31) 16 + 8 <= x" { assumption } { have in "(byte_in (DIFF (r 31) b) b) x" { unfold [byte_in_def]; split >> arith }; absurd } } }
      rewrite [out, far] } }
  have cell "load 8 (store 8 h (DIFF (r 31) 16) (r 30)) (DIFF (r 31) 16) = r 30"
  { have flat "DIFF (r 31) 16 + 0 = DIFF (r 31) 16" { arith }
    have same "load 8 (store 8 h (DIFF (r 31) 16 + 0) (r 30)) (DIFF (r 31) 16 + 0) = r 30" { apply store_load_same { rewrite [reflexive] } { note caps read_limits; cases caps; have cap "octet_limit 8 = 18446744073709551616" { assumption }; rewrite [cap]; have max "WORD = 18446744073709551616" { simp [WORD_def] }; arith } }
    unfold_at same [flat]; assumption }
  apply wipe_all2 "f" "R" "W" "p" "r" "z" "c" "h" "nf" "vf" "P" "D (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) (store 8 h (DIFF (r 31) 16) (r 30))" "DIFF (r 31) b" "DIFF (r 31) 16" "t" "n"
  { assumption } { assumption } { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have all "(byte_in (DIFF (r 31) b) b) x /\ R x /\ W x" { apply open >> arith }; cases all; split >> assumption }
  { have ran "returns f R W (Mach (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) z c (p + 200) (veil (byte_in (DIFF (r 31) b) b) (store 8 h (DIFF (r 31) 16) (r 30)) h) nf vf) (D (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) (store 8 h (DIFF (r 31) 16) (r 30)))"
    { apply body { assumption } { assumption } { assumption } { assumption } { rewrite [q31]; assumption } }
    unfold_at ran [still_out]; assumption }
  intro
  have found "?u b1 b2 m b3 b4 (a:num -> num). x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4 /\ still (byte_in (DIFF (r 31) b) b) ((UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) 31) a (store 8 h (DIFF (r 31) 16) (r 30)) /\ (!i. 16 <= i ==> ~scratch i ==> u i = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i) /\ (!w e. (!i. 2 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F))"
  { apply after "(UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12))" "(store 8 h (DIFF (r 31) 16) (r 30))" "x" { assumption } { assumption } { assumption } { assumption } { assumption } }
  cases found
  have same "x = Mach u b1 b2 (p + 12) (veil (byte_in (DIFF (r 31) b) b) a m) b3 b4" { assumption }
  have last "!w e. (!i. 2 <= i ==> i < 16 \/ scratch i ==> w i = 0) ==> w 0 = u 0 ==> w 1 = u 1 ==> (!i. 16 <= i ==> ~scratch i ==> w i = r i) ==> (!x. (byte_in (DIFF (r 31) b) b) x ==> e x = 0) ==> (!x. ~(byte_in (DIFF (r 31) b) b) x ==> e x = m x) ==> P (Mach w T T (r 30) e F F)" { assumption }
  have held "!i. 16 <= i ==> ~scratch i ==> u i = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i" { assumption }
  have stay "still (byte_in (DIFF (r 31) b) b) ((UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) 31) a (store 8 h (DIFF (r 31) 16) (r 30))" { assumption }
  unfold_at stay [q31]
  exists "u"; exists "b1"; exists "b2"; exists "veil (byte_in (DIFF (r 31) b) b) a m"; exists "b3"; exists "b4"
  split { assumption }
  split { have one "u 31 = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) 31" { apply held { arith } { simp [scratch_def] } }; rewrite [one, q31, reflexive] }
  split
  { have one "load 8 (veil (byte_in (DIFF (r 31) b) b) a m) (DIFF (r 31) 16) = load 8 a (DIFF (r 31) 16)" { apply veil_cell; intro; unfold [byte_in_def]; split >> arith }
    have two "load 8 a (DIFF (r 31) 16) = load 8 (store 8 h (DIFF (r 31) 16) (r 30)) (DIFF (r 31) 16)" { apply cell_still "a" "(store 8 h (DIFF (r 31) 16) (r 30))" "(byte_in (DIFF (r 31) b) b)" "DIFF (r 31) 16" { assumption } { arith } }
    rewrite [one, two, cell] }
  intro
  have low "!i. 2 <= i ==> i < 16 ==> w i = 0" { assumption }
  have flat "!i. scratch i ==> w i = 0" { assumption }
  have w30 "w 30 = r 30" { assumption }
  have w31 "w 31 = r 31" { assumption }
  have others "!i. 16 <= i ==> ~scratch i ==> ~(i = 30) ==> ~(i = 31) ==> w i = u i" { assumption }
  have zero "!y. DIFF (r 31) b <= y ==> y < r 31 ==> e y = 0" { assumption }
  have beyond "!y. y < DIFF (r 31) b \/ r 31 <= y ==> e y = veil (byte_in (DIFF (r 31) b) b) a m y" { assumption }
  apply last
  { intro; have which "i < 16 \/ scratch i" { assumption }; cases which { apply low >> assumption } { apply flat; assumption } }
  { assumption } { assumption }
  { intro; cases "i = 30" { have at "i = 30" { assumption }; rewrite [at]; assumption }
    { cases "i = 31" { have at "i = 31" { assumption }; rewrite [at]; assumption }
      { have one "w i = u i" { apply others >> assumption }; have two "u i = (UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i" { apply held >> assumption }; have three "(UPDATE (UPDATE r 31 (DIFF (r 31) 16)) 30 (p + 12)) i = r i" { apply calm >> assumption }; rewrite [one, two, three] } } }
  { intro; have in "(byte_in (DIFF (r 31) b) b) x'" { assumption }; unfold_at in [byte_in_def]; apply zero >> arith }
  { intro; have one "e x' = veil (byte_in (DIFF (r 31) b) b) a m x'"
    { apply beyond; cases "x' < DIFF (r 31) b" { left; assumption } { right; cases "r 31 <= x'" { assumption } { have in "(byte_in (DIFF (r 31) b) b) x'" { unfold [byte_in_def]; split >> arith }; absurd } } }
    have two "veil (byte_in (DIFF (r 31) b) b) a m x' = m x'" { apply veil_out; assumption }
    rewrite [one, two] }
qed

