theorem setup_vnum: !g. vlane 16 (vnum g) 0 = vnum g
proof
  intro; have zero "16 * 0 = 0" { arith }
  have size "load 16 (vbyte (vnum g)) 0 = load 16 (\i. MOD (g i) 256) 0"
  { apply load_same; intro; apply vnum_byte; arith }
  rewrite [vlane_def, zero, size]; rewrite [vnum_def]
qed

theorem setup_pair: !(g:num -> num) x y. g 0 = x ==> g 1 = y ==> x < WORD ==> y < WORD ==>
  vnum (wput 8 g) = x + WORD * y
proof
  intro
  have span "vlane 16 (vput 8 g) 0 = vput 8 g" { unfold [vput_def]; apply setup_vnum }
  have word "pow2 64 = WORD" { simp [pow2_64, WORD_def] }
  have wide "vlane 16 (vput 8 g) 0 = vlane 8 (vput 8 g) (2 * 0) + WORD * vlane 8 (vput 8 g) (2 * 0 + 1)"
  { apply lane_wide { arith } { simp [word] } }
  have low "vlane 8 (vput 8 g) 0 = MOD (g 0) (pow2 (8 * 8))" { apply vlane_vput; arith }
  have high "vlane 8 (vput 8 g) 1 = MOD (g 1) (pow2 (8 * 8))" { apply vlane_vput; arith }
  have z "2 * 0 = 0" { arith }
  have o "0 + 1 = 1" { arith }
  have a "MOD x WORD = x" { apply within_word; assumption }
  have b "MOD y WORD = y" { apply within_word; assumption }
  unfold_at wide [span, z, o, low, high, word, h1, h2, a, b]
  unfold_at h5 [vput_def]
  assumption
qed

theorem setup_broadcast: !x. x < WORD ==> lane_spread 3 x 0 0 = x + WORD * x
proof
  intro; have eight "pow2 3 = 8" { simp [pow2_num] }
  rewrite [lane_spread_def, eight, vput_def]
  apply setup_pair >> { assumption | simp }
qed

theorem setup_high_lane: !r d b. vget r d = vall (lane_spread 3 b 0 0) ==> b < WORD ==>
  wlane 8 (lanes r d) 1 = b
proof
  intro
  have get "wlane 8 (lanes r d) 1 = vlane 8 (lane_spread 3 b 0 0) 1"
  { apply wlane_vget { assumption } { arith } }
  have small "b < pow2 (8 * 8)" { simp [pow2_64, WORD_def]; unfold_at h2 [WORD_def]; assumption }
  rewrite [get]; apply spread_vlane { simp [pow2_num] } { arith } { assumption }
qed

theorem setup_put: !d n a b q f R W r z c p h nf vf P.
  f p = Wide (Wput 8 d n) ==> WADD p 4 = q ==> ~(n = 31) ==>
  r n = a ==> a < WORD ==> wlane 8 (lanes r d) 1 = b ==> b < WORD ==>
  returns f R W (Mach (setv r d (vall (a + WORD * b))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have read "aget 1 r n = a"
  { have small "MOD a WORD = a" { apply within_word; assumption }
    simp [aget_def, alim_def, h3, h4, small] }
  have size "wunit 8 = 8" { simp [wunit_def] }
  have first "DIV 8 (2 * 8) = 0" { arith }
  have value "vnum (wput 8 (\i. if i = 0 then a else wlane 8 (lanes r d) i)) = a + WORD * b"
  { apply setup_pair { simp } { simp [h6] } { assumption } { assumption } }
  apply enter "Wide (Wput 8 d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, size, first, read, h2, vall_set, value]
  assumption
qed

theorem setup_or: !x. x < WORD ==> BOR 0 x = x
proof
  intro; note b bor_disjoint "64" "x" "0"
  have ok "x < pow2 64" { rewrite [pow2_64]; unfold_at h1 [WORD_def]; assumption }
  have step "BOR (0 * pow2 64) x = 0 * pow2 64 + x"
  { apply b; conjs >> { assumption | { rewrite [pow2_64]; arith } | arith } }
  unfold_at step [arith_mult_0l]; arith
qed

theorem setup_mask: !d k rot bits x q f R W r z c p h nf vf P.
  f p = Ext (LogI 1 1 d 31 k rot bits) ==> WADD p 4 = q ==>
  amask 1 k rot bits = x ==> x < WORD ==>
  returns f R W (Mach (UPDATE r d x) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have none "aget 1 r 31 = 0" { simp [aget_def, alim_def, WORD_def] }
  have keep "BOR 0 x = x" { apply setup_or; assumption }
  have fits "MOD x WORD = x" { apply within_word; assumption }
  apply enter "Ext (LogI 1 1 d 31 k rot bits)" { assumption }
  rewrite [go_def, ago_def, alogic_def, none, h2, h3]
  simp [alog_def, aputsp_def, alim_def, keep, fits]
qed

theorem setup_digit: !t x k.
  (256 * (DIV k (256 * t) * x) + x) * t + MOD k t * x = k * x ==>
  MOD k t * x < t ==> x < 256 ==>
  MOD (DIV (k * x) t) 256 = x
proof
  intro
  have quotient "DIV (k * x) t = 256 * (DIV k (256 * t) * x) + x"
  { apply arith_div "k * x" "t" "256 * (DIV k (256 * t) * x) + x" "MOD k t * x" >> assumption }
  rewrite [quotient]
  apply arith_mod "256 * (DIV k (256 * t) * x) + x" "256" "DIV k (256 * t) * x" "x" >> { assumption | arith }
qed

theorem setup_repeat: !x t. x < 256 ==> t < 8 ==>
  MOD (DIV (72340172838076673 * x) (pow2 (8 * t))) 256 = x
proof
  intro; apply each_half "\j. MOD (DIV (72340172838076673 * x) (pow2 (8 * j))) 256 = x" "t" >>
    { assumption | { apply setup_digit >> { assumption | { simp [pow2_num] >> arith } } } }
qed

theorem setup_byte: !d x q f R W r z c p h nf vf P.
  f p = Wide (Wconst 1 0 14 x d) ==> WADD p 4 = q ==> x < 256 ==>
  returns f R W (Mach (setv r d (vall (lane_spread 0 x 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  apply step_fixed "1" "0" "14" "x" "d" "lane_spread 0 x 0 0" "q" { assumption } { assumption }
  { intro
    have a "MOD i 8 < 8" { arith }
    have b "MOD i 1 = 0" { arith }
    have c0 "DIV x 1 = x" { arith }
    have val "vbyte (lane_spread 0 x 0 0) i = MOD (DIV x (octet_limit (MOD i 1))) 256"
    { apply spread_digit "0" "1" { simp [pow2_zero] } { arith } { arith } }
    have raw "MOD (DIV (72340172838076673 * x) (pow2 (8 * MOD i 8))) 256 = x"
    { apply setup_repeat >> assumption }
    have ok "MOD x 256 = x" { apply byte_value; assumption }
    simp [val, b, octet_limit_def, c0, ok, wconst_def, wkind_def, raw] }
  { assumption }
qed

theorem setup_movz: !d x q f R W r z c p h nf vf P.
  f p = Movz d x ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d x) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Movz d x" { assumption }; rewrite [go_def, h2]; assumption
qed

theorem setup_high: !d hw x y q f R W r z c p h nf vf P.
  f p = Ext (Movw 1 2 d hw x) ==> WADD p 4 = q ==> ~(d = 31) ==>
  MOD (x * pow2 (16 * hw)) WORD = y ==>
  returns f R W (Mach (UPDATE r d y) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Ext (Movw 1 2 d hw x)" { assumption }
  rewrite [go_def, ago_def]; simp [aput_def, alim_def, h2, h3, h4]
qed

theorem setup_insert: !d hw x y q f R W r v z c p h nf vf P.
  f p = Ext (Movw 1 3 d hw x) ==> WADD p 4 = q ==> ~(d = 31) ==>
  MOD (ains (MOD v WORD) (16 * hw) 16 x) WORD = y ==>
  returns f R W (Mach (UPDATE r d y) z c q h nf vf) P ==>
  returns f R W (Mach (UPDATE r d v) z c p h nf vf) P
proof
  intro
  have old "aget 1 (UPDATE r d v) d = MOD v WORD" { simp [aget_def, alim_def, UPDATE_def] }
  have fresh "UPDATE (UPDATE r d v) d y = UPDATE r d y"
  { unfold [UPDATE_def]; apply ext_eq; intro; cases "x' = d" >> simp }
  apply enter "Ext (Movw 1 3 d hw x)" { assumption }
  rewrite [go_def, ago_def, old]; simp [aput_def, alim_def, h2, h3, h4, fresh]
qed

theorem setup_pc: !p q. p + 4 = q ==> q < WORD ==> WADD p 4 = q
proof
  intro; have eq "WADD p 4 = p + 4" { apply wadd_small >> arith }; rewrite [eq, h1]
qed

theorem setup_lookup: !v d x i.
  vget (setv v d (vall x)) i = (if i = d then vall x else vget v i)
proof
  intro; cases "i = d" { simp [h1, vget_own] }
  have other "vget (setv v d (vall x)) i = vget v i" { apply vget_other; assumption }
  simp [h1, other]
qed

theorem setup_scalar: !v d x j. j < 64 ==> setv v d x j = v j
proof intro; apply setv_other; left; arith qed

theorem setup_saved: !v d x j. 16 <= d ==> d < 32 ==> ~scratch j ==> setv v d x j = v j
proof
  intro; apply setv_other
  cases "j < 64 + 16 * d" { left; assumption }
  right; cases "64 + 16 * d + 16 <= j" { assumption }
  have hit "scratch j" { unfold [scratch_def]; split { arith } { right; split >> arith } }
  simp_at h3 [hit]
qed

theorem setup_early: !v d x j. 9 <= d ==> j < 9 ==> UPDATE v d x j = v j
proof intro; have diff "~(j = d)" { arith }; simp [UPDATE_def, diff] qed

theorem setup_late: !v d x j. d < 16 ==> 16 <= j ==> UPDATE v d x j = v j
proof intro; have diff "~(j = d)" { arith }; simp [UPDATE_def, diff] qed

theorem pack_setup: !f R W v z c p m nf vf post.
  p + 128 < WORD ==>
  f p = Movz 10 513 ==>
  f (p + 4) = Ext (Movw 1 3 10 1 2052) ==>
  f (p + 8) = Wide (Wdup 4 31 10) ==>
  f (p + 12) = Ext (Movw 1 2 13 2 34952) ==>
  f (p + 16) = Ext (Movw 1 3 13 3 34952) ==>
  f (p + 20) = Wide (Wdup 8 30 13) ==>
  f (p + 24) = Wide (Wconst 1 0 14 15 29) ==>
  f (p + 28) = Wide (Wconst 1 0 14 8 28) ==>
  f (p + 32) = Ext (LogI 1 1 9 31 0 5 48) ==>
  f (p + 36) = Movz 13 0 ==>
  f (p + 40) = Wide (Wdup 8 23 13) ==>
  f (p + 44) = Movz 13 4112 ==>
  f (p + 48) = Wide (Wput 8 23 13) ==>
  f (p + 52) = Movz 13 25940 ==>
  f (p + 56) = Ext (Movw 1 3 13 1 30308) ==>
  f (p + 60) = Ext (Movw 1 3 13 2 30036) ==>
  f (p + 64) = Ext (Movw 1 3 13 3 30580) ==>
  f (p + 68) = Wide (Wdup 8 24 13) ==>
  f (p + 72) = Movz 13 8481 ==>
  f (p + 76) = Ext (Movw 1 3 13 1 8224) ==>
  f (p + 80) = Ext (Movw 1 3 13 2 4112) ==>
  f (p + 84) = Wide (Wdup 8 25 13) ==>
  f (p + 88) = Movz 13 12850 ==>
  f (p + 92) = Ext (Movw 1 3 13 1 12850) ==>
  f (p + 96) = Ext (Movw 1 3 13 2 12593) ==>
  f (p + 100) = Ext (Movw 1 3 13 3 12336) ==>
  f (p + 104) = Wide (Wput 8 25 13) ==>
  f (p + 108) = Movz 13 30582 ==>
  f (p + 112) = Ext (Movw 1 3 13 1 30583) ==>
  f (p + 116) = Ext (Movw 1 3 13 2 30583) ==>
  f (p + 120) = Ext (Movw 1 3 13 3 30583) ==>
  f (p + 124) = Wide (Wdup 8 26 13) ==>
  (!u. pack_tables u ==> vget u 27 = vget v 27 ==>
    (!j. j < 9 ==> u j = v j) ==> (!j. 16 <= j ==> ~scratch j ==> u j = v j) ==>
    returns f R W (Mach u z c (p + 128) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  apply setup_movz "10" "513" "p + 4"
    { assumption } { apply setup_pc >> arith }
  apply setup_insert "10" "1" "2052" "134480385" "p + 8"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply step_dup "4" "31" "10" "2" "134480385" "p + 12"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [wunit_def, pow2_num] } { simp [UPDATE_def] } { simp [WORD_def] }
  apply setup_high "13" "2" "34952" "150117696929792" "p + 16"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, pow2_num] }
  apply setup_insert "13" "3" "34952" "9838263503687778304" "p + 20"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply step_dup "8" "30" "13" "3" "9838263503687778304" "p + 24"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [wunit_def, pow2_num] } { simp [UPDATE_def] } { simp [WORD_def] }
  apply setup_byte "29" "15" "p + 28"
    { assumption } { apply setup_pc >> arith }
    { simp }
  apply setup_byte "28" "8" "p + 32"
    { assumption } { apply setup_pc >> arith }
    { simp }
  apply setup_mask "9" "0" "5" "48" "578721382704613384" "p + 36"
    { assumption } { apply setup_pc >> arith }
    { simp [amask_def, arep_def, aesize_def, arot_def, alim_def, WORD_def, pow2_num] } { simp [WORD_def] }
  apply setup_movz "13" "0" "p + 40"
    { assumption } { apply setup_pc >> arith }
  apply step_dup "8" "23" "13" "3" "0" "p + 44"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [wunit_def, pow2_num] } { simp [UPDATE_def] } { simp [WORD_def] }
  apply setup_movz "13" "4112" "p + 48"
    { assumption } { apply setup_pc >> arith }
  apply setup_put "23" "13" "4112" "0" "p + 52"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [UPDATE_def] } { simp [WORD_def] }
    { apply setup_high_lane { simp [vget_upd, vget_own] } { simp [WORD_def] } } { simp [WORD_def] }
  apply setup_movz "13" "25940" "p + 56"
    { assumption } { apply setup_pc >> arith }
  apply setup_insert "13" "1" "30308" "1986291028" "p + 60"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_insert "13" "2" "30036" "129005623993684" "p + 64"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_insert "13" "3" "30580" "8607633793435854164" "p + 68"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply step_dup "8" "24" "13" "3" "8607633793435854164" "p + 72"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [wunit_def, pow2_num] } { simp [UPDATE_def] } { simp [WORD_def] }
  apply setup_movz "13" "8481" "p + 76"
    { assumption } { apply setup_pc >> arith }
  apply setup_insert "13" "1" "8224" "538976545" "p + 80"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_insert "13" "2" "4112" "17661444497697" "p + 84"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply step_dup "8" "25" "13" "3" "17661444497697" "p + 88"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [wunit_def, pow2_num] } { simp [UPDATE_def] } { simp [WORD_def] }
  apply setup_movz "13" "12850" "p + 92"
    { assumption } { apply setup_pc >> arith }
  apply setup_insert "13" "1" "12850" "842150450" "p + 96"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_insert "13" "2" "12593" "54087365308978" "p + 100"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_insert "13" "3" "12336" "3472329400067961394" "p + 104"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_put "25" "13" "3472329400067961394" "17661444497697" "p + 108"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [UPDATE_def] } { simp [WORD_def] }
    { apply setup_high_lane { simp [vget_upd, vget_own] } { simp [WORD_def] } } { simp [WORD_def] }
  apply setup_movz "13" "30582" "p + 112"
    { assumption } { apply setup_pc >> arith }
  apply setup_insert "13" "1" "30583" "2004318070" "p + 116"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_insert "13" "2" "30583" "131354989131638" "p + 120"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply setup_insert "13" "3" "30583" "8608480567731124086" "p + 124"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [WORD_def, ains_def, afield_def, pow2_num] }
  apply step_dup "8" "26" "13" "3" "8608480567731124086" "p + 128"
    { assumption } { apply setup_pc >> arith }
    { simp } { simp [wunit_def, pow2_num] } { simp [UPDATE_def] } { simp [WORD_def] }
  apply h34
  { unfold [pack_tables_def]; split
    { simp [setup_scalar, UPDATE_def] }
    { conjs >> { simp [setup_lookup, vget_upd, setup_broadcast, WORD_def] } } }
  { simp [setup_lookup, vget_upd] }
  { intro; have below "j < 64" { arith }; simp [setup_scalar, setup_early] }
  { intro; simp [setup_saved, setup_late] }
qed
