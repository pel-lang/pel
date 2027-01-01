theorem at_join_low: !a b. a < WORD ==> lane_at 3 (lane_join 3 a b 0) 0 0 = a
proof
  intro; have three "pow2 3 = 8" { simp [pow2_num] }
  have zero "8 * 0 = 0" { arith }
  unfold [lane_at_def, vlane_def]; rewrite [three, zero]
  have same "load 8 (vbyte (lane_join 3 a b 0)) 0 = load 8 (\j. MOD (DIV a (octet_limit (DIFF j 0))) 256) 0"
  { apply load_same; intro
    have go "vbyte (lane_join 3 a b 0) j = (if j < 8 then vbyte a j else vbyte b (DIFF j 8))" { apply join_byte; arith }
    have yes "(j < 8) = T" { have in "j < 8" { arith }; simp [in] }
    have e "DIFF j 0 = j" { diffs; arith }
    rewrite [go, yes, select_yes, e]; unfold [vbyte_def]; rewrite [reflexive] }
  rewrite [same, digits_all]; rewrite [octet_pow]
  have t "8 * 8 = 64" { arith }
  have top "pow2 64 = WORD" { unfold [WORD_def]; simp [pow2_num] }
  rewrite [t, top]; apply within_word; assumption
qed

theorem at_join_high: !a b. b < WORD ==> lane_at 3 (lane_join 3 a b 0) 1 0 = b
proof
  intro; have three "pow2 3 = 8" { simp [pow2_num] }
  have one "8 * 1 = 8" { arith }
  unfold [lane_at_def, vlane_def]; rewrite [three, one]
  have same "load 8 (vbyte (lane_join 3 a b 0)) 8 = load 8 (\j. MOD (DIV b (octet_limit (DIFF j 8))) 256) 8"
  { apply load_same; intro
    have go "vbyte (lane_join 3 a b 0) j = (if j < 8 then vbyte a j else vbyte b (DIFF j 8))" { apply join_byte; arith }
    have no "(j < 8) = F" { have out "~(j < 8)" { arith }; simp [out] }
    rewrite [go, no, select_no]; unfold [vbyte_def]; rewrite [reflexive] }
  rewrite [same, digits_all]; rewrite [octet_pow]
  have t "8 * 8 = 64" { arith }
  have top "pow2 64 = WORD" { unfold [WORD_def]; simp [pow2_num] }
  rewrite [t, top]; apply within_word; assumption
qed

theorem spread_digit: !s k x i. pow2 s = k ==> 0 < k ==> k * DIV i k + k <= 16 ==> vbyte (lane_spread s x 0 0) i = MOD (DIV x (octet_limit (MOD i k))) 256
proof
  intro; have size "pow2 s = k" { assumption }; have some "0 < k" { assumption }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have whole "k * DIV i k + MOD i k = i" { cases parts; arith }
  note go vput_byte "k" "\j. x" "DIV i k" "MOD i k"
  have g "vbyte (vput k (\i. x)) (k * DIV i k + MOD i k) = MOD (DIV x (octet_limit (MOD i k))) 256" { apply go >> assumption }
  unfold [lane_spread_def]; rewrite [size]; unfold_at g [whole]; assumption
qed

theorem spread_lane: !s t k n x y d. pow2 s = k ==> pow2 t = n ==> 0 < n ==> y < pow2 (8 * k) ==> d * k + k <= 16 ==>
  (!spot. spot < k ==> n * DIV (d * k + spot) n + n <= 16) ==>
  (!spot. spot < k ==> MOD (DIV x (octet_limit (MOD (d * k + spot) n))) 256 = MOD (DIV y (octet_limit spot)) 256) ==>
  lane_at s (lane_spread t x 0 0) d 0 = y
proof
  intro; have ek "pow2 s = k" { assumption }; have turn "k * d = d * k" { apply arith_mult_comm }
  have small "y < pow2 (8 * k)" { assumption }
  have same "load k (vbyte (lane_spread t x 0 0)) (d * k) = load k (\j. MOD (DIV y (octet_limit (DIFF j (d * k)))) 256) (d * k)"
  { apply load_same; intro
    have less "DIFF j (d * k) < k" { diffs; arith }
    have back "d * k + DIFF j (d * k) = j" { diffs; arith }
    have room "n * DIV (d * k + DIFF j (d * k)) n + n <= 16" { apply h6; assumption }
    have goal "MOD (DIV x (octet_limit (MOD (d * k + DIFF j (d * k)) n))) 256 = MOD (DIV y (octet_limit (DIFF j (d * k)))) 256" { apply h7; assumption }
    unfold_at room [back]; unfold_at goal [back]
    have go "vbyte (lane_spread t x 0 0) j = MOD (DIV x (octet_limit (MOD j n))) 256" { apply spread_digit >> assumption }
    rewrite [go]; assumption }
  have top "octet_limit k = pow2 (8 * k)" { apply octet_pow }
  unfold [lane_at_def, vlane_def]; rewrite [ek, turn, same]; rewrite [digits_all]; rewrite [top]
  apply arith_mod "y" "pow2 (8 * k)" "0" "y" >> { assumption | arith }
qed

theorem bits_other: !f s k n c c2 a b i. smooth f ==> pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> n = 1 \/ n = 2 \/ n = 4 \/ n = 8 ==> k * c = 16 ==> n * c2 = 16 ==> i * k + k <= 16 ==>
  lane_at s (lane_two n (bitw f 64) a b) i 0 = lane_at s (lane_two k (bitw f 64) a b) i 0
proof
  intro; have ek "pow2 s = k" { assumption }; have turn "k * i = i * k" { apply arith_mult_comm }
  unfold [lane_at_def, vlane_def]; rewrite [ek, turn]; apply load_same; intro
  have x "vbyte (lane_two n (bitw f 64) a b) j = bitw f 64 (vbyte a j) (vbyte b j)" { apply bits_two "f" "n" "c2" >> { assumption | arith } }
  have y "vbyte (lane_two k (bitw f 64) a b) j = bitw f 64 (vbyte a j) (vbyte b j)" { apply bits_two "f" "k" "c" >> { assumption | arith } }
  rewrite [x, y]
qed

theorem other_and: !s t k n c c2 a b i. pow2 s = k ==> pow2 t = n ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> n = 1 \/ n = 2 \/ n = 4 \/ n = 8 ==> k * c = 16 ==> n * c2 = 16 ==> i * k + k <= 16 ==>
  lane_at s (lane_and t a b 0) i 0 = lane_at s (lane_and s a b 0) i 0
proof
  intro; have ek "pow2 s = k" { assumption }; have en "pow2 t = n" { assumption }
  unfold [lane_and_def]; rewrite [ek, en, BAND_whole]; apply bits_other "and_bit" "s" "k" "n" "c" "c2" >> { apply smooth_and | assumption }
qed

theorem other_or: !s t k n c c2 a b i. pow2 s = k ==> pow2 t = n ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> n = 1 \/ n = 2 \/ n = 4 \/ n = 8 ==> k * c = 16 ==> n * c2 = 16 ==> i * k + k <= 16 ==>
  lane_at s (lane_or t a b 0) i 0 = lane_at s (lane_or s a b 0) i 0
proof
  intro; have ek "pow2 s = k" { assumption }; have en "pow2 t = n" { assumption }
  unfold [lane_or_def]; rewrite [ek, en, BOR_whole]; apply bits_other "or_bit" "s" "k" "n" "c" "c2" >> { apply smooth_or | assumption }
qed

theorem other_xor: !s t k n c c2 a b i. pow2 s = k ==> pow2 t = n ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> n = 1 \/ n = 2 \/ n = 4 \/ n = 8 ==> k * c = 16 ==> n * c2 = 16 ==> i * k + k <= 16 ==>
  lane_at s (lane_xor t a b 0) i 0 = lane_at s (lane_xor s a b 0) i 0
proof
  intro; have ek "pow2 s = k" { assumption }; have en "pow2 t = n" { assumption }
  unfold [lane_xor_def]; rewrite [ek, en, BXOR_whole]; apply bits_other "xor_bit" "s" "k" "n" "c" "c2" >> { apply smooth_xor | assumption }
qed

theorem each_1: !(P:num -> bool) j. P 0 ==> j < 1 ==> P j
proof intro; have e "j = 0" { arith }; rewrite [e]; assumption qed

theorem each_2: !(P:num -> bool) j. P 0 ==> P 1 ==> j < 2 ==> P j
proof intro; have which "j = 0 \/ j = 1" { arith }; cases which >> { rewrite [h4]; assumption } qed

theorem each_4: !(P:num -> bool) j. P 0 ==> P 1 ==> P 2 ==> P 3 ==> j < 4 ==> P j
proof intro; have which "j = 0 \/ j = 1 \/ j = 2 \/ j = 3" { arith }; cases which >> { rewrite [h6]; assumption } qed

theorem each_8: !(P:num -> bool) j. P 0 ==> P 1 ==> P 2 ==> P 3 ==> P 4 ==> P 5 ==> P 6 ==> P 7 ==> j < 8 ==> P j
proof intro; have which "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { arith }; cases which >> { rewrite [h10]; assumption } qed

theorem store_cut: !m n h a v. store (m + n) h a v = store n (store m h a v) (a + m) (DIV v (octet_limit m))
proof
  apply num_induct
  { intro; have e "0 + n = n" { arith }; have one "DIV v 1 = v" { arith }; rewrite [e, store_def, octet_limit_def, add_zero, one] }
  { intro; have e "SUC n + n' = SUC (n + n')" { arith }; have far "a + SUC n = a + 1 + n" { arith }
    rewrite [e, store_def, h1, digit_step, far] }
qed

theorem load_cut: !m n (g:num -> num) b. load (m + n) g b = load m g b + octet_limit m * load n g (b + m)
proof
  apply num_induct
  { intro; have e "0 + n = n" { arith }; rewrite [e, load_def, octet_limit_def, add_zero]; arith }
  { intro; have e "SUC n + n' = SUC (n + n')" { arith }; have far "b + SUC n = b + 1 + n" { arith }
    rewrite [e, load_def, h1, octet_limit_def, far]
    have m "256 * (octet_limit n * load n' g (b + 1 + n)) = 256 * octet_limit n * load n' g (b + 1 + n)" { apply arith_mult_assoc }
    arith }
qed

theorem octet_word: octet_limit 8 = WORD
proof simp [octet_pow, pow2_num, WORD_def] qed

theorem quad_load_halves: !(g:num -> num) b. load 16 g b = load 8 g b + WORD * load 8 g (b + 8)
proof
  intro; have e "8 + 8 = 16" { arith }; have go "load (8 + 8) g b = load 8 g b + octet_limit 8 * load 8 g (b + 8)" { apply load_cut }
  unfold_at go [e, octet_word]; assumption
qed

theorem quad_store_halves: !h a v x y. v = x + WORD * y ==> x < WORD ==> store 16 h a v = store 8 (store 8 h a x) (a + 8) y
proof
  intro; have e "8 + 8 = 16" { arith }
  have go "store (8 + 8) h a v = store 8 (store 8 h a v) (a + 8) (DIV v (octet_limit 8))" { apply store_cut }
  have high "DIV v WORD = y" { rewrite [h1]; unfold_at h2 [WORD_def]; unfold [WORD_def]; arith }
  have low "store 8 h a v = store 8 h a x"
  { apply store_same; intro
    have some "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { arith }
    rewrite [h1]; unfold_at h2 [WORD_def]
    cases some >> { rewrite [h4, octet_pow, WORD_def]; simp [pow2_num]; arith } }
  unfold_at go [e, octet_word, high, low]; assumption
qed

theorem lane_and_turn: !s a b c. lane_and s a b c = lane_and s b a c
proof intro; unfold [lane_and_def, lane_two_def]; have turn "!i. BAND (vlane (pow2 s) a i) (vlane (pow2 s) b i) = BAND (vlane (pow2 s) b i) (vlane (pow2 s) a i)" { intro; apply band_comm }; rewrite [turn] qed

theorem lane_or_turn: !s a b c. lane_or s a b c = lane_or s b a c
proof intro; unfold [lane_or_def, lane_two_def]; have turn "!i. BOR (vlane (pow2 s) a i) (vlane (pow2 s) b i) = BOR (vlane (pow2 s) b i) (vlane (pow2 s) a i)" { intro; apply bor_comm }; rewrite [turn] qed

theorem lane_xor_turn: !s a b c. lane_xor s a b c = lane_xor s b a c
proof intro; unfold [lane_xor_def, lane_two_def]; have turn "!i. BXOR (vlane (pow2 s) a i) (vlane (pow2 s) b i) = BXOR (vlane (pow2 s) b i) (vlane (pow2 s) a i)" { intro; apply bxor_comm }; rewrite [turn] qed

theorem lane_whole: !w c f z. 0 < w ==> w * c = 16 ==> (!i. w * i + w <= 16 ==> vlane w z i = f i) ==> !i. i < 16 ==> vbyte (vput w f) i = vbyte z i
proof
  intro
  have room "w * DIV i w + w <= 16" { apply lane_room "w" "c" "i" >> assumption }
  have d "i = w * DIV i w + MOD i w /\ MOD i w < w" { apply div_mod; assumption }
  have at "w * DIV i w + MOD i w = i" { arith }
  have low "MOD i w < w" { arith }
  have go "vbyte (vput w f) (w * DIV i w + MOD i w) = MOD (DIV (f (DIV i w)) (octet_limit (MOD i w))) 256" { apply vput_byte >> assumption }
  have own "vlane w z (DIV i w) = f (DIV i w)" { apply h3; assumption }
  have back "MOD (DIV (load w (vbyte z) (w * DIV i w)) (octet_limit (MOD i w))) 256 = vbyte z (w * DIV i w + MOD i w)" { apply load_digit { assumption } { intro; apply vbyte_small } }
  have same "load w (vbyte z) (w * DIV i w) = f (DIV i w)" { have o "vlane w z (DIV i w) = f (DIV i w)" { assumption }; unfold_at o [vlane_def]; assumption }
  have last "MOD (DIV (f (DIV i w)) (octet_limit (MOD i w))) 256 = vbyte z i" { have b "MOD (DIV (load w (vbyte z) (w * DIV i w)) (octet_limit (MOD i w))) 256 = vbyte z (w * DIV i w + MOD i w)" { assumption }; unfold_at b [same, at]; assumption }
  have first "vbyte (vput w f) i = MOD (DIV (f (DIV i w)) (octet_limit (MOD i w))) 256" { have b "vbyte (vput w f) (w * DIV i w + MOD i w) = MOD (DIV (f (DIV i w)) (octet_limit (MOD i w))) 256" { assumption }; unfold_at b [at]; assumption }
  rewrite [first, last]
qed

theorem step_grow: !g u s k w c v d n a j z q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wgrow g 1 v d n) ==> WADD p 4 = q ==> pow2 s = k ==> 2 * k = w ==> 0 < w ==> w * c = 16 ==> wsize v = k ==> DIFF v (8 * k) = 0 ==> g * DIV 8 k = j ==>
  (!i. w * i + w <= 16 ==> k * (j + i) + k <= 16) ==>
  (!i. w * i + w <= 16 ==> vlane w z i = vlane k a (j + i)) ==>
  vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall z)) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have two "2 * k = w" { assumption }
  have size "wsize v = k" { assumption }
  have by "DIFF v (8 * k) = 0" { assumption }
  have from "g * DIV 8 k = j" { assumption }
  have inside "!i. w * i + w <= 16 ==> k * (j + i) + k <= 16" { assumption }
  have own "!i. w * i + w <= 16 ==> vlane w z i = vlane k a (j + i)" { assumption }
  have one "!x. x * 1 = x" { intro; arith }
  have same "setv r d (\i. MOD (wput w (\i. wlane k (lanes r n) (j + i)) i) 256) = setv r d (vall z)"
  { apply setv_same; intro
    have go "!i. i < 16 ==> vbyte (vput w (\i. wlane k (lanes r n) (j + i))) i = vbyte z i"
    { apply lane_whole "w" "c" { assumption } { assumption } { intro
        have x "vlane w z i' = vlane k a (j + i')" { apply own; assumption }
        have y "wlane k (lanes r n) (j + i') = vlane k a (j + i')" { apply wlane_vget { assumption } { apply inside; assumption } }
        rewrite [x, y] } }
    have here "vbyte (vput w (\i. wlane k (lanes r n) (j + i))) i = vbyte z i" { apply go; assumption }
    have byte "vbyte (vnum (wput w (\i. wlane k (lanes r n) (j + i)))) i = MOD (wput w (\i. wlane k (lanes r n) (j + i)) i) 256" { apply vnum_byte; assumption }
    have both "MOD (wput w (\i. wlane k (lanes r n) (j + i)) i) 256 = vbyte z i" { have b "vbyte (vput w (\i. wlane k (lanes r n) (j + i))) i = vbyte z i" { assumption }; unfold_at b [vput_def, byte]; assumption }
    have yes "(i < 16) = T" { simp }
    unfold [vall_def]; rewrite [yes, select_yes, both] }
  apply enter "Wide (Wgrow g 1 v d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wex_def, reflexive, select_yes, size, by, pow2_zero, one, two, from, pc, same]; assumption
qed

theorem step_grow_shift: !g t k w c v d n a j z u q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wgrow g 1 v d n) ==> WADD p 4 = q ==> pow2 t = w ==> 2 * k = w ==> 0 < w ==> w * c = 16 ==> wsize v = k ==> DIFF v (8 * k) = u ==> g * DIV 8 k = j ==>
  (!i. w * i + w <= 16 ==> k * (j + i) + k <= 16) ==>
  (!i. w * i + w <= 16 ==> vlane w z i = vlane k a (j + i)) ==>
  vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_left u t z 0 0))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have width "pow2 t = w" { assumption }
  have two "2 * k = w" { assumption }
  have size "wsize v = k" { assumption }
  have shift "DIFF v (8 * k) = u" { assumption }
  have from "g * DIV 8 k = j" { assumption }
  have inside "!i. w * i + w <= 16 ==> k * (j + i) + k <= 16" { assumption }
  have own "!i. w * i + w <= 16 ==> vlane w z i = vlane k a (j + i)" { assumption }
  have fold "!f. vnum (wput w f) = vput w f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput w (\i. wlane k (lanes r n) (j + i) * pow2 u) = lane_left u t z 0 0"
  { unfold [lane_left_def]; rewrite [width]
    apply vput_same "w" "c" { assumption } { assumption } { intro
      have x "vlane w z i = vlane k a (j + i)" { apply own; assumption }
      have y "wlane k (lanes r n) (j + i) = vlane k a (j + i)" { apply wlane_vget { assumption } { apply inside; assumption } }
      rewrite [x, y] } }
  apply enter "Wide (Wgrow g 1 v d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wex_def, reflexive, select_yes, size, shift, two, from, vall_set, fold, same, pc]; assumption
qed

theorem step_not: !d n a q f R W r z c p h nf vf P.
  f p = Wide (Wnot d n) ==> WADD p 4 = q ==> vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_sub 0 (lane_spread 0 255 0 0) a 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have unit "pow2 0 = 1" { rewrite [pow2_zero] }
  have once "8 * 1 = 8" { arith }
  have eight "pow2 8 = 256" { simp [pow2_num] }
  have same "setv r d (\i. MOD (DIFF 255 (MOD (lanes r n i) 256)) 256) = setv r d (vall (lane_sub 0 (lane_spread 0 255 0 0) a 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have small "vbyte a i < 256" { apply vbyte_small }
    have ones "vbyte (lane_spread 0 255 0 0) i = 255"
    { unfold [lane_spread_def]; rewrite [unit]
      have at "1 * i + 0 = i" { arith }
      have go "vbyte (vput 1 (\i. 255)) i = 255" { have raw "vbyte (vput 1 (\i. 255)) (1 * i + 0) = MOD (DIV 255 (octet_limit 0)) 256" { apply vput_byte "1" "\i. 255" "i" "0" >> arith }; unfold_at raw [at, octet_limit_def]; assumption }
      rewrite [go] }
    have go "vbyte (lane_two 1 (\x y. x + DIFF (pow2 8) y) (lane_spread 0 255 0 0) a) i = MOD (255 + DIFF (pow2 8) (vbyte a i)) 256" { have raw "vbyte (lane_two 1 (\x y. x + DIFF (pow2 8) y) (lane_spread 0 255 0 0) a) i = MOD (vbyte (lane_spread 0 255 0 0) i + DIFF (pow2 8) (vbyte a i)) 256" { apply byte_two "\x y. x + DIFF (pow2 8) y"; assumption }; unfold_at raw [ones]; assumption }
    have yes "(i < 16) = T" { simp }
    have low "MOD (vbyte a i) 256 = vbyte a i" { arith }
    unfold [vall_def, lane_sub_def]; rewrite [unit, once, yes, select_yes, x, low, go]; rewrite [eight]; diffs; arith }
  apply enter "Wide (Wnot d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, pc, same]; assumption
qed

theorem step_out: !d n v q f R W r z c p h nf vf P.
  f p = Vector (Vfmovx d n) ==> WADD p 4 = q ==> vget r n = vall v ==>
  returns f R W (Mach (UPDATE r d (lane_at 3 v 0 0)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have own "dget r n = lane_at 3 v 0 0" { have g "dget r n = vlane 8 v 0" { apply low_lane; assumption }; have e "pow2 3 = 8" { simp [pow2_num] }; unfold [lane_at_def]; rewrite [e, g] }
  apply enter "Vector (Vfmovx d n)" { assumption }
  rewrite [go_def, vgo_def, pc, own]; assumption
qed

theorem step_out_word: !d n v q f R W r z c p h nf vf P.
  f p = Wide (Wfmovw d n) ==> WADD p 4 = q ==> vget r n = vall v ==> ~(d = 31) ==>
  returns f R W (Mach (UPDATE r d (lane_at 2 v 0 0)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have four "pow2 2 = 4" { simp [pow2_num] }
  have none "(d = 31) = F" { simp }
  have own "wlane 4 (lanes r n) 0 = lane_at 2 v 0 0" { unfold [lane_at_def]; rewrite [four]; apply wlane_vget { assumption } { arith } }
  have wide "alim 1 = WORD" { unfold [alim_def]; simp }
  have small "lane_at 2 v 0 0 < 4294967296" { apply lane_limit; simp [pow2_num] }
  have fits "MOD (lane_at 2 v 0 0) WORD = lane_at 2 v 0 0" { apply within_word; unfold [WORD_def]; arith }
  apply enter "Wide (Wfmovw d n)" { assumption }
  rewrite [go_def, wgo_def, aput_def, none, select_no, wide, own, fits, pc]; assumption
qed

theorem step_in: !d n a q f R W r z c p h nf vf P.
  f p = Vector (Vfmovd d n) ==> WADD p 4 = q ==> r n = a ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 a 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have own "r n = a" { assumption }
  have same "setv r d (dput a) = setv r d (vall (lane_join 3 a 0 0))"
  { apply setv_same; intro
    have go "vbyte (lane_join 3 a 0 0) i = (if i < 8 then vbyte a i else vbyte 0 (DIFF i 8))" { apply join_byte; assumption }
    have yes "(i < 16) = T" { simp }
    have e "vbyte a i = MOD (DIV a (pow2 (8 * i))) 256" { unfold [vbyte_def]; rewrite [octet_pow] }
    unfold [vall_def, dput_def]; rewrite [yes, select_yes, go, zero_byte, e] }
  apply enter "Vector (Vfmovd d n)" { assumption }
  rewrite [go_def, vgo_def, pc, own, same]; assumption
qed

theorem step_set: !d x a v q f R W r z c p h nf vf P.
  f p = Wide (Wput 8 d x) ==> WADD p 4 = q ==> r x = a ==> ~(x = 31) ==> vget r d = vall v ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 a (lane_at 3 v 1 0) 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have own "r x = a" { assumption }
  have none "(x = 31) = F" { simp }
  have size "wunit 8 = 8" { unfold [wunit_def]; simp }
  have place "DIV 8 (2 * 8) = 0" { arith }
  have wide "alim 1 = WORD" { unfold [alim_def]; simp }
  have three "pow2 3 = 8" { simp [pow2_num] }
  have top "wlane 8 (lanes r d) 1 = vlane 8 v 1" { apply wlane_vget { assumption } { arith } }
  have same "setv r d (\i. MOD (wput 8 (\i. if i = 0 then MOD a WORD else wlane 8 (lanes r d) i) i) 256) = setv r d (vall (lane_join 3 a (lane_at 3 v 1 0) 0))"
  { apply setv_same; intro
    have go "vbyte (lane_join 3 a (lane_at 3 v 1 0) 0) i = (if i < 8 then vbyte a i else vbyte (lane_at 3 v 1 0) (DIFF i 8))" { apply join_byte; assumption }
    have yes "(i < 16) = T" { simp }
    unfold [vall_def]; rewrite [yes, select_yes, go]
    cases "i < 8"
    { have low "MOD (wput 8 (\i. if i = 0 then MOD a WORD else wlane 8 (lanes r d) i) i) 256 = vbyte a i" { apply wput_low { assumption } { simp } }
      simp [low] }
    { have q1 "DIV i 8 = 1" { apply arith_div "i" "8" "1" "DIFF i 8" >> { diffs; arith } }
      have m1 "MOD i 8 = DIFF i 8" { apply arith_mod "i" "8" "1" "DIFF i 8" >> { diffs; arith } }
      have no "(1 = 0) = F" { simp }
      have twice "!x. MOD (MOD x 256) 256 = MOD x 256" { intro; arith }
      unfold [wput_def, vbyte_def, lane_at_def]; rewrite [q1, m1, no, select_no, top, three, twice, octet_pow]; simp } }
  apply enter "Wide (Wput 8 d x)" { assumption }
  rewrite [go_def, wgo_def, wset_def, size, place, aget_def, none, select_no, own, wide, pc, same]; assumption
qed

theorem spread_low: !s k c m x. pow2 s = k ==> 0 < k ==> k * c = 16 ==> pow2 (8 * k) = m ==> lane_spread s x 0 0 = lane_spread s (MOD x m) 0 0
proof
  intro; have e "pow2 s = k" { assumption }; have t "pow2 (8 * k) = m" { assumption }
  have some "0 < m" { have raw "0 < pow2 (8 * k)" { apply pow2_pos }; unfold_at raw [t]; assumption }
  unfold [lane_spread_def]; rewrite [e]; apply vput_mod "k" "c" { assumption } { assumption } { intro; rewrite [t]
    have a "x = m * DIV x m + MOD x m /\ MOD x m < m" { apply div_mod; assumption }
    have b "MOD (MOD x m) m = MOD x m" { apply table_small; arith }; rewrite [b] }
qed

theorem half_vload: !t (h:num -> num) a v. (!j. j < 8 ==> h (a + j) < 256) ==> load 8 h a = v ==> !g. setv g t (\i. if i < 8 then h (a + i) else 0) = setv g t (vall (lane_join 3 v 0 0))
proof
  intro; apply setv_same; intro
  have whole "load 8 h a = v" { assumption }
  have back "v = load 8 h a" { rewrite [whole] }
  have go "vbyte (lane_join 3 v 0 0) i = (if i < 8 then vbyte v i else vbyte 0 (DIFF i 8))" { apply join_byte; assumption }
  have yes "(i < 16) = T" { simp }
  unfold [vall_def]; rewrite [yes, select_yes, go]
  cases "i < 8"
  { have low "vbyte v i = h (a + i)" { rewrite [back]; unfold [vbyte_def]; apply load_digit >> assumption }; simp [low] }
  { have none "vbyte 0 (DIFF i 8) = 0" { apply zero_byte }; simp [none] }
qed

theorem half_vstore: !(r:num -> num) n v (h:num -> num) a i. vget r n = vall v ==> 8 * i + 8 <= 16 ==> store 8 h a (wlane 8 (lanes r n) i) = store 8 h a (lane_at 3 v i 0)
proof
  intro; have three "pow2 3 = 8" { simp [pow2_num] }
  have go "wlane 8 (lanes r n) i = vlane 8 v i" { apply wlane_vget >> assumption }
  unfold [lane_at_def]; rewrite [go, three]
qed

theorem whole_vload: !t (h:num -> num) a v. (!j. j < 16 ==> h (a + j) < 256) ==> load 16 h a = v ==> !g. setv g t (\i. if i < 16 then h (a + i) else 0) = setv g t (vall v)
proof intro; have whole "load 16 h a = v" { assumption }; have back "v = load 16 h a" { rewrite [whole] }; rewrite [back]; apply vload; assumption qed

theorem step_mem_in: !y k t n a v q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wmem 1 k t n a R W r z c p h nf vf ==> ~(n = 31) ==> a + k <= WORD ==> (!j. j < k ==> R (a + j)) ==>
  (!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)) ==>
  returns f R W (Mach (setv r t (vall v)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wmem 1 k t n a R W r z c p h nf vf" { assumption }
  have got "!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)" { assumption }
  have ok "aok R r n a k" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wmem_def, one, select_yes, wload_def, ok, pc, got]; assumption
qed

theorem step_mem_out: !y k t n a g q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wmem 0 k t n a R W r z c p h nf vf ==> ~(n = 31) ==> a + k <= WORD ==> (!j. j < k ==> W (a + j)) ==>
  store k h a (wlane k (lanes r t) 0) = g ==>
  returns f R W (Mach r z c q g nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wmem 0 k t n a R W r z c p h nf vf" { assumption }
  have got "store k h a (wlane k (lanes r t) 0) = g" { assumption }
  have ok "aok W r n a k" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have zero "(0 = 1) = F" { simp; arith }
  apply enter "y" { assumption }
  rewrite [word, wmem_def, zero, select_no, wstore_def, ok, select_yes, pc, got]; assumption
qed

theorem both_spans: !k a e (Q:num -> bool). a + k = e ==> (!j. j < k ==> Q (a + j)) ==> (!j. j < k ==> Q (e + j)) ==> !j. j < 2 * k ==> Q (a + j)
proof
  intro; have next "a + k = e" { assumption }
  have back "e = a + k" { rewrite [next] }
  cases "j < k" { apply h2; assumption }
  { have there "e + DIFF j k = a + j" { rewrite [back]; diffs; arith }; have some "Q (e + DIFF j k)" { apply h3; diffs; arith }; unfold_at some [there]; assumption }
qed

theorem step_two_in: !y k t u n a e v w q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wpair 1 k t u n a R W r z c p h nf vf ==> ~(n = 31) ==> a + k = e ==> e + k <= WORD ==>
  (!j. j < k ==> R (a + j)) ==> (!j. j < k ==> R (e + j)) ==>
  (!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)) ==>
  (!g. setv g u (\i. if i < k then h (e + i) else 0) = setv g u (vall w)) ==>
  returns f R W (Mach (setv (setv r t (vall v)) u (vall w)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wpair 1 k t u n a R W r z c p h nf vf" { assumption }
  have low "!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)" { assumption }
  have next "a + k = e" { assumption }
  have high "!g. setv g u (\i. if i < k then h (a + (k + i)) else 0) = setv g u (vall w)"
  { have raw "!g. setv g u (\i. if i < k then h (e + i) else 0) = setv g u (vall w)" { assumption }
    have there "!i. a + (k + i) = e + i" { intro; arith }
    rewrite [there]; assumption }
  have all "!j. j < 2 * k ==> R (a + j)" { apply both_spans "k" "a" "e" >> assumption }
  have ok "aok R r n a (2 * k)" { unfold [aok_def]; split { left; assumption } { split { arith } { assumption } } }
  have one "(1 = 1) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wpair_def, one, select_yes, ok, low, high, pc]; assumption
qed

theorem step_two_out: !y k t u n a e g q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wpair 0 k t u n a R W r z c p h nf vf ==> ~(n = 31) ==> a + k = e ==> e + k <= WORD ==>
  (!j. j < k ==> W (a + j)) ==> (!j. j < k ==> W (e + j)) ==>
  store k (store k h a (wlane k (lanes r t) 0)) e (wlane k (lanes r u) 0) = g ==>
  returns f R W (Mach r z c q g nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wpair 0 k t u n a R W r z c p h nf vf" { assumption }
  have next "a + k = e" { assumption }
  have got "store k (store k h a (wlane k (lanes r t) 0)) e (wlane k (lanes r u) 0) = g" { assumption }
  have all "!j. j < 2 * k ==> W (a + j)" { apply both_spans "k" "a" "e" >> assumption }
  have ok "aok W r n a (2 * k)" { unfold [aok_def]; split { left; assumption } { split { arith } { assumption } } }
  have zero "(0 = 1) = F" { simp; arith }
  apply enter "y" { assumption }
  rewrite [word, wpair_def, zero, select_no, ok, select_yes, next, got, pc]; assumption
qed

theorem word_wq: !l t n i b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> WADD b (16 * i) = a ==>
  go (Wide (Wq l t n i)) R W r z c p h nf vf = wmem l 16 t n a R W r z c p h nf vf
proof intro; have own "r n = b" { assumption }; have at "WADD b (16 * i) = a" { assumption }; rewrite [go_def, wgo_def, own, at] qed

theorem word_wqnear: !l t n i b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> WADD b (wsign 9 i) = a ==>
  go (Wide (Wqnear l t n i)) R W r z c p h nf vf = wmem l 16 t n a R W r z c p h nf vf
proof intro; have own "r n = b" { assumption }; have at "WADD b (wsign 9 i) = a" { assumption }; rewrite [go_def, wgo_def, own, at] qed

theorem word_ws: !l t n i b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> WADD b (8 * i) = a ==>
  go (Wide (Ws 3 l t n i)) R W r z c p h nf vf = wmem l 8 t n a R W r z c p h nf vf
proof intro; have three "pow2 3 = 8" { simp [pow2_num] }; have own "r n = b" { assumption }; have at "WADD b (8 * i) = a" { assumption }; rewrite [go_def, wgo_def, three, own, at] qed

theorem word_wsnear: !l t n i b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> WADD b (wsign 9 i) = a ==>
  go (Wide (Wsnear 3 l t n i)) R W r z c p h nf vf = wmem l 8 t n a R W r z c p h nf vf
proof intro; have three "pow2 3 = 8" { simp [pow2_num] }; have own "r n = b" { assumption }; have at "WADD b (wsign 9 i) = a" { assumption }; rewrite [go_def, wgo_def, three, own, at] qed

theorem word_wtwin: !s k l t u n i b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> pow2 (s + 2) = k ==> WADD b (MOD (wsign 7 i * k) WORD) = a ==>
  go (Wide (Wtwin s l t u n i)) R W r z c p h nf vf = wpair l k t u n a R W r z c p h nf vf
proof intro; have size "pow2 (s + 2) = k" { assumption }; have own "r n = b" { assumption }; have at "WADD b (MOD (wsign 7 i * k) WORD) = a" { assumption }; rewrite [go_def, wgo_def, size, own, at] qed

theorem word_wqfar: !l t n m o x b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> aget 1 r m = x ==> WADD b (MOD (x * pow2 (4 * o)) WORD) = a ==>
  go (Wide (Wqfar l t n m o)) R W r z c p h nf vf = wmem l 16 t n a R W r z c p h nf vf
proof intro; have own "r n = b" { assumption }; have by "aget 1 r m = x" { assumption }; have at "WADD b (MOD (x * pow2 (4 * o)) WORD) = a" { assumption }; rewrite [go_def, wgo_def, own, by, at] qed

theorem word_wsfar: !l t n m o x b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> aget 1 r m = x ==> WADD b (MOD (x * pow2 (3 * o)) WORD) = a ==>
  go (Wide (Wsfar 3 l t n m o)) R W r z c p h nf vf = wmem l 8 t n a R W r z c p h nf vf
proof intro; have three "pow2 3 = 8" { simp [pow2_num] }; have own "r n = b" { assumption }; have by "aget 1 r m = x" { assumption }; have at "WADD b (MOD (x * pow2 (3 * o)) WORD) = a" { assumption }; rewrite [go_def, wgo_def, three, own, by, at] qed

theorem word_vldr: !k t n m x b a R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> r m = x ==> WADD b x = a ==> ~(n = 31) ==> a + k <= WORD ==> (!j. j < k ==> R (a + j)) ==>
  go (Vector (Vldr k t n m)) R W r z c p h nf vf = wmem 1 k t n a R W r z c p h nf vf
proof
  intro; have own "r n = b" { assumption }; have by "r m = x" { assumption }; have at "WADD b x = a" { assumption }
  have near "!i. i < k ==> WADD a i = a + i" { intro; apply wadd_small >> arith }
  have may "(!i. i < k ==> R (WADD a i)) = T" { have in "!i. i < k ==> R (WADD a i)" { intro; have e "WADD a i = a + i" { apply near; assumption }; rewrite [e]; apply h6; assumption }; simp [in] }
  have ok "aok R r n a k" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have same "setv r t (\i. if i < k then h (WADD a i) else 0) = setv r t (\i. if i < k then h (a + i) else 0)" { apply setv_same; intro; cases "i < k" { have e "WADD a i = a + i" { apply near; assumption }; simp [e] } { simp } }
  have one "(1 = 1) = T" { simp }
  rewrite [go_def, vgo_def, own, by, at, wmem_def, one, select_yes, wload_def, ok, may, same]
qed

theorem half_put: !v w (r:num -> num) n (h:num -> num) a. vget r n = vall v ==> lane_at 3 v 0 0 = w ==> store 8 h a (wlane 8 (lanes r n) 0) = store 8 h a w
proof intro; have go "store 8 h a (wlane 8 (lanes r n) 0) = store 8 h a (lane_at 3 v 0 0)" { apply half_vstore { assumption } { arith } }; have low "lane_at 3 v 0 0 = w" { assumption }; rewrite [go, low] qed

theorem half_puts: !v w x y (r:num -> num) t u (h:num -> num) a e. vget r t = vall v ==> vget r u = vall w ==> lane_at 3 v 0 0 = x ==> lane_at 3 w 0 0 = y ==>
  store 8 (store 8 h a (wlane 8 (lanes r t) 0)) e (wlane 8 (lanes r u) 0) = store 8 (store 8 h a x) e y
proof intro; have go "store 8 h a (wlane 8 (lanes r t) 0) = store 8 h a x" { apply half_put "v" "x" "r" "t" >> assumption }; rewrite [go]; apply half_put "w" "y" "r" "u" >> assumption qed

theorem whole_puts: !v w (r:num -> num) t u (h:num -> num) a e. vget r t = vall v ==> vget r u = vall w ==>
  store 16 (store 16 h a (wlane 16 (lanes r t) 0)) e (wlane 16 (lanes r u) 0) = store 16 (store 16 h a v) e w
proof intro; have go "store 16 h a (wlane 16 (lanes r t) 0) = store 16 h a v" { apply vstore; assumption }; rewrite [go]; apply vstore; assumption qed

theorem step_moved_in: !y k t n a m v q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wmoved 1 k t 0 n a m R W r z c p h nf vf ==> ~(n = 31) ==> a + k <= WORD ==> (!j. j < k ==> R (a + j)) ==>
  (!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)) ==>
  returns f R W (Mach (UPDATE (setv r t (vall v)) n m) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wmoved 1 k t 0 n a m R W r z c p h nf vf" { assumption }
  have got "!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)" { assumption }
  have ok "aok R r n a k" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wmoved_def, one, select_yes, ok, pc, got]; assumption
qed

theorem step_moved_out: !y k t lane n a m g q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wmoved 0 k t lane n a m R W r z c p h nf vf ==> ~(n = 31) ==> a + k <= WORD ==> (!j. j < k ==> W (a + j)) ==>
  store k h a (wlane k (lanes r t) lane) = g ==>
  returns f R W (Mach (UPDATE r n m) z c q g nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wmoved 0 k t lane n a m R W r z c p h nf vf" { assumption }
  have got "store k h a (wlane k (lanes r t) lane) = g" { assumption }
  have ok "aok W r n a k" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have zero "(0 = 1) = F" { simp; arith }
  apply enter "y" { assumption }
  rewrite [word, wmoved_def, zero, select_no, ok, select_yes, pc, got]; assumption
qed

theorem step_both_in: !y k t u n a m e v w q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wpaired 1 k t u n a m R W r z c p h nf vf ==> ~(n = 31) ==> a + k = e ==> e + k <= WORD ==>
  (!j. j < k ==> R (a + j)) ==> (!j. j < k ==> R (e + j)) ==>
  (!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)) ==>
  (!g. setv g u (\i. if i < k then h (e + i) else 0) = setv g u (vall w)) ==>
  returns f R W (Mach (UPDATE (setv (setv r t (vall v)) u (vall w)) n m) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wpaired 1 k t u n a m R W r z c p h nf vf" { assumption }
  have low "!g. setv g t (\i. if i < k then h (a + i) else 0) = setv g t (vall v)" { assumption }
  have next "a + k = e" { assumption }
  have high "!g. setv g u (\i. if i < k then h (a + (k + i)) else 0) = setv g u (vall w)"
  { have raw "!g. setv g u (\i. if i < k then h (e + i) else 0) = setv g u (vall w)" { assumption }
    have there "!i. a + (k + i) = e + i" { intro; arith }
    rewrite [there]; assumption }
  have all "!j. j < 2 * k ==> R (a + j)" { apply both_spans "k" "a" "e" >> assumption }
  have ok "aok R r n a (2 * k)" { unfold [aok_def]; split { left; assumption } { split { arith } { assumption } } }
  have one "(1 = 1) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wpaired_def, one, select_yes, ok, low, high, pc]; assumption
qed

theorem step_both_out: !y k t u n a m e g q f R W r z c p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z c p h nf vf = wpaired 0 k t u n a m R W r z c p h nf vf ==> ~(n = 31) ==> a + k = e ==> e + k <= WORD ==>
  (!j. j < k ==> W (a + j)) ==> (!j. j < k ==> W (e + j)) ==>
  store k (store k h a (wlane k (lanes r t) 0)) e (wlane k (lanes r u) 0) = g ==>
  returns f R W (Mach (UPDATE r n m) z c q g nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z c p h nf vf = wpaired 0 k t u n a m R W r z c p h nf vf" { assumption }
  have next "a + k = e" { assumption }
  have got "store k (store k h a (wlane k (lanes r t) 0)) e (wlane k (lanes r u) 0) = g" { assumption }
  have all "!j. j < 2 * k ==> W (a + j)" { apply both_spans "k" "a" "e" >> assumption }
  have ok "aok W r n a (2 * k)" { unfold [aok_def]; split { left; assumption } { split { arith } { assumption } } }
  have zero "(0 = 1) = F" { simp; arith }
  apply enter "y" { assumption }
  rewrite [word, wpaired_def, zero, select_no, ok, select_yes, next, got, pc]; assumption
qed

theorem word_wmove_before: !s k l t n i b e R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> pow2 s = k ==> WADD b (wsign 9 i) = e ==>
  go (Wide (Wmove s l 1 t n i)) R W r z c p h nf vf = wmoved l k t 0 n e e R W r z c p h nf vf
proof intro; have own "r n = b" { assumption }; have size "pow2 s = k" { assumption }; have at "WADD b (wsign 9 i) = e" { assumption }; have yes "(1 = 1) = T" { simp }; rewrite [go_def, wgo_def, size, own, at, yes, select_yes] qed

theorem word_wmove_after: !s k l t n i b d e R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> pow2 s = k ==> WADD b (wsign 9 i) = e ==> b = d ==>
  go (Wide (Wmove s l 0 t n i)) R W r z c p h nf vf = wmoved l k t 0 n d e R W r z c p h nf vf
proof intro; have own "r n = b" { assumption }; have size "pow2 s = k" { assumption }; have at "WADD b (wsign 9 i) = e" { assumption }; have there "b = d" { assumption }; have no "(0 = 1) = F" { simp; arith }; rewrite [go_def, wgo_def, size, own, at, no, select_no]; rewrite [there] qed

theorem word_stlane: !lane m t n b u a e R W (r:num -> num) z c p (h:num -> num) nf vf.
  r n = b ==> (if m = 31 then 8 else r m) = u ==> b = a ==> WADD b u = e ==>
  go (Wide (Wstlane lane m t n)) R W r z c p h nf vf = wmoved 0 8 t lane n a e R W r z c p h nf vf
proof
  intro; have own "r n = b" { assumption }
  have by "(if m = 31 then 8 else r m) = u" { assumption }
  have at "WADD b u = e" { assumption }
  have there "b = a" { assumption }
  rewrite [go_def, wgo_def, by, own, at]; rewrite [there]
qed

theorem word_wtwins_before: !s k l t u n i b e R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> pow2 (s + 2) = k ==> WADD b (MOD (wsign 7 i * k) WORD) = e ==>
  go (Wide (Wtwins s l 1 t u n i)) R W r z c p h nf vf = wpaired l k t u n e e R W r z c p h nf vf
proof intro; have own "r n = b" { assumption }; have size "pow2 (s + 2) = k" { assumption }; have at "WADD b (MOD (wsign 7 i * k) WORD) = e" { assumption }; have yes "(1 = 1) = T" { simp }; rewrite [go_def, wgo_def, size, own, at, yes, select_yes] qed

theorem word_wtwins_after: !s k l t u n i b d e R W (r:num -> num) z c p (h:num -> num) nf vf. r n = b ==> pow2 (s + 2) = k ==> WADD b (MOD (wsign 7 i * k) WORD) = e ==> b = d ==>
  go (Wide (Wtwins s l 0 t u n i)) R W r z c p h nf vf = wpaired l k t u n d e R W r z c p h nf vf
proof intro; have own "r n = b" { assumption }; have size "pow2 (s + 2) = k" { assumption }; have at "WADD b (MOD (wsign 7 i * k) WORD) = e" { assumption }; have there "b = d" { assumption }; have no "(0 = 1) = F" { simp; arith }; rewrite [go_def, wgo_def, size, own, at, no, select_no]; rewrite [there] qed

theorem step_land: !s k c d n m a b q f R W r z c2 p h nf vf P.
  f p = Wide (Wlogic 0 0 d n m) ==> WADD p 4 = q ==> pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_and s a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 s = k" { assumption }
  have value "lane_and s a b 0 = lane_two k (bitw and_bit 64) a b" { unfold [lane_and_def]; rewrite [size, BAND_whole] }
  have same "setv r d (\i. MOD (wlogic 0 0 (MOD (lanes r d i) 256) (MOD (lanes r n i) 256) (MOD (lanes r m i) 256)) 256) = setv r d (vall (lane_and s a b 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have s "!v. MOD (vbyte v i) 256 = vbyte v i" { intro; unfold [vbyte_def]; arith }
    have go "vbyte (lane_two k (bitw and_bit 64) a b) i = bitw and_bit 64 (vbyte a i) (vbyte b i)" { apply bits_two "and_bit" "k" "c" { apply smooth_and } { assumption } { assumption } { assumption } }
    have cut "MOD (bitw and_bit 64 (vbyte a i) (vbyte b i)) 256 = bitw and_bit 64 (vbyte a i) (vbyte b i)" { apply bitw_same "and_bit" "1" { apply smooth_and } { simp [pow2_num] } { arith } { apply vbyte_small } { apply vbyte_small } }
    have yes "(i < 16) = T" { simp }
    have form "!w u v. wlogic 0 0 w u v = BAND u v" { intro; simp [wlogic_def] }
    unfold [vall_def]; rewrite [value, x, y, s, form, yes, select_yes, go, BAND_whole, cut] }
  apply enter "Wide (Wlogic 0 0 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, pc, same]; assumption
qed

theorem step_lxor: !s k c d n m a b q f R W r z c2 p h nf vf P.
  f p = Wide (Wlogic 1 0 d n m) ==> WADD p 4 = q ==> pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_xor s a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 s = k" { assumption }
  have value "lane_xor s a b 0 = lane_two k (bitw xor_bit 64) a b" { unfold [lane_xor_def]; rewrite [size, BXOR_whole] }
  have same "setv r d (\i. MOD (wlogic 1 0 (MOD (lanes r d i) 256) (MOD (lanes r n i) 256) (MOD (lanes r m i) 256)) 256) = setv r d (vall (lane_xor s a b 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have s "!v. MOD (vbyte v i) 256 = vbyte v i" { intro; unfold [vbyte_def]; arith }
    have go "vbyte (lane_two k (bitw xor_bit 64) a b) i = bitw xor_bit 64 (vbyte a i) (vbyte b i)" { apply bits_two "xor_bit" "k" "c" { apply smooth_xor } { assumption } { assumption } { assumption } }
    have cut "MOD (bitw xor_bit 64 (vbyte a i) (vbyte b i)) 256 = bitw xor_bit 64 (vbyte a i) (vbyte b i)" { apply bitw_same "xor_bit" "1" { apply smooth_xor } { simp [pow2_num] } { arith } { apply vbyte_small } { apply vbyte_small } }
    have yes "(i < 16) = T" { simp }
    have form "!w u v. wlogic 1 0 w u v = BXOR u v" { intro; simp [wlogic_def] }
    unfold [vall_def]; rewrite [value, x, y, s, form, yes, select_yes, go, BXOR_whole, cut] }
  apply enter "Wide (Wlogic 1 0 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, pc, same]; assumption
qed

define only p y = \a. if a = p then y else Undefined;

theorem moves_on: !p. ~(WADD p 4 = p)
proof
  intro; unfold_at h1 [WADD_def]
  cases "p < WORD" { unfold_at h2 [WORD_def]; unfold_at h1 [WORD_def]; arith }
  { have pos "0 < WORD" { unfold [WORD_def]; arith }; note m div_mod "p + 4" "WORD"; arith }
qed

theorem stays_put: !f R W s t. reaches f R W s t ==> !r z c p h nf vf. s = Mach r z c p h nf vf ==> f p = Undefined ==> t = s
proof
  apply reaches_induct
  { intro; rewrite [reflexive] }
  { intro
    have none "f p = Undefined" { assumption }; have start "s = Mach r z c p h nf vf" { assumption }
    have same "step s f R W = Mach r z c p h nf vf" { rewrite [start, step_def, none, go_def] }
    have go "t = step s f R W" { apply h1 "r" "z" "c" "p" "h" "nf" "vf" >> assumption }
    rewrite [go, same]; rewrite [start] }
qed

theorem goes_first: !f R W s t. reaches f R W s t ==> reaches f R W s t /\ (t = s \/ reaches f R W (step s f R W) t)
proof
  apply reaches_induct
  { intro; split { apply reaches_rule1 } { left; rewrite [reflexive] } }
  { intro; have more "reaches f R W (step s f R W) t" { cases h1; assumption }
    split { apply reaches_rule2; assumption } { right; assumption } }
qed

theorem after_one: !y q R W r z c p h nf vf u (w:num -> num).
  go y R W r z c p h nf vf = Mach u z c (WADD p 4) h nf vf ==> WADD p 4 = q ==>
  returns (only p y) R W (Mach r z c p h nf vf) (\t. t = Mach w z c q h nf vf) ==> u = w
proof
  intro; unfold_at h3 [returns_def]
  have next "WADD p 4 = q" { assumption }
  have on "go y R W r z c p h nf vf = Mach u z c (WADD p 4) h nf vf" { assumption }
  have here "only p y p = y" { unfold [only_def]; simp }
  have step1 "step (Mach r z c p h nf vf) (only p y) R W = Mach u z c q h nf vf" { rewrite [step_def, here, on, next] }
  have off "~(q = p)" { note m moves_on "p"; unfold_at m [next]; assumption }
  have quiet "only p y q = Undefined" { unfold [only_def]; simp [off] }
  have end "t = Mach w z c q h nf vf" { assumption }
  note first goes_first "only p y" "R" "W" "Mach r z c p h nf vf" "t"
  have two "t = Mach r z c p h nf vf \/ reaches (only p y) R W (Mach u z c q h nf vf) t" { note m first; unfold_at m [step1]; conjs; assumption }
  cases two
  { have bad "Mach w z c q h nf vf = Mach r z c p h nf vf" { have turn "Mach w z c q h nf vf = t" { rewrite [end] }; rewrite [turn]; assumption }
    simp_at bad [mach_Mach_inj]; absurd }
  { note still stays_put "only p y" "R" "W" "Mach u z c q h nf vf" "t"
    have done "t = Mach u z c q h nf vf" { apply still "u" "z" "c" "q" "h" "nf" "vf" >> { assumption | rewrite [reflexive] } }
    have both "Mach u z c q h nf vf = Mach w z c q h nf vf" { have turn "Mach u z c q h nf vf = t" { rewrite [done] }; rewrite [turn]; assumption }
    simp_at both [mach_Mach_inj]; assumption }
qed

theorem lanes_below: !(r:num -> num) d f v. setv r d (\i. MOD (f i) 256) = setv r d (vall v) ==>
  setv r d (\i. MOD (if i < 8 then f i else 0) 256) = setv r d (vall (lane_join 3 (lane_at 3 v 0 0) 0 0))
proof
  intro
  have same "setv r d (\i. MOD (f i) 256) = setv r d (vall v)" { assumption }
  have each "!i. i < 16 ==> MOD (f i) 256 = vbyte v i"
  { intro; have yes "(i < 16) = T" { simp }
    have one "lanes (setv r d (\i. MOD (f i) 256)) d i = MOD (f i) 256" { note go setv_lane "r" "d" "\i. MOD (f i) 256" "i"; apply go; assumption }
    have two "lanes (setv r d (vall v)) d i = vall v i" { apply setv_lane; assumption }
    have three "vall v i = vbyte v i" { unfold [vall_def]; rewrite [yes, select_yes] }
    note a one; unfold_at a [same, two, three]; rewrite [h3] }
  have half "!g. setv g d (\i. if i < 8 then vbyte v i else 0) = setv g d (vall (lane_join 3 (lane_at 3 v 0 0) 0 0))"
  { have go "!g. setv g d (\i. if i < 8 then vbyte v (0 + i) else 0) = setv g d (vall (lane_join 3 (lane_at 3 v 0 0) 0 0))"
    { apply half_vload "d" "vbyte v" "0" "lane_at 3 v 0 0"
      { intro; unfold [vbyte_def]; arith }
      { have eight "pow2 3 = 8" { simp [pow2_num] }; have none "8 * 0 = 0" { arith }; unfold [lane_at_def, vlane_def]; rewrite [eight, none] } }
    have near "!i. 0 + i = i" { intro; arith }
    note g go; unfold_at g [near]; assumption }
  have turn "setv r d (\i. MOD (if i < 8 then f i else 0) 256) = setv r d (\i. if i < 8 then vbyte v i else 0)"
  { apply setv_same; intro; cases "i < 8" { have e "MOD (f i) 256 = vbyte v i" { apply each; assumption }; simp [e] } { simp } }
  rewrite [turn, half]
qed

theorem step_low: !x y d v q f R W r z c p h nf vf P.
  f p = x ==> WADD p 4 = q ==> (?f. go (Wide y) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go x R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf) ==>
  (!g Q. g p = Wide y ==> returns g R W (Mach (setv r d (vall v)) z c q h nf vf) Q ==> returns g R W (Mach r z c p h nf vf) Q) ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 (lane_at 3 v 0 0) 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have code "f p = x" { assumption }; have pc "WADD p 4 = q" { assumption }
  have whole "go (Wide y) R W r z c p h nf vf = Mach (setv r d (\i. MOD (f' i) 256)) z c (WADD p 4) h nf vf" { have w "go (Wide y) R W r z c p h nf vf = wset r d f' z c p h nf vf" { assumption }; rewrite [w, wset_def] }
  have low "go x R W r z c p h nf vf = wset r d (\i. if i < 8 then f' i else 0) z c p h nf vf" { assumption }
  have same "setv r d (\i. MOD (f' i) 256) = setv r d (vall v)"
  { apply after_one "Wide y" "q" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" { assumption } { assumption }
    { apply h5 { unfold [only_def]; simp } { apply leave; rewrite [reflexive] } } }
  have half "setv r d (\i. MOD (if i < 8 then f' i else 0) 256) = setv r d (vall (lane_join 3 (lane_at 3 v 0 0) 0 0))" { apply lanes_below; assumption }
  apply enter "x" { assumption }
  rewrite [low, wset_def, half, pc]; assumption
qed

theorem below_0: !u o e d n m R W (r:num -> num) z c p (h:num -> num) nf vf.
  ?f. go (Wide (Wthree u o e d n m)) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go (Wide (Wlow 0 u o e d n m)) R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf
proof intro; rewrite [go_def]; rewrite [wgo_def]; exists "wgroup 0 u o e (lanes r d) (lanes r n) (lanes r m)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem below_1: !u e d n m R W (r:num -> num) z c p (h:num -> num) nf vf.
  ?f. go (Wide (Wlogic u e d n m)) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go (Wide (Wlow 1 u 0 e d n m)) R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf
proof intro; rewrite [go_def]; rewrite [wgo_def]; exists "wgroup 1 u 0 e (lanes r d) (lanes r n) (lanes r m)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem below_2: !d n R W (r:num -> num) z c p (h:num -> num) nf vf.
  ?f. go (Wide (Wnot d n)) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go (Wide (Wlow 2 0 0 0 d n 0)) R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf
proof intro; rewrite [go_def]; rewrite [wgo_def]; exists "wgroup 2 0 0 0 (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem below_3: !d n R W (r:num -> num) z c p (h:num -> num) nf vf.
  ?f. go (Wide (Wcnt d n)) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go (Wide (Wlow 3 0 0 0 d n 0)) R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf
proof intro; rewrite [go_def]; rewrite [wgo_def]; exists "wgroup 3 0 0 0 (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem below_4: !u o e d n R W (r:num -> num) z c p (h:num -> num) nf vf.
  ?f. go (Wide (Wrev u o e d n)) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go (Wide (Wlow 4 u o e d n 0)) R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf
proof intro; rewrite [go_def]; rewrite [wgo_def]; exists "wgroup 4 u o e (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem below_5: !u e d n R W (r:num -> num) z c p (h:num -> num) nf vf.
  ?f. go (Wide (Wsign u e d n)) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go (Wide (Wlow 5 u 0 e d n 0)) R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf
proof intro; rewrite [go_def]; rewrite [wgo_def]; exists "wgroup 5 u 0 e (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem below_6: !u o v d n R W (r:num -> num) z c p (h:num -> num) nf vf.
  ?f. go (Wide (Wshift u o v d n)) R W r z c p h nf vf = wset r d f z c p h nf vf /\ go (Wide (Wlow 6 u o v d n 0)) R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf
proof intro; rewrite [go_def]; rewrite [wgo_def]; exists "wgroup 6 u o v (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem step_fixed: !b o k e d v q f R W r z c p h nf vf P.
  f p = Wide (Wconst b o k e d) ==> WADD p 4 = q ==> (!i. i < 16 ==> (if i < 8 * (b + 1) then wconst o k e i else 0) = vbyte v i) ==>
  returns f R W (Mach (setv r d (vall v)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have each "!i. i < 16 ==> (if i < 8 * (b + 1) then wconst o k e i else 0) = vbyte v i" { assumption }
  have same "setv r d (\i. MOD (if i < 8 * (b + 1) then wconst o k e i else 0) 256) = setv r d (vall v)"
  { apply setv_same; intro; have yes "(i < 16) = T" { simp }; have one "(if i < 8 * (b + 1) then wconst o k e i else 0) = vbyte v i" { apply each; assumption }
    have small "MOD (vbyte v i) 256 = vbyte v i" { unfold [vbyte_def]; arith }
    unfold [vall_def]; rewrite [one, small, yes, select_yes] }
  apply enter "Wide (Wconst b o k e d)" { assumption }
  rewrite [go_def, wgo_def, wset_def, same, pc]; assumption
qed

theorem step_orr: !k e d v a q f R W r z c p h nf vf P.
  f p = Wide (Worr k e d) ==> WADD p 4 = q ==> (!i. i < 16 ==> wconst 0 k e i = vbyte v i) ==> vget r d = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_or 0 a v 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have each "!i. i < 16 ==> wconst 0 k e i = vbyte v i" { assumption }
  have same "setv r d (\i. MOD (BOR (MOD (lanes r d i) 256) (wconst 0 k e i)) 256) = setv r d (vall (lane_or 0 a v 0))"
  { apply setv_same; intro
    have yes "(i < 16) = T" { simp }
    have one "wconst 0 k e i = vbyte v i" { apply each; assumption }
    have x "lanes r d i = vbyte a i" { apply vget_byte >> assumption }
    have small "MOD (vbyte a i) 256 = vbyte a i" { unfold [vbyte_def]; arith }
    have out "vbyte (lane_two 1 BOR a v) i = MOD (BOR (vbyte a i) (vbyte v i)) 256" { apply byte_two; assumption }
    unfold [vall_def, lane_or_def]; rewrite [yes, select_yes, one, x, small, pow2_zero, out] }
  apply enter "Wide (Worr k e d)" { assumption }
  rewrite [go_def, wgo_def, wset_def, same, pc]; assumption
qed

theorem step_halves: !d n a x y w q f R W r z c p h nf vf P.
  f p = Wide (Whalves d n) ==> WADD p 4 = q ==> vget r n = vall a ==> lane_at 3 a 0 0 = x ==> lane_at 3 a 1 0 = y ==> MOD (x + y) WORD = w ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 w 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }; have eight "pow2 3 = 8" { simp [pow2_num] }
  have own "!i. i * 8 + 8 <= 16 ==> wlane 8 (lanes r n) i = lane_at 3 a i 0" { intro; unfold [lane_at_def]; rewrite [eight]; apply wlane_vget >> { assumption | arith } }
  have x0 "wlane 8 (lanes r n) 0 = x" { have e "wlane 8 (lanes r n) 0 = lane_at 3 a 0 0" { apply own; arith }; rewrite [e]; assumption }
  have y0 "wlane 8 (lanes r n) 1 = y" { have e "wlane 8 (lanes r n) 1 = lane_at 3 a 1 0" { apply own; arith }; rewrite [e]; assumption }
  have sum "MOD (x + y) WORD = w" { assumption }
  have same "setv r d (\i. MOD (dput w i) 256) = setv r d (vall (lane_join 3 w 0 0))"
  { apply setv_same; intro; have yes "(i < 16) = T" { simp }
    have go "vbyte (lane_join 3 w 0 0) i = (if i < 8 then vbyte w i else vbyte 0 (DIFF i 8))" { apply join_byte; assumption }
    have none "vbyte 0 (DIFF i 8) = 0" { apply zero_byte }
    have small "MOD (vbyte w i) 256 = vbyte w i" { unfold [vbyte_def]; arith }
    unfold [vall_def]; rewrite [dput_byte, yes, select_yes, go, none]; cases "i < 8" { simp [small] } { simp } }
  apply enter "Wide (Whalves d n)" { assumption }
  rewrite [go_def, wgo_def, x0, y0, sum, wset_def, same, pc]; assumption
qed

theorem each_byte: !(P:num -> bool) i. P 0 ==> P 1 ==> P 2 ==> P 3 ==> P 4 ==> P 5 ==> P 6 ==> P 7 ==> P 8 ==> P 9 ==> P 10 ==> P 11 ==> P 12 ==> P 13 ==> P 14 ==> P 15 ==> i < 16 ==> P i
proof
  intro; cases "i < 8"
  { have which "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { arith }; cases which >> { rewrite [h19]; assumption } }
  { have which "i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15" { arith }; cases which >> { rewrite [h19]; assumption } }
qed

theorem lane_word: !v i. lane_at 3 v i 0 < WORD
proof intro; unfold [WORD_def]; apply lane_limit; simp [pow2_num] qed

theorem lane_high: !s t k w m v i d. pow2 s = k ==> pow2 t = w ==> w = 2 * k ==> pow2 (8 * k) = m ==> d = i * 2 + 1 ==>
  lane_at s v d 0 = DIV (lane_at t v i 0) m
proof
  intro; unfold [lane_at_def]; rewrite [h1, h2]
  have cut "pow2 (8 * k) = m" { assumption }
  have some "0 < m" { have l "0 < pow2 (8 * k)" { apply pow2_pos }; unfold_at l [cut]; assumption }
  have small "vlane k v (2 * i) < m" { have l "vlane k v (2 * i) < pow2 (8 * k)" { apply vlane_small }; unfold_at l [cut]; assumption }
  have whole "vlane w v i = vlane k v (2 * i) + m * vlane k v (2 * i + 1)" { apply lane_wide >> assumption }
  have at "d = 2 * i + 1" { arith }
  rewrite [whole, at]
  have done "DIV (vlane k v (2 * i) + m * vlane k v (2 * i + 1)) m = vlane k v (2 * i + 1)" { apply arith_div "vlane k v (2 * i) + m * vlane k v (2 * i + 1)" "m" "vlane k v (2 * i + 1)" "vlane k v (2 * i)" >> { assumption | arith | ring [] } }
  rewrite [done]
qed

theorem step_long: !g o e d n m k w c j a b (z:num -> num) q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wlong g 1 o e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> 2 * k = w ==> 0 < w ==> w * c = 16 ==> g * DIV 8 k = j ==>
  (!i. w * i + w <= 16 ==> k * (j + i) + k <= 16) ==>
  vget r n = vall a ==> vget r m = vall b ==>
  (!i. w * i + w <= 16 ==> MOD (wlong 1 o (8 * k) (wlane w (lanes r d) i) (wlane w (lanes r n) i) (vlane k a (j + i)) (vlane k b (j + i))) (pow2 (8 * w)) = MOD (z i) (pow2 (8 * w))) ==>
  returns f R W (Mach (setv r d (vall (vput w z))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have size "wbyte e = k" { assumption }
  have two "2 * k = w" { assumption }
  have from "g * DIV 8 k = j" { assumption }
  have inside "!i. w * i + w <= 16 ==> k * (j + i) + k <= 16" { assumption }
  have each "!i. w * i + w <= 16 ==> MOD (wlong 1 o (8 * k) (wlane w (lanes r d) i) (wlane w (lanes r n) i) (vlane k a (j + i)) (vlane k b (j + i))) (pow2 (8 * w)) = MOD (z i) (pow2 (8 * w))" { assumption }
  have same "setv r d (\i. MOD (wput w (\i. wlong 1 o (8 * k) (wlane w (lanes r d) i) (wlane w (lanes r n) i) (wlane k (lanes r n) (j + i)) (wlane k (lanes r m) (j + i))) i) 256) = setv r d (vall (vput w z))"
  { apply setv_same; intro
    have go "!i. i < 16 ==> wput w (\i. wlong 1 o (8 * k) (wlane w (lanes r d) i) (wlane w (lanes r n) i) (wlane k (lanes r n) (j + i)) (wlane k (lanes r m) (j + i))) i = wput w z i"
    { apply wput_mod "w" "c" { assumption } { assumption } { intro
        have x "wlane k (lanes r n) (j + i') = vlane k a (j + i')" { apply wlane_vget { assumption } { apply inside; assumption } }
        have y "wlane k (lanes r m) (j + i') = vlane k b (j + i')" { apply wlane_vget { assumption } { apply inside; assumption } }
        rewrite [x, y]; apply each; assumption } }
    have here "wput w (\i. wlong 1 o (8 * k) (wlane w (lanes r d) i) (wlane w (lanes r n) i) (wlane k (lanes r n) (j + i)) (wlane k (lanes r m) (j + i))) i = wput w z i" { apply go; assumption }
    have byte "vbyte (vnum (wput w z)) i = MOD (wput w z i) 256" { apply vnum_byte; assumption }
    have yes "(i < 16) = T" { simp }
    unfold [vall_def, vput_def]; rewrite [here, yes, select_yes, byte] }
  apply enter "Wide (Wlong g 1 o e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, size, two, from, pc, same]; assumption
qed

theorem step_long_mul: !g e d n m s t k w c j a b x y q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wlong g 1 12 e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> pow2 t = w ==> 2 * k = w ==> 0 < w ==> w * c = 16 ==> g * DIV 8 k = j ==>
  (!i. w * i + w <= 16 ==> k * (j + i) + k <= 16) ==>
  vget r n = vall a ==> vget r m = vall b ==>
  (!i. w * i + w <= 16 ==> vlane w x i = vlane k a (j + i)) ==> (!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)) ==>
  returns f R W (Mach (setv r d (vall (lane_mul t x y 0))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have big "pow2 t = w" { assumption }
  have ex "!i. w * i + w <= 16 ==> vlane w x i = vlane k a (j + i)" { assumption }
  have ey "!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)" { assumption }
  have end "returns f R W (Mach (setv r d (vall (lane_mul t x y 0))) z1 c2 q h nf vf) P" { assumption }
  unfold_at end [lane_mul_def, lane_two_def, big]
  apply step_long "g" "12" "e" "d" "n" "m" "k" "w" "c" "j" "a" "b" "\i. vlane w x i * vlane w y i" "q" >> { assumption | { intro
    have one "vlane w x i = vlane k a (j + i)" { apply ex; assumption }; have two "vlane w y i = vlane k b (j + i)" { apply ey; assumption }
    simp [wlong_def, wex_def, one, two] } }
qed

theorem step_long_add_mul: !g e d n m s t k w c j a b v x y q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wlong g 1 8 e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> pow2 t = w ==> 2 * k = w ==> 0 < w ==> w * c = 16 ==> g * DIV 8 k = j ==>
  (!i. w * i + w <= 16 ==> k * (j + i) + k <= 16) ==>
  vget r n = vall a ==> vget r m = vall b ==>
  (!i. w * i + w <= 16 ==> vlane w x i = vlane k a (j + i)) ==> (!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)) ==> vget r d = vall v ==>
  returns f R W (Mach (setv r d (vall (lane_add t v (lane_mul t x y 0) 0))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have big "pow2 t = w" { assumption }
  have ex "!i. w * i + w <= 16 ==> vlane w x i = vlane k a (j + i)" { assumption }
  have ey "!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)" { assumption }
  have old "vget r d = vall v" { assumption }
  have end "returns f R W (Mach (setv r d (vall (lane_add t v (lane_mul t x y 0) 0))) z1 c2 q h nf vf) P" { assumption }
  have form "vput w (\i. vlane w v i + MOD (vlane w x i * vlane w y i) (pow2 (8 * w))) = lane_add t v (lane_mul t x y 0) 0" { apply sum_times "t" "w" "c" >> assumption }
  have flip "lane_add t v (lane_mul t x y 0) 0 = vput w (\i. vlane w v i + MOD (vlane w x i * vlane w y i) (pow2 (8 * w)))" { rewrite [form] }
  unfold_at end [flip]
  apply step_long "g" "8" "e" "d" "n" "m" "k" "w" "c" "j" "a" "b" "\i. vlane w v i + MOD (vlane w x i * vlane w y i) (pow2 (8 * w))" "q" >> { assumption | { intro
    have one "vlane w x i = vlane k a (j + i)" { apply ex; assumption }; have two "vlane w y i = vlane k b (j + i)" { apply ey; assumption }
    have own "wlane w (lanes r d) i = vlane w v i" { apply wlane_vget >> assumption }
    unfold [wlong_def, wex_def]; rewrite [one, two, own]; simp; have pos "0 < pow2 (8 * w)" { apply pow2_pos }; have turn "MOD (vlane w v i + MOD (vlane k a (j + i) * vlane k b (j + i)) (pow2 (8 * w))) (pow2 (8 * w)) = MOD (vlane w v i + vlane k a (j + i) * vlane k b (j + i)) (pow2 (8 * w))" { apply mod_carry; assumption }; rewrite [turn] } }
qed

theorem step_long_add: !g e d n m s t k w c j a b x y q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wlong g 1 0 e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> pow2 t = w ==> 2 * k = w ==> 0 < w ==> w * c = 16 ==> g * DIV 8 k = j ==>
  (!i. w * i + w <= 16 ==> k * (j + i) + k <= 16) ==>
  vget r n = vall a ==> vget r m = vall b ==>
  (!i. w * i + w <= 16 ==> vlane w x i = vlane k a (j + i)) ==> (!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)) ==>
  returns f R W (Mach (setv r d (vall (lane_add t x y 0))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have big "pow2 t = w" { assumption }
  have ex "!i. w * i + w <= 16 ==> vlane w x i = vlane k a (j + i)" { assumption }
  have ey "!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)" { assumption }
  have end "returns f R W (Mach (setv r d (vall (lane_add t x y 0))) z1 c2 q h nf vf) P" { assumption }
  unfold_at end [lane_add_def, lane_two_def, big]
  apply step_long "g" "0" "e" "d" "n" "m" "k" "w" "c" "j" "a" "b" "\i. vlane w x i + vlane w y i" "q" >> { assumption | { intro
    have one "vlane w x i = vlane k a (j + i)" { apply ex; assumption }; have two "vlane w y i = vlane k b (j + i)" { apply ey; assumption }
    simp [wlong_def, wex_def, one, two] } }
qed

theorem step_long_onto: !g e d n m s t k w c j a b y q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wlong g 1 1 e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> pow2 t = w ==> 2 * k = w ==> 0 < w ==> w * c = 16 ==> g * DIV 8 k = j ==>
  (!i. w * i + w <= 16 ==> k * (j + i) + k <= 16) ==>
  vget r n = vall a ==> vget r m = vall b ==>
  (!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)) ==>
  returns f R W (Mach (setv r d (vall (lane_add t a y 0))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have big "pow2 t = w" { assumption }
  have ey "!i. w * i + w <= 16 ==> vlane w y i = vlane k b (j + i)" { assumption }
  have end "returns f R W (Mach (setv r d (vall (lane_add t a y 0))) z1 c2 q h nf vf) P" { assumption }
  unfold_at end [lane_add_def, lane_two_def, big]
  apply step_long "g" "1" "e" "d" "n" "m" "k" "w" "c" "j" "a" "b" "\i. vlane w a i + vlane w y i" "q" >> { assumption | { intro
    have two "vlane w y i = vlane k b (j + i)" { apply ey; assumption }
    have own "wlane w (lanes r n) i = vlane w a i" { apply wlane_vget >> assumption }
    simp [wlong_def, wex_def, own, two] } }
qed

theorem spread_vlane: !s k x i. pow2 s = k ==> k * i + k <= 16 ==> x < pow2 (8 * k) ==> vlane k (lane_spread s x 0 0) i = x
proof
  intro; have size "pow2 s = k" { assumption }
  have at "vlane k (vput k (\i. x)) i = MOD x (pow2 (8 * k))" { apply vlane_vput "k" "\i. x" "i"; assumption }
  have small "MOD x (pow2 (8 * k)) = x" { apply arith_mod "x" "pow2 (8 * k)" "0" "x" >> { assumption | arith } }
  unfold [lane_spread_def]; rewrite [size, at, small]
qed

theorem spread_grown: !s t k w j x i. pow2 s = k ==> pow2 t = w ==> w * i + w <= 16 ==> k * (j + i) + k <= 16 ==> x < pow2 (8 * k) ==> x < pow2 (8 * w) ==>
  vlane w (lane_spread t x 0 0) i = vlane k (lane_spread s x 0 0) (j + i)
proof
  intro
  have a "vlane w (lane_spread t x 0 0) i = x" { apply spread_vlane >> assumption }
  have b "vlane k (lane_spread s x 0 0) (j + i) = x" { apply spread_vlane >> assumption }
  rewrite [a, b]
qed

theorem join_grown: !s t k w c x i. pow2 s = k ==> pow2 t = w ==> 0 < k ==> w = 2 * k ==> w * i + w <= 16 ==> x < pow2 (8 * k) ==> x < pow2 (8 * w) ==>
  (!q. q < 8 ==> k * DIV q k + k <= 16) ==> (!q. q < 8 ==> MOD (DIV c (octet_limit q)) 256 = MOD (DIV x (octet_limit (MOD q k))) 256) ==>
  vlane w (lane_spread t x 0 0) i = vlane k (lane_join 3 c 0 0) (0 + i)
proof
  intro; have room "!q. q < 8 ==> k * DIV q k + k <= 16" { assumption }
  have each "!q. q < 8 ==> MOD (DIV c (octet_limit q)) 256 = MOD (DIV x (octet_limit (MOD q k))) 256" { assumption }
  have near "0 + i = i" { arith }
  have twice "w * i = k * i + k * i" { rewrite [h4]; ring [] }
  have a "vlane w (lane_spread t x 0 0) i = x" { apply spread_vlane >> assumption }
  have b "vlane k (lane_spread s x 0 0) i = x" { apply spread_vlane >> { assumption | arith } }
  have same "vlane k (lane_join 3 c 0 0) i = vlane k (lane_spread s x 0 0) i"
  { unfold [vlane_def]; apply load_same; intro
    have low "j < 8" { arith }
    have go "vbyte (lane_join 3 c 0 0) j = (if j < 8 then vbyte c j else vbyte 0 (DIFF j 8))" { apply join_byte; arith }
    have yes "(j < 8) = T" { simp [low] }
    have in "k * DIV j k + k <= 16" { apply room; assumption }
    have own "vbyte (lane_spread s x 0 0) j = MOD (DIV x (octet_limit (MOD j k))) 256" { apply spread_digit >> assumption }
    have both "MOD (DIV c (octet_limit j)) 256 = MOD (DIV x (octet_limit (MOD j k))) 256" { apply each; assumption }
    rewrite [go, yes, select_yes, own]; unfold [vbyte_def]; assumption }
  rewrite [near, a, same, b]
qed

theorem each_half: !(P:num -> bool) i. P 0 ==> P 1 ==> P 2 ==> P 3 ==> P 4 ==> P 5 ==> P 6 ==> P 7 ==> i < 8 ==> P i
proof
  intro
  have which "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { arith }
  cases which >> { rewrite [h10]; assumption }
qed

theorem lane_spot: !k q t. t < k ==> DIV (k * q + t) k = q /\ MOD (k * q + t) k = t
proof
  intro; have some "0 < k" { arith }
  split { apply arith_div "k * q + t" "k" "q" "t" >> { arith | assumption | ring [] } } { apply arith_mod "k * q + t" "k" "q" "t" >> { arith | assumption | ring [] } }
qed

theorem picked_byte: !k c a b u q t. 0 < k ==> k * q + k <= 16 ==> t < k ==>
  vbyte (vput k (\i. if i < c then vlane k a (2 * i + u) else vlane k b (2 * DIFF i c + u))) (k * q + t) =
  (if q < c then vbyte a (k * (2 * q + u) + t) else vbyte b (k * (2 * DIFF q c + u) + t))
proof
  intro
  have go "vbyte (vput k (\i. if i < c then vlane k a (2 * i + u) else vlane k b (2 * DIFF i c + u))) (k * q + t) = MOD (DIV ((if q < c then vlane k a (2 * q + u) else vlane k b (2 * DIFF q c + u))) (octet_limit t)) 256" { apply vput_byte "k" "\i. if i < c then vlane k a (2 * i + u) else vlane k b (2 * DIFF i c + u)" "q" "t" >> assumption }
  have digit "!v e. MOD (DIV (vlane k v e) (octet_limit t)) 256 = vbyte v (k * e + t)" { intro; unfold [vlane_def]; apply load_digit { assumption } { intro; apply vbyte_small } }
  rewrite [go]; cases "q < (c:num)" { simp; apply digit } { simp; apply digit }
qed

theorem dealt_two: !k c a b u (x:num -> num) q t. k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 8 ==> k * q + k <= 16 ==> t < k ==> u <= 1 ==>
  (!i. i < 16 ==> vbyte a i = x i) ==> (!i. i < 16 ==> vbyte b i = x (16 + i)) ==>
  vbyte (vput k (\i. if i < c then vlane k a (2 * i + u) else vlane k b (2 * DIFF i c + u))) (k * q + t) = x (k * (2 * q + u) + t)
proof
  intro
  have one "!i. i < 16 ==> vbyte a i = x i" { assumption }
  have two "!i. i < 16 ==> vbyte b i = x (16 + i)" { assumption }
  have go "vbyte (vput k (\i. if i < c then vlane k a (2 * i + u) else vlane k b (2 * DIFF i c + u))) (k * q + t) = (if q < c then vbyte a (k * (2 * q + u) + t) else vbyte b (k * (2 * DIFF q c + u) + t))" { apply picked_byte >> { assumption | arith } }
  have in "q < c ==> k * (2 * q + u) + t < 16" { cases h1 >> { simp_at h2 [h1]; simp_at h3 [h1]; simp_at h4 [h1]; intro; simp [h1]; arith } }
  have out "~(q < c) ==> k * (2 * DIFF q c + u) + t < 16" { cases h1 >> { simp_at h2 [h1]; simp_at h3 [h1]; simp_at h4 [h1]; intro; simp [h1]; diffs; arith } }
  have there "~(q < c) ==> 16 + (k * (2 * DIFF q c + u) + t) = k * (2 * q + u) + t" { cases h1 >> { simp_at h2 [h1]; simp_at h3 [h1]; simp_at h4 [h1]; intro; simp [h1]; diffs; arith } }
  rewrite [go]; cases "q < (c:num)"
  { simp; apply one; apply in; assumption }
  { have own "vbyte b (k * (2 * DIFF q c + u) + t) = x (16 + (k * (2 * DIFF q c + u) + t))" { apply two; apply out; assumption }
    have at "16 + (k * (2 * DIFF q c + u) + t) = k * (2 * q + u) + t" { apply there; assumption }
    simp; rewrite [own, at] }
qed

theorem dealt_any: !k c a b u (x:num -> num). k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 8 ==> u <= 1 ==>
  (!i. i < 16 ==> vbyte a i = x i) ==> (!i. i < 16 ==> vbyte b i = x (16 + i)) ==>
  !i. i < 16 ==> vbyte (vput k (\i. if i < c then vlane k a (2 * i + u) else vlane k b (2 * DIFF i c + u))) i = x (k * (2 * DIV i k + u) + MOD i k)
proof
  intro; have some "0 < k" { cases h1 >> arith }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have whole "k * DIV i k + MOD i k = i" { cases parts; arith }
  have room "k * DIV i k + k <= 16" { cases h1 >> { simp_at whole [h1]; simp_at low [h1]; simp [h1]; arith } }
  have go "vbyte (vput k (\i. if i < c then vlane k a (2 * i + u) else vlane k b (2 * DIFF i c + u))) (k * DIV i k + MOD i k) = x (k * (2 * DIV i k + u) + MOD i k)" { apply dealt_two >> assumption }
  unfold_at go [whole]; assumption
qed

theorem dealt_half: !k g j z (h:num -> num) e i. k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==> g = 2 \/ g = 4 ==> j < g ==> i < 16 ==>
  wdealt 1 g k z j (\p. if p < z * g then (h:num -> num) (e + p) else 0) i = (\p. if p < z * g then (h:num -> num) (e + p) else 0) (k * (g * DIV i k + j) + MOD i k)
proof
  intro; have some "0 < k" { cases h1 >> arith }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have whole "k * DIV i k + MOD i k = i" { cases parts; arith }
  have turn "(DIV i k * g + j) * k + MOD i k = k * (g * DIV i k + j) + MOD i k" { ring [] }
  have one "(1 = 1) = T" { simp }
  have far "~(i < z) ==> ~(k * (g * DIV i k + j) + MOD i k < z * g)" { intro; cases h1 >> { cases h2 >> { cases h3 >> { simp_at whole [h1]; simp_at low [h1]; simp_at h6 [h2]; simp_at h7 [h1, h2, h3]; simp_at h4 [h3]; arith } } } }
  unfold [wdealt_def, wspot_def]; rewrite [one, select_yes, turn]
  cases "i < (z:num)" { simp } { have no "~(k * (g * DIV i k + j) + MOD i k < z * g)" { apply far; assumption }; simp [no] }
qed

theorem even_pick: !s k c a b. pow2 s = k ==> DIV 8 k = c ==> lane_even s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 0) else vlane k b (2 * DIFF i c + 0)))
proof intro; have none "!i. 2 * i + 0 = 2 * i" { intro; arith }; unfold [lane_even_def]; rewrite [h1, h2, none] qed

theorem odd_pick: !s k c a b. pow2 s = k ==> DIV 8 k = c ==> lane_odd s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1)))
proof intro; unfold [lane_odd_def]; rewrite [h1, h2] qed

theorem deal_two_0: !s k c z a b (h:num -> num) e. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==>
  (!i. i < 16 ==> vbyte a i = (if i < z * 2 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 2 then h (e + (16 + i)) else 0)) ==>
  !i. i < 16 ==> wdealt 1 2 k z 0 (\p. if p < z * 2 then (h:num -> num) (e + p) else 0) i = vbyte (lane_even s a b 0) i
proof
  intro; have form "lane_even s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 0) else vlane k b (2 * DIFF i c + 0)))" { apply even_pick >> assumption }
  have x "wdealt 1 2 k z 0 (\p. if p < z * 2 then (h:num -> num) (e + p) else 0) i = (\p. if p < z * 2 then (h:num -> num) (e + p) else 0) (k * (2 * DIV i k + 0) + MOD i k)" { apply dealt_half { assumption } { assumption } { left; rewrite [reflexive] } { arith } { assumption } }
  have y "vbyte (vput k (\i. if i < c then vlane k a (2 * i + 0) else vlane k b (2 * DIFF i c + 0))) i = (if k * (2 * DIV i k + 0) + MOD i k < z * 2 then h (e + (k * (2 * DIV i k + 0) + MOD i k)) else 0)" { apply dealt_any "k" "c" "a" "b" "0" "\p. if p < z * 2 then (h:num -> num) (e + p) else 0" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }
  rewrite [form, y, x]
qed

theorem deal_two_1: !s k c z a b (h:num -> num) e. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==>
  (!i. i < 16 ==> vbyte a i = (if i < z * 2 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 2 then h (e + (16 + i)) else 0)) ==>
  !i. i < 16 ==> wdealt 1 2 k z 1 (\p. if p < z * 2 then (h:num -> num) (e + p) else 0) i = vbyte (lane_odd s a b 0) i
proof
  intro; have form "lane_odd s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1)))" { apply odd_pick >> assumption }
  have x "wdealt 1 2 k z 1 (\p. if p < z * 2 then (h:num -> num) (e + p) else 0) i = (\p. if p < z * 2 then (h:num -> num) (e + p) else 0) (k * (2 * DIV i k + 1) + MOD i k)" { apply dealt_half { assumption } { assumption } { left; rewrite [reflexive] } { arith } { assumption } }
  have y "vbyte (vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1))) i = (if k * (2 * DIV i k + 1) + MOD i k < z * 2 then h (e + (k * (2 * DIV i k + 1) + MOD i k)) else 0)" { apply dealt_any "k" "c" "a" "b" "1" "\p. if p < z * 2 then (h:num -> num) (e + p) else 0" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }
  rewrite [form, y, x]
qed

theorem deal_four_0: !s k c z a b d (h:num -> num) e. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==>
  (!i. i < 16 ==> vbyte a i = (if i < z * 4 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 4 then h (e + (16 + i)) else 0)) ==>
  (!i. i < 16 ==> vbyte d i = (if 32 + (k * (2 * DIV i k + 0) + MOD i k) < z * 4 then h (e + (32 + (k * (2 * DIV i k + 0) + MOD i k))) else 0)) ==>
  !i. i < 16 ==> wdealt 1 4 k z 0 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = vbyte (lane_even s (lane_even s a b 0) d 0) i
proof
  intro; have some "0 < k" { cases h4 >> arith }
  have one "lane_even s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 0) else vlane k b (2 * DIFF i c + 0)))" { apply even_pick >> assumption }
  have form "lane_even s (lane_even s a b 0) d 0 = (vput k (\i. if i < c then vlane k (lane_even s a b 0) (2 * i + 0) else vlane k d (2 * DIFF i c + 0)))" { apply even_pick >> assumption }
  have x "wdealt 1 4 k z 0 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) (k * (4 * DIV i k + 0) + MOD i k)" { apply dealt_half { assumption } { assumption } { right; rewrite [reflexive] } { arith } { assumption } }
  have first "!i. i < 16 ==> vbyte (lane_even s a b 0) i = (if k * (2 * DIV i k + 0) + MOD i k < z * 4 then h (e + (k * (2 * DIV i k + 0) + MOD i k)) else 0)"
  { rewrite [one]; apply dealt_any "k" "c" "a" "b" "0" "\p. if p < z * 4 then (h:num -> num) (e + p) else 0" { assumption } { assumption } { arith } { assumption } { assumption } }
  have next "!i. i < 16 ==> vbyte d i = (if k * (2 * DIV (16 + i) k + 0) + MOD (16 + i) k < z * 4 then h (e + (k * (2 * DIV (16 + i) k + 0) + MOD (16 + i) k)) else 0)"
  { intro; note parts div_mod "i'" "k"
    have low "MOD i' k < k" { cases parts; assumption }
    have whole "k * (2 * c + DIV i' k) + MOD i' k = 16 + i'" { cases parts; have e "k * (2 * c + DIV i' k) = 2 * (k * c) + k * DIV i' k" { ring [] }; arith }
    note spot lane_spot "k" "2 * c + DIV i' k" "MOD i' k"
    have both "DIV (k * (2 * c + DIV i' k) + MOD i' k) k = 2 * c + DIV i' k /\ MOD (k * (2 * c + DIV i' k) + MOD i' k) k = MOD i' k" { apply spot; assumption }
    unfold_at both [whole]; conjs
    have there "k * (2 * (2 * c + DIV i' k) + 0) + MOD i' k = 32 + (k * (2 * DIV i' k + 0) + MOD i' k)" { have e "k * (2 * (2 * c + DIV i' k) + 0) = 4 * (k * c) + k * (2 * DIV i' k + 0)" { ring [] }; arith }
    rewrite [h11, h12, there]; apply h8; assumption }
  have y "vbyte (vput k (\i. if i < c then vlane k (lane_even s a b 0) (2 * i + 0) else vlane k d (2 * DIFF i c + 0))) i = (if k * (2 * DIV (k * (2 * DIV i k + 0) + MOD i k) k + 0) + MOD (k * (2 * DIV i k + 0) + MOD i k) k < z * 4 then h (e + (k * (2 * DIV (k * (2 * DIV i k + 0) + MOD i k) k + 0) + MOD (k * (2 * DIV i k + 0) + MOD i k) k)) else 0)"
  { apply dealt_any "k" "c" "lane_even s a b 0" "d" "0" "\p. if k * (2 * DIV p k + 0) + MOD p k < z * 4 then (h:num -> num) (e + (k * (2 * DIV p k + 0) + MOD p k)) else 0" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have both "DIV (k * (2 * DIV i k + 0) + MOD i k) k = 2 * DIV i k + 0 /\ MOD (k * (2 * DIV i k + 0) + MOD i k) k = MOD i k" { apply lane_spot; assumption }
  have q "DIV (k * (2 * DIV i k + 0) + MOD i k) k = 2 * DIV i k + 0" { cases both; assumption }
  have r "MOD (k * (2 * DIV i k + 0) + MOD i k) k = MOD i k" { cases both; assumption }
  have end "2 * (2 * DIV i k + 0) + 0 = 4 * DIV i k + 0" { arith }
  rewrite [form, y, x, q, r, end]
qed

theorem deal_four_1: !s k c z a b d (h:num -> num) e. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==>
  (!i. i < 16 ==> vbyte a i = (if i < z * 4 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 4 then h (e + (16 + i)) else 0)) ==>
  (!i. i < 16 ==> vbyte d i = (if 32 + (k * (2 * DIV i k + 1) + MOD i k) < z * 4 then h (e + (32 + (k * (2 * DIV i k + 1) + MOD i k))) else 0)) ==>
  !i. i < 16 ==> wdealt 1 4 k z 1 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = vbyte (lane_even s (lane_odd s a b 0) d 0) i
proof
  intro; have some "0 < k" { cases h4 >> arith }
  have one "lane_odd s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1)))" { apply odd_pick >> assumption }
  have form "lane_even s (lane_odd s a b 0) d 0 = (vput k (\i. if i < c then vlane k (lane_odd s a b 0) (2 * i + 0) else vlane k d (2 * DIFF i c + 0)))" { apply even_pick >> assumption }
  have x "wdealt 1 4 k z 1 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) (k * (4 * DIV i k + 1) + MOD i k)" { apply dealt_half { assumption } { assumption } { right; rewrite [reflexive] } { arith } { assumption } }
  have first "!i. i < 16 ==> vbyte (lane_odd s a b 0) i = (if k * (2 * DIV i k + 1) + MOD i k < z * 4 then h (e + (k * (2 * DIV i k + 1) + MOD i k)) else 0)"
  { rewrite [one]; apply dealt_any "k" "c" "a" "b" "1" "\p. if p < z * 4 then (h:num -> num) (e + p) else 0" { assumption } { assumption } { arith } { assumption } { assumption } }
  have next "!i. i < 16 ==> vbyte d i = (if k * (2 * DIV (16 + i) k + 1) + MOD (16 + i) k < z * 4 then h (e + (k * (2 * DIV (16 + i) k + 1) + MOD (16 + i) k)) else 0)"
  { intro; note parts div_mod "i'" "k"
    have low "MOD i' k < k" { cases parts; assumption }
    have whole "k * (2 * c + DIV i' k) + MOD i' k = 16 + i'" { cases parts; have e "k * (2 * c + DIV i' k) = 2 * (k * c) + k * DIV i' k" { ring [] }; arith }
    note spot lane_spot "k" "2 * c + DIV i' k" "MOD i' k"
    have both "DIV (k * (2 * c + DIV i' k) + MOD i' k) k = 2 * c + DIV i' k /\ MOD (k * (2 * c + DIV i' k) + MOD i' k) k = MOD i' k" { apply spot; assumption }
    unfold_at both [whole]; conjs
    have there "k * (2 * (2 * c + DIV i' k) + 1) + MOD i' k = 32 + (k * (2 * DIV i' k + 1) + MOD i' k)" { have e "k * (2 * (2 * c + DIV i' k) + 1) = 4 * (k * c) + k * (2 * DIV i' k + 1)" { ring [] }; arith }
    rewrite [h11, h12, there]; apply h8; assumption }
  have y "vbyte (vput k (\i. if i < c then vlane k (lane_odd s a b 0) (2 * i + 0) else vlane k d (2 * DIFF i c + 0))) i = (if k * (2 * DIV (k * (2 * DIV i k + 0) + MOD i k) k + 1) + MOD (k * (2 * DIV i k + 0) + MOD i k) k < z * 4 then h (e + (k * (2 * DIV (k * (2 * DIV i k + 0) + MOD i k) k + 1) + MOD (k * (2 * DIV i k + 0) + MOD i k) k)) else 0)"
  { apply dealt_any "k" "c" "lane_odd s a b 0" "d" "0" "\p. if k * (2 * DIV p k + 1) + MOD p k < z * 4 then (h:num -> num) (e + (k * (2 * DIV p k + 1) + MOD p k)) else 0" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have both "DIV (k * (2 * DIV i k + 0) + MOD i k) k = 2 * DIV i k + 0 /\ MOD (k * (2 * DIV i k + 0) + MOD i k) k = MOD i k" { apply lane_spot; assumption }
  have q "DIV (k * (2 * DIV i k + 0) + MOD i k) k = 2 * DIV i k + 0" { cases both; assumption }
  have r "MOD (k * (2 * DIV i k + 0) + MOD i k) k = MOD i k" { cases both; assumption }
  have end "2 * (2 * DIV i k + 0) + 1 = 4 * DIV i k + 1" { arith }
  rewrite [form, y, x, q, r, end]
qed

theorem deal_four_2: !s k c z a b d (h:num -> num) e. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==>
  (!i. i < 16 ==> vbyte a i = (if i < z * 4 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 4 then h (e + (16 + i)) else 0)) ==>
  (!i. i < 16 ==> vbyte d i = (if 32 + (k * (2 * DIV i k + 0) + MOD i k) < z * 4 then h (e + (32 + (k * (2 * DIV i k + 0) + MOD i k))) else 0)) ==>
  !i. i < 16 ==> wdealt 1 4 k z 2 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = vbyte (lane_odd s (lane_even s a b 0) d 0) i
proof
  intro; have some "0 < k" { cases h4 >> arith }
  have one "lane_even s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 0) else vlane k b (2 * DIFF i c + 0)))" { apply even_pick >> assumption }
  have form "lane_odd s (lane_even s a b 0) d 0 = (vput k (\i. if i < c then vlane k (lane_even s a b 0) (2 * i + 1) else vlane k d (2 * DIFF i c + 1)))" { apply odd_pick >> assumption }
  have x "wdealt 1 4 k z 2 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) (k * (4 * DIV i k + 2) + MOD i k)" { apply dealt_half { assumption } { assumption } { right; rewrite [reflexive] } { arith } { assumption } }
  have first "!i. i < 16 ==> vbyte (lane_even s a b 0) i = (if k * (2 * DIV i k + 0) + MOD i k < z * 4 then h (e + (k * (2 * DIV i k + 0) + MOD i k)) else 0)"
  { rewrite [one]; apply dealt_any "k" "c" "a" "b" "0" "\p. if p < z * 4 then (h:num -> num) (e + p) else 0" { assumption } { assumption } { arith } { assumption } { assumption } }
  have next "!i. i < 16 ==> vbyte d i = (if k * (2 * DIV (16 + i) k + 0) + MOD (16 + i) k < z * 4 then h (e + (k * (2 * DIV (16 + i) k + 0) + MOD (16 + i) k)) else 0)"
  { intro; note parts div_mod "i'" "k"
    have low "MOD i' k < k" { cases parts; assumption }
    have whole "k * (2 * c + DIV i' k) + MOD i' k = 16 + i'" { cases parts; have e "k * (2 * c + DIV i' k) = 2 * (k * c) + k * DIV i' k" { ring [] }; arith }
    note spot lane_spot "k" "2 * c + DIV i' k" "MOD i' k"
    have both "DIV (k * (2 * c + DIV i' k) + MOD i' k) k = 2 * c + DIV i' k /\ MOD (k * (2 * c + DIV i' k) + MOD i' k) k = MOD i' k" { apply spot; assumption }
    unfold_at both [whole]; conjs
    have there "k * (2 * (2 * c + DIV i' k) + 0) + MOD i' k = 32 + (k * (2 * DIV i' k + 0) + MOD i' k)" { have e "k * (2 * (2 * c + DIV i' k) + 0) = 4 * (k * c) + k * (2 * DIV i' k + 0)" { ring [] }; arith }
    rewrite [h11, h12, there]; apply h8; assumption }
  have y "vbyte (vput k (\i. if i < c then vlane k (lane_even s a b 0) (2 * i + 1) else vlane k d (2 * DIFF i c + 1))) i = (if k * (2 * DIV (k * (2 * DIV i k + 1) + MOD i k) k + 0) + MOD (k * (2 * DIV i k + 1) + MOD i k) k < z * 4 then h (e + (k * (2 * DIV (k * (2 * DIV i k + 1) + MOD i k) k + 0) + MOD (k * (2 * DIV i k + 1) + MOD i k) k)) else 0)"
  { apply dealt_any "k" "c" "lane_even s a b 0" "d" "1" "\p. if k * (2 * DIV p k + 0) + MOD p k < z * 4 then (h:num -> num) (e + (k * (2 * DIV p k + 0) + MOD p k)) else 0" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have both "DIV (k * (2 * DIV i k + 1) + MOD i k) k = 2 * DIV i k + 1 /\ MOD (k * (2 * DIV i k + 1) + MOD i k) k = MOD i k" { apply lane_spot; assumption }
  have q "DIV (k * (2 * DIV i k + 1) + MOD i k) k = 2 * DIV i k + 1" { cases both; assumption }
  have r "MOD (k * (2 * DIV i k + 1) + MOD i k) k = MOD i k" { cases both; assumption }
  have end "2 * (2 * DIV i k + 1) + 0 = 4 * DIV i k + 2" { arith }
  rewrite [form, y, x, q, r, end]
qed

theorem deal_four_3: !s k c z a b d (h:num -> num) e. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==>
  (!i. i < 16 ==> vbyte a i = (if i < z * 4 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 4 then h (e + (16 + i)) else 0)) ==>
  (!i. i < 16 ==> vbyte d i = (if 32 + (k * (2 * DIV i k + 1) + MOD i k) < z * 4 then h (e + (32 + (k * (2 * DIV i k + 1) + MOD i k))) else 0)) ==>
  !i. i < 16 ==> wdealt 1 4 k z 3 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = vbyte (lane_odd s (lane_odd s a b 0) d 0) i
proof
  intro; have some "0 < k" { cases h4 >> arith }
  have one "lane_odd s a b 0 = (vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1)))" { apply odd_pick >> assumption }
  have form "lane_odd s (lane_odd s a b 0) d 0 = (vput k (\i. if i < c then vlane k (lane_odd s a b 0) (2 * i + 1) else vlane k d (2 * DIFF i c + 1)))" { apply odd_pick >> assumption }
  have x "wdealt 1 4 k z 3 (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) i = (\p. if p < z * 4 then (h:num -> num) (e + p) else 0) (k * (4 * DIV i k + 3) + MOD i k)" { apply dealt_half { assumption } { assumption } { right; rewrite [reflexive] } { arith } { assumption } }
  have first "!i. i < 16 ==> vbyte (lane_odd s a b 0) i = (if k * (2 * DIV i k + 1) + MOD i k < z * 4 then h (e + (k * (2 * DIV i k + 1) + MOD i k)) else 0)"
  { rewrite [one]; apply dealt_any "k" "c" "a" "b" "1" "\p. if p < z * 4 then (h:num -> num) (e + p) else 0" { assumption } { assumption } { arith } { assumption } { assumption } }
  have next "!i. i < 16 ==> vbyte d i = (if k * (2 * DIV (16 + i) k + 1) + MOD (16 + i) k < z * 4 then h (e + (k * (2 * DIV (16 + i) k + 1) + MOD (16 + i) k)) else 0)"
  { intro; note parts div_mod "i'" "k"
    have low "MOD i' k < k" { cases parts; assumption }
    have whole "k * (2 * c + DIV i' k) + MOD i' k = 16 + i'" { cases parts; have e "k * (2 * c + DIV i' k) = 2 * (k * c) + k * DIV i' k" { ring [] }; arith }
    note spot lane_spot "k" "2 * c + DIV i' k" "MOD i' k"
    have both "DIV (k * (2 * c + DIV i' k) + MOD i' k) k = 2 * c + DIV i' k /\ MOD (k * (2 * c + DIV i' k) + MOD i' k) k = MOD i' k" { apply spot; assumption }
    unfold_at both [whole]; conjs
    have there "k * (2 * (2 * c + DIV i' k) + 1) + MOD i' k = 32 + (k * (2 * DIV i' k + 1) + MOD i' k)" { have e "k * (2 * (2 * c + DIV i' k) + 1) = 4 * (k * c) + k * (2 * DIV i' k + 1)" { ring [] }; arith }
    rewrite [h11, h12, there]; apply h8; assumption }
  have y "vbyte (vput k (\i. if i < c then vlane k (lane_odd s a b 0) (2 * i + 1) else vlane k d (2 * DIFF i c + 1))) i = (if k * (2 * DIV (k * (2 * DIV i k + 1) + MOD i k) k + 1) + MOD (k * (2 * DIV i k + 1) + MOD i k) k < z * 4 then h (e + (k * (2 * DIV (k * (2 * DIV i k + 1) + MOD i k) k + 1) + MOD (k * (2 * DIV i k + 1) + MOD i k) k)) else 0)"
  { apply dealt_any "k" "c" "lane_odd s a b 0" "d" "1" "\p. if k * (2 * DIV p k + 1) + MOD p k < z * 4 then (h:num -> num) (e + (k * (2 * DIV p k + 1) + MOD p k)) else 0" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have both "DIV (k * (2 * DIV i k + 1) + MOD i k) k = 2 * DIV i k + 1 /\ MOD (k * (2 * DIV i k + 1) + MOD i k) k = MOD i k" { apply lane_spot; assumption }
  have q "DIV (k * (2 * DIV i k + 1) + MOD i k) k = 2 * DIV i k + 1" { cases both; assumption }
  have r "MOD (k * (2 * DIV i k + 1) + MOD i k) k = MOD i k" { cases both; assumption }
  have end "2 * (2 * DIV i k + 1) + 1 = 4 * DIV i k + 3" { arith }
  rewrite [form, y, x, q, r, end]
qed

theorem load_spot: !(h:num -> num) a d v m. (!j. j < m ==> h (a + j) < 256) ==> d + 16 <= m ==> load 16 h (a + d) = v ==>
  !i. i < 16 ==> vbyte v i = (if d + i < m then h (a + (d + i)) else 0)
proof
  intro; have bytes "!j. j < m ==> h (a + j) < 256" { assumption }
  have in "d + i < m" { arith }
  have at "a + d + i = a + (d + i)" { arith }
  have go "vbyte (load 16 h (a + d)) i = h (a + d + i)" { unfold [vbyte_def]; apply load_digit { assumption } { intro; have e "a + d + i' = a + (d + i')" { arith }; rewrite [e]; apply bytes; arith } }
  unfold_at go [h3]; simp [in]; rewrite [go, at]
qed

theorem load_front: !(h:num -> num) a v m. (!j. j < m ==> h (a + j) < 256) ==> 16 <= m ==> load 16 h a = v ==>
  !i. i < 16 ==> vbyte v i = (if i < m then h (a + i) else 0)
proof
  intro; have at "a + 0 = a" { arith }; have near "0 + i = i" { arith }
  have from "load 16 h (a + 0) = v" { rewrite [at]; assumption }
  have go "vbyte v i = (if 0 + i < m then h (a + (0 + i)) else 0)" { apply load_spot >> { assumption | arith } }
  unfold_at go [near]; assumption
qed

theorem none_spot: !(h:num -> num) a d m. m <= d ==> !i. i < 16 ==> vbyte 0 i = (if d + i < m then h (a + (d + i)) else 0)
proof
  intro; have no "~(d + i < m)" { arith }; have none "vbyte 0 i = 0" { apply zero_byte }; simp [no, none]
qed

theorem none_high: !(h:num -> num) a k u m. m <= 32 ==> !i. i < 16 ==> vbyte 0 i = (if 32 + (k * (2 * DIV i k + u) + MOD i k) < m then h (a + (32 + (k * (2 * DIV i k + u) + MOD i k))) else 0)
proof
  intro; have no "~(32 + (k * (2 * DIV i k + u) + MOD i k) < m)" { arith }; have none "vbyte 0 i = 0" { apply zero_byte }; simp [no, none]
qed

theorem high_0: !s k c x y (h:num -> num) a m. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==>
  (!i. i < 16 ==> vbyte x i = (if 32 + i < m then h (a + (32 + i)) else 0)) ==> (!i. i < 16 ==> vbyte y i = (if 48 + i < m then h (a + (48 + i)) else 0)) ==>
  !i. i < 16 ==> vbyte (lane_even s x y 0) i = (if 32 + (k * (2 * DIV i k + 0) + MOD i k) < m then h (a + (32 + (k * (2 * DIV i k + 0) + MOD i k))) else 0)
proof
  intro; have form "lane_even s x y 0 = (vput k (\i. if i < c then vlane k x (2 * i + 0) else vlane k y (2 * DIFF i c + 0)))" { apply even_pick >> assumption }
  have far "!i. i < 16 ==> vbyte y i = (if 48 + i < m then h (a + (48 + i)) else 0)" { assumption }
  have go "vbyte (vput k (\i. if i < c then vlane k x (2 * i + 0) else vlane k y (2 * DIFF i c + 0))) i = (if 32 + (k * (2 * DIV i k + 0) + MOD i k) < m then h (a + (32 + (k * (2 * DIV i k + 0) + MOD i k))) else 0)"
  { apply dealt_any "k" "c" "x" "y" "0" "\p. if 32 + p < m then h (a + (32 + p)) else 0" { assumption } { assumption } { arith } { assumption } { intro; have e "32 + (16 + i') = 48 + i'" { arith }; rewrite [e]; apply far; assumption } { assumption } }
  rewrite [form, go]
qed

theorem high_1: !s k c x y (h:num -> num) a m. pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==>
  (!i. i < 16 ==> vbyte x i = (if 32 + i < m then h (a + (32 + i)) else 0)) ==> (!i. i < 16 ==> vbyte y i = (if 48 + i < m then h (a + (48 + i)) else 0)) ==>
  !i. i < 16 ==> vbyte (lane_odd s x y 0) i = (if 32 + (k * (2 * DIV i k + 1) + MOD i k) < m then h (a + (32 + (k * (2 * DIV i k + 1) + MOD i k))) else 0)
proof
  intro; have form "lane_odd s x y 0 = (vput k (\i. if i < c then vlane k x (2 * i + 1) else vlane k y (2 * DIFF i c + 1)))" { apply odd_pick >> assumption }
  have far "!i. i < 16 ==> vbyte y i = (if 48 + i < m then h (a + (48 + i)) else 0)" { assumption }
  have go "vbyte (vput k (\i. if i < c then vlane k x (2 * i + 1) else vlane k y (2 * DIFF i c + 1))) i = (if 32 + (k * (2 * DIV i k + 1) + MOD i k) < m then h (a + (32 + (k * (2 * DIV i k + 1) + MOD i k))) else 0)"
  { apply dealt_any "k" "c" "x" "y" "1" "\p. if 32 + p < m then h (a + (32 + p)) else 0" { assumption } { assumption } { arith } { assumption } { intro; have e "32 + (16 + i') = 48 + i'" { arith }; rewrite [e]; apply far; assumption } { assumption } }
  rewrite [form, go]
qed

theorem step_deal_two: !y s c k z t t1 n e m a b q f R W r z1 c2 p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z1 c2 p h nf vf = wmore 1 1 2 k z t n e m R W r z1 c2 p h nf vf ==> MOD (t + 1) 32 = t1 ==> ~(n = 31) ==> e + z * 2 <= WORD ==> (!j. j < z * 2 ==> R (e + j)) ==>
  pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==> (!i. i < 16 ==> vbyte a i = (if i < z * 2 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 2 then h (e + (16 + i)) else 0)) ==>
  returns f R W (Mach (UPDATE (setv (setv r t (vall (lane_even s a b 0))) t1 (vall (lane_odd s a b 0))) n m) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z1 c2 p h nf vf = wmore 1 1 2 k z t n e m R W r z1 c2 p h nf vf" { assumption }
  have ok "aok R r n e (z * 2)" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  have u1 "MOD (t + 1) 32 = t1" { assumption }
  have got0 "!x. setv x t (wdealt 1 2 k z 0 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0)) = setv x t (vall (lane_even s a b 0))"
  { intro; apply setv_same; intro; have own "wdealt 1 2 k z 0 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0) i = vbyte (lane_even s a b 0) i" { apply deal_two_0 "s" "k" "c" >> assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got1 "!x. setv x t1 (wdealt 1 2 k z 1 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0)) = setv x t1 (vall (lane_odd s a b 0))"
  { intro; apply setv_same; intro; have own "wdealt 1 2 k z 1 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0) i = vbyte (lane_odd s a b 0) i" { apply deal_two_1 "s" "k" "c" >> assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have two1 "(2 = 1) = F" { simp; arith }
  have same "(2 = 2) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wmore_def, one, select_yes, ok, wdeal_def, one, select_yes, two1, select_no, same, u1, got0, got1, pc]; assumption
qed

theorem step_deal_four: !y s c k z t t1 t2 t3 n e m a b d w q f R W r z1 c2 p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z1 c2 p h nf vf = wmore 1 1 4 k z t n e m R W r z1 c2 p h nf vf ==> MOD (t + 1) 32 = t1 ==> MOD (t + 2) 32 = t2 ==> MOD (t + 3) 32 = t3 ==> ~(n = 31) ==> e + z * 4 <= WORD ==> (!j. j < z * 4 ==> R (e + j)) ==>
  pow2 s = k ==> DIV 8 k = c ==> k * c = 8 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> z = 8 \/ z = 16 ==> (!i. i < 16 ==> vbyte a i = (if i < z * 4 then h (e + i) else 0)) ==> (!i. i < 16 ==> vbyte b i = (if 16 + i < z * 4 then h (e + (16 + i)) else 0)) ==> (!i. i < 16 ==> vbyte d i = (if 32 + (k * (2 * DIV i k + 0) + MOD i k) < z * 4 then h (e + (32 + (k * (2 * DIV i k + 0) + MOD i k))) else 0)) ==> (!i. i < 16 ==> vbyte w i = (if 32 + (k * (2 * DIV i k + 1) + MOD i k) < z * 4 then h (e + (32 + (k * (2 * DIV i k + 1) + MOD i k))) else 0)) ==>
  returns f R W (Mach (UPDATE (setv (setv (setv (setv r t (vall (lane_even s (lane_even s a b 0) d 0))) t1 (vall (lane_even s (lane_odd s a b 0) w 0))) t2 (vall (lane_odd s (lane_even s a b 0) d 0))) t3 (vall (lane_odd s (lane_odd s a b 0) w 0))) n m) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z1 c2 p h nf vf = wmore 1 1 4 k z t n e m R W r z1 c2 p h nf vf" { assumption }
  have ok "aok R r n e (z * 4)" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  have u1 "MOD (t + 1) 32 = t1" { assumption }
  have u2 "MOD (t + 2) 32 = t2" { assumption }
  have u3 "MOD (t + 3) 32 = t3" { assumption }
  have got0 "!x. setv x t (wdealt 1 4 k z 0 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t (vall (lane_even s (lane_even s a b 0) d 0))"
  { intro; apply setv_same; intro; have own "wdealt 1 4 k z 0 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte (lane_even s (lane_even s a b 0) d 0) i" { apply deal_four_0 "s" "k" "c" "z" "a" "b" "d" >> assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got1 "!x. setv x t1 (wdealt 1 4 k z 1 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t1 (vall (lane_even s (lane_odd s a b 0) w 0))"
  { intro; apply setv_same; intro; have own "wdealt 1 4 k z 1 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte (lane_even s (lane_odd s a b 0) w 0) i" { apply deal_four_1 "s" "k" "c" "z" "a" "b" "w" >> assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got2 "!x. setv x t2 (wdealt 1 4 k z 2 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t2 (vall (lane_odd s (lane_even s a b 0) d 0))"
  { intro; apply setv_same; intro; have own "wdealt 1 4 k z 2 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte (lane_odd s (lane_even s a b 0) d 0) i" { apply deal_four_2 "s" "k" "c" "z" "a" "b" "d" >> assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got3 "!x. setv x t3 (wdealt 1 4 k z 3 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t3 (vall (lane_odd s (lane_odd s a b 0) w 0))"
  { intro; apply setv_same; intro; have own "wdealt 1 4 k z 3 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte (lane_odd s (lane_odd s a b 0) w 0) i" { apply deal_four_3 "s" "k" "c" "z" "a" "b" "w" >> assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have two1 "(4 = 1) = F" { simp; arith }
  have two2 "(4 = 2) = F" { simp; arith }
  have two3 "(4 = 3) = F" { simp; arith }
  have same "(4 = 4) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wmore_def, one, select_yes, ok, wdeal_def, one, select_yes, two1, two2, two3, select_no, same, u1, u2, u3, got0, got1, got2, got3, pc]; assumption
qed

theorem step_row_1: !y k z t  n e m v0 q f R W r z1 c2 p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z1 c2 p h nf vf = wmore 1 0 1 k z t n e m R W r z1 c2 p h nf vf ==> ~(n = 31) ==> e + z * 1 <= WORD ==> (!j. j < z * 1 ==> R (e + j)) ==>
  (!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 1 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i) ==>
  returns f R W (Mach (UPDATE (setv r t (vall v0)) n m) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z1 c2 p h nf vf = wmore 1 0 1 k z t n e m R W r z1 c2 p h nf vf" { assumption }
  have ok "aok R r n e (z * 1)" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  have keep0 "!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 1 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i" { assumption }
  have got0 "!x. setv x t (wdealt 0 1 k z 0 (\i. if i < z * 1 then (h:num -> num) (e + i) else 0)) = setv x t (vall v0)"
  { intro; apply setv_same; intro; have own "wdealt 0 1 k z 0 (\i. if i < z * 1 then (h:num -> num) (e + i) else 0) i = vbyte v0 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep0; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  apply enter "y" { assumption }
  rewrite [word, wmore_def, one, select_yes, ok, wdeal_def, one, select_yes, got0, pc]; assumption
qed

theorem step_row_2: !y k z t t1 n e m v0 v1 q f R W r z1 c2 p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z1 c2 p h nf vf = wmore 1 0 2 k z t n e m R W r z1 c2 p h nf vf ==> MOD (t + 1) 32 = t1 ==> ~(n = 31) ==> e + z * 2 <= WORD ==> (!j. j < z * 2 ==> R (e + j)) ==>
  (!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 2 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i) ==> (!i. i < 16 ==> (if i < z then (if z * 1 + i < z * 2 then h (e + (z * 1 + i)) else 0) else 0) = vbyte v1 i) ==>
  returns f R W (Mach (UPDATE (setv (setv r t (vall v0)) t1 (vall v1)) n m) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z1 c2 p h nf vf = wmore 1 0 2 k z t n e m R W r z1 c2 p h nf vf" { assumption }
  have ok "aok R r n e (z * 2)" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  have keep0 "!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 2 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i" { assumption }
  have keep1 "!i. i < 16 ==> (if i < z then (if z * 1 + i < z * 2 then h (e + (z * 1 + i)) else 0) else 0) = vbyte v1 i" { assumption }
  have u1 "MOD (t + 1) 32 = t1" { assumption }
  have got0 "!x. setv x t (wdealt 0 2 k z 0 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0)) = setv x t (vall v0)"
  { intro; apply setv_same; intro; have own "wdealt 0 2 k z 0 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0) i = vbyte v0 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep0; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got1 "!x. setv x t1 (wdealt 0 2 k z 1 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0)) = setv x t1 (vall v1)"
  { intro; apply setv_same; intro; have own "wdealt 0 2 k z 1 (\i. if i < z * 2 then (h:num -> num) (e + i) else 0) i = vbyte v1 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep1; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have two1 "(2 = 1) = F" { simp; arith }
  have same "(2 = 2) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wmore_def, one, select_yes, ok, wdeal_def, one, select_yes, two1, select_no, same, u1, got0, got1, pc]; assumption
qed

theorem step_row_3: !y k z t t1 t2 n e m v0 v1 v2 q f R W r z1 c2 p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z1 c2 p h nf vf = wmore 1 0 3 k z t n e m R W r z1 c2 p h nf vf ==> MOD (t + 1) 32 = t1 ==> MOD (t + 2) 32 = t2 ==> ~(n = 31) ==> e + z * 3 <= WORD ==> (!j. j < z * 3 ==> R (e + j)) ==>
  (!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 3 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i) ==> (!i. i < 16 ==> (if i < z then (if z * 1 + i < z * 3 then h (e + (z * 1 + i)) else 0) else 0) = vbyte v1 i) ==> (!i. i < 16 ==> (if i < z then (if z * 2 + i < z * 3 then h (e + (z * 2 + i)) else 0) else 0) = vbyte v2 i) ==>
  returns f R W (Mach (UPDATE (setv (setv (setv r t (vall v0)) t1 (vall v1)) t2 (vall v2)) n m) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z1 c2 p h nf vf = wmore 1 0 3 k z t n e m R W r z1 c2 p h nf vf" { assumption }
  have ok "aok R r n e (z * 3)" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  have keep0 "!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 3 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i" { assumption }
  have keep1 "!i. i < 16 ==> (if i < z then (if z * 1 + i < z * 3 then h (e + (z * 1 + i)) else 0) else 0) = vbyte v1 i" { assumption }
  have keep2 "!i. i < 16 ==> (if i < z then (if z * 2 + i < z * 3 then h (e + (z * 2 + i)) else 0) else 0) = vbyte v2 i" { assumption }
  have u1 "MOD (t + 1) 32 = t1" { assumption }
  have u2 "MOD (t + 2) 32 = t2" { assumption }
  have got0 "!x. setv x t (wdealt 0 3 k z 0 (\i. if i < z * 3 then (h:num -> num) (e + i) else 0)) = setv x t (vall v0)"
  { intro; apply setv_same; intro; have own "wdealt 0 3 k z 0 (\i. if i < z * 3 then (h:num -> num) (e + i) else 0) i = vbyte v0 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep0; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got1 "!x. setv x t1 (wdealt 0 3 k z 1 (\i. if i < z * 3 then (h:num -> num) (e + i) else 0)) = setv x t1 (vall v1)"
  { intro; apply setv_same; intro; have own "wdealt 0 3 k z 1 (\i. if i < z * 3 then (h:num -> num) (e + i) else 0) i = vbyte v1 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep1; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got2 "!x. setv x t2 (wdealt 0 3 k z 2 (\i. if i < z * 3 then (h:num -> num) (e + i) else 0)) = setv x t2 (vall v2)"
  { intro; apply setv_same; intro; have own "wdealt 0 3 k z 2 (\i. if i < z * 3 then (h:num -> num) (e + i) else 0) i = vbyte v2 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep2; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have two1 "(3 = 1) = F" { simp; arith }
  have two2 "(3 = 2) = F" { simp; arith }
  have same "(3 = 3) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wmore_def, one, select_yes, ok, wdeal_def, one, select_yes, two1, two2, select_no, same, u1, u2, got0, got1, got2, pc]; assumption
qed

theorem step_row_4: !y k z t t1 t2 t3 n e m v0 v1 v2 v3 q f R W r z1 c2 p h nf vf P.
  f p = y ==> WADD p 4 = q ==> go y R W r z1 c2 p h nf vf = wmore 1 0 4 k z t n e m R W r z1 c2 p h nf vf ==> MOD (t + 1) 32 = t1 ==> MOD (t + 2) 32 = t2 ==> MOD (t + 3) 32 = t3 ==> ~(n = 31) ==> e + z * 4 <= WORD ==> (!j. j < z * 4 ==> R (e + j)) ==>
  (!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 4 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i) ==> (!i. i < 16 ==> (if i < z then (if z * 1 + i < z * 4 then h (e + (z * 1 + i)) else 0) else 0) = vbyte v1 i) ==> (!i. i < 16 ==> (if i < z then (if z * 2 + i < z * 4 then h (e + (z * 2 + i)) else 0) else 0) = vbyte v2 i) ==> (!i. i < 16 ==> (if i < z then (if z * 3 + i < z * 4 then h (e + (z * 3 + i)) else 0) else 0) = vbyte v3 i) ==>
  returns f R W (Mach (UPDATE (setv (setv (setv (setv r t (vall v0)) t1 (vall v1)) t2 (vall v2)) t3 (vall v3)) n m) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have word "go y R W r z1 c2 p h nf vf = wmore 1 0 4 k z t n e m R W r z1 c2 p h nf vf" { assumption }
  have ok "aok R r n e (z * 4)" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have one "(1 = 1) = T" { simp }
  have keep0 "!i. i < 16 ==> (if i < z then (if z * 0 + i < z * 4 then h (e + (z * 0 + i)) else 0) else 0) = vbyte v0 i" { assumption }
  have keep1 "!i. i < 16 ==> (if i < z then (if z * 1 + i < z * 4 then h (e + (z * 1 + i)) else 0) else 0) = vbyte v1 i" { assumption }
  have keep2 "!i. i < 16 ==> (if i < z then (if z * 2 + i < z * 4 then h (e + (z * 2 + i)) else 0) else 0) = vbyte v2 i" { assumption }
  have keep3 "!i. i < 16 ==> (if i < z then (if z * 3 + i < z * 4 then h (e + (z * 3 + i)) else 0) else 0) = vbyte v3 i" { assumption }
  have u1 "MOD (t + 1) 32 = t1" { assumption }
  have u2 "MOD (t + 2) 32 = t2" { assumption }
  have u3 "MOD (t + 3) 32 = t3" { assumption }
  have got0 "!x. setv x t (wdealt 0 4 k z 0 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t (vall v0)"
  { intro; apply setv_same; intro; have own "wdealt 0 4 k z 0 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte v0 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep0; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got1 "!x. setv x t1 (wdealt 0 4 k z 1 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t1 (vall v1)"
  { intro; apply setv_same; intro; have own "wdealt 0 4 k z 1 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte v1 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep1; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got2 "!x. setv x t2 (wdealt 0 4 k z 2 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t2 (vall v2)"
  { intro; apply setv_same; intro; have own "wdealt 0 4 k z 2 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte v2 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep2; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have got3 "!x. setv x t3 (wdealt 0 4 k z 3 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0)) = setv x t3 (vall v3)"
  { intro; apply setv_same; intro; have own "wdealt 0 4 k z 3 (\i. if i < z * 4 then (h:num -> num) (e + i) else 0) i = vbyte v3 i" { have no "(0 = 1) = F" { simp; arith }; unfold [wdealt_def, wspot_def]; rewrite [no, select_no]; apply keep3; assumption }
    have yes "(i < 16) = T" { simp }; unfold [vall_def]; rewrite [own, yes, select_yes] }
  have two1 "(4 = 1) = F" { simp; arith }
  have two2 "(4 = 2) = F" { simp; arith }
  have two3 "(4 = 3) = F" { simp; arith }
  have same "(4 = 4) = T" { simp }
  apply enter "y" { assumption }
  rewrite [word, wmore_def, one, select_yes, ok, wdeal_def, one, select_yes, two1, two2, two3, select_no, same, u1, u2, u3, got0, got1, got2, got3, pc]; assumption
qed

theorem word_wmore: !q a l m o e t n b g k z d v R W (r:num -> num) z1 c p (h:num -> num) nf vf.
  r n = d ==> wmixed o = b ==> wcount o = g ==> wbyte e = k ==> 8 * (q + 1) = z ==> WADD d (if a = 0 then 0 else if m = 31 then z * g else r m) = v ==>
  go (Wide (Wmore q a l m o e t n)) R W r z1 c p h nf vf = wmore l b g k z t n d v R W r z1 c p h nf vf
proof
  intro; have own "r n = d" { assumption }; have x1 "wmixed o = b" { assumption }; have x2 "wcount o = g" { assumption }; have x3 "wbyte e = k" { assumption }; have x4 "8 * (q + 1) = z" { assumption }
  have at "WADD d (if a = 0 then 0 else if m = 31 then z * g else r m) = v" { assumption }
  rewrite [go_def, wgo_def, own, x1, x2, x3, x4, at]
qed

theorem deal_low: !b g k z t (x:num -> num) (r:num -> num) n. n < 64 ==> wdeal b g k z t x r n = r n
proof
  intro; have low "!(r:num -> num) d f. setv r d f n = r n" { intro; apply setv_low; assumption }
  unfold [wdeal_def]; cases "g = 1" { simp [low] } { cases "g = 2" { simp [low] } { cases "g = 3" { simp [low] } { simp [low] } } }
qed

theorem pick_deal: !g k j (h:num -> num) a (r:num -> num) d. k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> g = 2 \/ g = 3 \/ g = 4 ==> j < g ==>
  setv r d (wpick g k h a j) = setv r d (wdealt 1 g k 16 j (\p. if p < 16 * g then h (a + p) else 0))
proof
  intro; have some "0 < k" { cases h1 >> arith }
  apply setv_same; intro
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have whole "k * DIV i k + MOD i k = i" { cases parts; arith }
  have in "(DIV i k * g + j) * k + MOD i k < 16 * g" { cases h1 >> { cases h2 >> { simp_at whole [h1]; simp_at low [h1]; simp_at h3 [h2]; rewrite [h1, h2]; arith } } }
  have one "(1 = 1) = T" { simp }
  unfold [wpick_def, wdealt_def, wspot_def]; rewrite [one, select_yes]; simp [in]
qed

theorem fill_deal: !g k t a (h:num -> num) (r:num -> num). k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> g = 2 \/ g = 3 \/ g = 4 ==>
  wfill g k t a h r = wdeal 1 g k 16 t (\p. if p < 16 * g then h (a + p) else 0) r
proof
  intro; have each "!j (r:num -> num) d. j < g ==> setv r d (wpick g k h a j) = setv r d (wdealt 1 g k 16 j (\p. if p < 16 * g then h (a + p) else 0))" { intro; apply pick_deal >> assumption }
  have s0 "!(r:num -> num) d. setv r d (wpick g k h a 0) = setv r d (wdealt 1 g k 16 0 (\p. if p < 16 * g then h (a + p) else 0))" { intro; apply each; { arith | { cases h2 >> arith } } }
  have s1 "!(r:num -> num) d. setv r d (wpick g k h a 1) = setv r d (wdealt 1 g k 16 1 (\p. if p < 16 * g then h (a + p) else 0))" { intro; apply each; { arith | { cases h2 >> arith } } }
  have s2 "2 < g ==> !(r:num -> num) d. setv r d (wpick g k h a 2) = setv r d (wdealt 1 g k 16 2 (\p. if p < 16 * g then h (a + p) else 0))" { intro; apply each; { arith | { cases h2 >> arith } } }
  have s3 "3 < g ==> !(r:num -> num) d. setv r d (wpick g k h a 3) = setv r d (wdealt 1 g k 16 3 (\p. if p < 16 * g then h (a + p) else 0))" { intro; apply each; { arith | { cases h2 >> arith } } }
  have not "~(g = 1)" { cases h2 >> arith }
  have none "(g = 1) = F" { simp [not] }
  unfold [wfill_def, wdeal_def]; cases "g = 2"
  { have yes "(g = 2) = T" { simp [h3] }; rewrite [none, yes, select_no, select_yes, s0, s1] }
  { have two "(g = 2) = F" { simp [h3] }
    have t2 "!(r:num -> num) d. setv r d (wpick g k h a 2) = setv r d (wdealt 1 g k 16 2 (\p. if p < 16 * g then h (a + p) else 0))" { apply s2; cases h2 >> { arith | absurd } }
    cases "g = 3" { have yes "(g = 3) = T" { simp [h4] }; rewrite [none, two, yes, select_no, select_yes, s0, s1, t2] }
    { have t3 "!(r:num -> num) d. setv r d (wpick g k h a 3) = setv r d (wdealt 1 g k 16 3 (\p. if p < 16 * g then h (a + p) else 0))" { apply s3; cases h2 >> { arith | absurd } }
      have three "(g = 3) = F" { simp [h4] }; rewrite [none, two, three, select_no, s0, s1, t2, t3] } }
qed

theorem same_put: !(r:num -> num) n v. r n = v ==> UPDATE r n v = r
proof intro; ext; unfold [UPDATE_def]; cases "x = (n:num)" { simp; arith } { simp } qed

theorem word_wmany: !o e t n g k d v R W (r:num -> num) z1 c p (h:num -> num) nf vf.
  r n = d ==> wregs o = g ==> wbyte (MOD e 4) = k ==> n < 64 ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> g = 2 \/ g = 3 \/ g = 4 ==> d = v ==>
  go (Wide (Wmany 1 o e t n)) R W r z1 c p h nf vf = wmore 1 1 g k 16 t n d v R W r z1 c p h nf vf
proof
  intro; have own "r n = d" { assumption }; have x2 "wregs o = g" { assumption }; have x3 "wbyte (MOD e 4) = k" { assumption }; have same "d = v" { assumption }
  have one "(1 = 1) = T" { simp }
  have fill "wfill g k t d h r = wdeal 1 g k 16 t (\p. if p < 16 * g then h (d + p) else 0) r" { apply fill_deal >> assumption }
  have low "wdeal 1 g k 16 t (\p. if p < 16 * g then h (d + p) else 0) r n = d" { have e "wdeal 1 g k 16 t (\p. if p < 16 * g then h (d + p) else 0) r n = r n" { apply deal_low; assumption }; rewrite [e]; assumption }
  have keep "UPDATE (wdeal 1 g k 16 t (\p. if p < 16 * g then h (d + p) else 0) r) n d = wdeal 1 g k 16 t (\p. if p < 16 * g then h (d + p) else 0) r" { apply same_put; assumption }
  have back "v = d" { arith }
  rewrite [go_def, wgo_def, own, x2, x3, wmany_def, wmore_def, one, select_yes, back, fill, keep]
qed

theorem step_narrow: !g u o e d n m k w x q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wnarrow g u o e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> 2 * k = w ==> k = 1 \/ k = 2 \/ k = 4 ==>
  (!i. w * i + w <= 16 ==> wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i) = DIV (vlane w x i) (pow2 (8 * k))) ==>
  returns f R W (Mach (setv r d (\i. MOD (whalf g (lanes r d) (wput k (\i. DIV (vlane w x i) (pow2 (8 * k)))) i) 256)) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have some "0 < k" { cases h5 >> arith }
  have size "wbyte e = k" { assumption }; have two "2 * k = w" { assumption }
  have each "!i. w * i + w <= 16 ==> wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i) = DIV (vlane w x i) (pow2 (8 * k))" { assumption }
  have low "!i. i < 8 ==> wput k (\i. wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i)) i = wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i"
  { intro; note parts div_mod "i" "k"
    have small "MOD i k < k" { cases parts; assumption }
    have whole "k * DIV i k + MOD i k = i" { cases parts; arith }
    have wide "w = 2 * k" { arith }
    have room "w * DIV i k + w <= 16" { rewrite [wide]; cases h5 >> { simp_at whole [h5]; simp_at small [h5]; simp [h5]; arith } }
    have one "wround u o k (wlane w (lanes r n) (DIV i k)) (wlane w (lanes r m) (DIV i k)) = DIV (vlane w x (DIV i k)) (pow2 (8 * k))" { apply each; assumption }
    unfold [wput_def]; rewrite [one] }
  have same "setv r d (\i. MOD (whalf g (lanes r d) (wput k (\i. wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i))) i) 256) = setv r d (\i. MOD (whalf g (lanes r d) (wput k (\i. DIV (vlane w x i) (pow2 (8 * k)))) i) 256)"
  { apply setv_same; intro; unfold [whalf_def]; cases "g = 0"
    { cases "i < 8" { have e "wput k (\i. wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i)) i = wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i" { apply low; assumption }; simp [e] } { simp } }
    { cases "i < 8" { simp } { have e "wput k (\i. wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i)) (DIFF i 8) = wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) (DIFF i 8)" { apply low; diffs; arith }; simp [e] } } }
  apply enter "Wide (Wnarrow g u o e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, size, two, same, pc]; assumption
qed

theorem upper_digit: !s k w c x i. pow2 s = k ==> 2 * k = w ==> k * c = 8 ==> DIV 8 k = c ==> k = 1 \/ k = 2 \/ k = 4 ==> i < 8 ==>
  wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i = vbyte (lane_odd s x 0 0) i /\ (!y. vbyte (lane_odd s y x 0) (8 + i) = wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i)
proof
  intro; have some "0 < k" { cases h5 >> arith }
  have form "!a b. lane_odd s a b 0 = vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1))" { intro; apply odd_pick >> assumption }
  note parts div_mod "i" "k"
  have low "MOD i k < k" { cases parts; assumption }
  have whole "k * DIV i k + MOD i k = i" { cases parts; arith }
  have few "DIV i k < c" { cases h5 >> { simp_at whole [h5]; simp_at low [h5]; simp_at h3 [h5]; simp [h5]; arith } }
  have room "k * DIV i k + k <= 16" { cases h5 >> { simp_at whole [h5]; simp_at low [h5]; simp [h5]; arith } }
  have over "k * (c + DIV i k) + k <= 16" { have e "k * (c + DIV i k) = k * c + k * DIV i k" { ring [] }; cases h5 >> { simp_at whole [h5]; simp_at low [h5]; simp_at h3 [h5]; simp_at e [h5]; simp [h5]; arith } }
  have there "k * (c + DIV i k) + MOD i k = 8 + i" { have e "k * (c + DIV i k) = k * c + k * DIV i k" { ring [] }; arith }
  have wide "w = 2 * k" { arith }
  have split "vlane w x (DIV i k) = vlane k x (2 * DIV i k) + pow2 (8 * k) * vlane k x (2 * DIV i k + 1)" { apply lane_wide { assumption } { rewrite [reflexive] } }
  have pos "0 < pow2 (8 * k)" { apply pow2_pos }
  have small "vlane k x (2 * DIV i k) < pow2 (8 * k)" { apply vlane_small }
  have upper "DIV (vlane w x (DIV i k)) (pow2 (8 * k)) = vlane k x (2 * DIV i k + 1)" { rewrite [split]; apply arith_div "vlane k x (2 * DIV i k) + pow2 (8 * k) * vlane k x (2 * DIV i k + 1)" "pow2 (8 * k)" "vlane k x (2 * DIV i k + 1)" "vlane k x (2 * DIV i k)" >> { assumption | arith | ring [] } }
  have digit "MOD (DIV (vlane k x (2 * DIV i k + 1)) (octet_limit (MOD i k))) 256 = vbyte x (k * (2 * DIV i k + 1) + MOD i k)" { unfold [vlane_def]; apply load_digit { assumption } { intro; apply vbyte_small } }
  have left "wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i = vbyte x (k * (2 * DIV i k + 1) + MOD i k)" { have o "pow2 (8 * MOD i k) = octet_limit (MOD i k)" { rewrite [octet_pow] }; unfold [wput_def]; rewrite [upper, o, digit] }
  split
  { have go "vbyte (vput k (\i. if i < c then vlane k x (2 * i + 1) else vlane k 0 (2 * DIFF i c + 1))) (k * DIV i k + MOD i k) = (if DIV i k < c then vbyte x (k * (2 * DIV i k + 1) + MOD i k) else vbyte 0 (k * (2 * DIFF (DIV i k) c + 1) + MOD i k))" { apply picked_byte >> assumption }
    have yes "(DIV i k < c) = T" { simp [few] }
    unfold_at go [whole, yes, select_yes]; rewrite [left, form, h7] }
  { intro
    have go "vbyte (vput k (\i. if i < c then vlane k y (2 * i + 1) else vlane k x (2 * DIFF i c + 1))) (k * (c + DIV i k) + MOD i k) = (if c + DIV i k < c then vbyte y (k * (2 * (c + DIV i k) + 1) + MOD i k) else vbyte x (k * (2 * DIFF (c + DIV i k) c + 1) + MOD i k))" { apply picked_byte >> assumption }
    have no "(c + DIV i k < c) = F" { have n "~(c + DIV i k < c)" { arith }; simp [n] }
    have back "DIFF (c + DIV i k) c = DIV i k" { diffs; arith }
    unfold_at go [there, no, select_no, back]; rewrite [left, form, h7] }
qed

theorem step_narrow_low: !u o e d n m s k w c x q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wnarrow 0 u o e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> pow2 s = k ==> 2 * k = w ==> k * c = 8 ==> DIV 8 k = c ==> k = 1 \/ k = 2 \/ k = 4 ==>
  (!i. w * i + w <= 16 ==> wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i) = DIV (vlane w x i) (pow2 (8 * k))) ==>
  returns f R W (Mach (setv r d (vall (lane_odd s x 0 0))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have end "returns f R W (Mach (setv r d (vall (lane_odd s x 0 0))) z1 c2 q h nf vf) P" { assumption }
  have same "setv r d (\i. MOD (whalf 0 (lanes r d) (wput k (\i. DIV (vlane w x i) (pow2 (8 * k)))) i) 256) = setv r d (vall (lane_odd s x 0 0))"
  { apply setv_same; intro; have yes "(i < 16) = T" { simp }; have zero "(0 = 0) = T" { simp }
    have small "MOD (vbyte (lane_odd s x 0 0) i) 256 = vbyte (lane_odd s x 0 0) i" { unfold [vbyte_def]; arith }
    unfold [vall_def, whalf_def]; rewrite [zero, yes, select_yes]; cases "i < 8"
    { note both upper_digit "s" "k" "w" "c" "x" "i"
      have go "wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i = vbyte (lane_odd s x 0 0) i" { have b "wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i = vbyte (lane_odd s x 0 0) i /\ (!y. vbyte (lane_odd s y x 0) (8 + i) = wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) i)" { apply both >> assumption }; cases b; assumption }
      have t "(i < 8) = T" { simp [h12] }; rewrite [t, select_yes, go, small] }
    { have t "(i < 8) = F" { simp [h12] }
      have at "i = 8 + DIFF i 8" { diffs; arith }
      note both upper_digit "s" "k" "w" "c" "0" "DIFF i 8"
      have b "wput k (\i. DIV (vlane w 0 i) (pow2 (8 * k))) (DIFF i 8) = vbyte (lane_odd s 0 0 0) (DIFF i 8) /\ (!y. vbyte (lane_odd s y 0 0) (8 + DIFF i 8) = wput k (\i. DIV (vlane w 0 i) (pow2 (8 * k))) (DIFF i 8))" { apply both >> { assumption | { diffs; arith } } }
      have none "wput k (\i. DIV (vlane w 0 i) (pow2 (8 * k))) (DIFF i 8) = 0" { have lane "!i. vlane w 0 i = 0" { intro; unfold [vlane_def]; apply load_none; intro; apply zero_byte }; unfold [wput_def]; rewrite [lane]; have p1 "0 < pow2 (8 * k)" { apply pow2_pos }; have p2 "0 < pow2 (8 * MOD (DIFF i 8) k)" { apply pow2_pos }
        have d1 "DIV 0 (pow2 (8 * k)) = 0" { apply arith_div "0" "pow2 (8 * k)" "0" "0" >> arith }
        have d2 "DIV 0 (pow2 (8 * MOD (DIFF i 8) k)) = 0" { apply arith_div "0" "pow2 (8 * MOD (DIFF i 8) k)" "0" "0" >> arith }; rewrite [d1, d2]; arith }
      have go "vbyte (lane_odd s x 0 0) (8 + DIFF i 8) = 0" { cases b; rewrite [h14, none] }
      have back "8 + DIFF i 8 = i" { diffs; arith }
      have last "vbyte (lane_odd s x 0 0) i = 0" { unfold_at go [back]; assumption }
      rewrite [t, select_no, last]; arith } }
  apply step_narrow "0" "u" "o" "e" "d" "n" "m" "k" "w" "x" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { rewrite [same]; assumption }
qed

theorem step_narrow_high: !u o e d n m s k w c x y q f R W r z1 c2 p h nf vf P.
  f p = Wide (Wnarrow 1 u o e d n m) ==> WADD p 4 = q ==> wbyte e = k ==> pow2 s = k ==> 2 * k = w ==> k * c = 8 ==> DIV 8 k = c ==> k = 1 \/ k = 2 \/ k = 4 ==>
  (!i. w * i + w <= 16 ==> wround u o k (wlane w (lanes r n) i) (wlane w (lanes r m) i) = DIV (vlane w x i) (pow2 (8 * k))) ==>
  vget r d = vall (lane_odd s y 0 0) ==>
  returns f R W (Mach (setv r d (vall (lane_odd s y x 0))) z1 c2 q h nf vf) P ==>
  returns f R W (Mach r z1 c2 p h nf vf) P
proof
  intro; have some "0 < k" { cases h8 >> arith }
  have old "vget r d = vall (lane_odd s y 0 0)" { assumption }
  have form "!a b. lane_odd s a b 0 = vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1))" { intro; apply odd_pick >> assumption }
  have same "setv r d (\i. MOD (whalf 1 (lanes r d) (wput k (\i. DIV (vlane w x i) (pow2 (8 * k)))) i) 256) = setv r d (vall (lane_odd s y x 0))"
  { apply setv_same; intro; have yes "(i < 16) = T" { simp }; have zero "(1 = 0) = F" { simp; arith }
    have small "MOD (vbyte (lane_odd s y x 0) i) 256 = vbyte (lane_odd s y x 0) i" { unfold [vbyte_def]; arith }
    unfold [vall_def, whalf_def]; rewrite [zero, yes, select_yes, select_no]; cases "i < 8"
    { have t "(i < 8) = T" { simp [h13] }
      note parts div_mod "i" "k"
      have low "MOD i k < k" { cases parts; assumption }
      have whole "k * DIV i k + MOD i k = i" { cases parts; arith }
      have few "DIV i k < c" { cases h8 >> { simp_at whole [h8]; simp_at low [h8]; simp_at h6 [h8]; simp [h8]; arith } }
      have in "(DIV i k < c) = T" { simp [few] }
      have room "k * DIV i k + k <= 16" { cases h8 >> { simp_at whole [h8]; simp_at low [h8]; simp [h8]; arith } }
      have go "!b. vbyte (vput k (\i. if i < c then vlane k y (2 * i + 1) else vlane k b (2 * DIFF i c + 1))) (k * DIV i k + MOD i k) = (if DIV i k < c then vbyte y (k * (2 * DIV i k + 1) + MOD i k) else vbyte b (k * (2 * DIFF (DIV i k) c + 1) + MOD i k))" { intro; apply picked_byte >> assumption }
      have now "!b. vbyte (lane_odd s y b 0) i = vbyte y (k * (2 * DIV i k + 1) + MOD i k)" { intro; rewrite [form]; have g "vbyte (vput k (\i. if i < c then vlane k y (2 * i + 1) else vlane k b (2 * DIFF i c + 1))) (k * DIV i k + MOD i k) = (if DIV i k < c then vbyte y (k * (2 * DIV i k + 1) + MOD i k) else vbyte b (k * (2 * DIFF (DIV i k) c + 1) + MOD i k))" { apply go }; unfold_at g [whole, in, select_yes]; assumption }
      have was "lanes r d i = vbyte (lane_odd s y 0 0) i" { apply vget_byte >> assumption }
      have both "vbyte (lane_odd s y 0 0) i = vbyte (lane_odd s y x 0) i" { rewrite [now] }
      rewrite [t, select_yes, was, both, small] }
    { have t "(i < 8) = F" { simp [h13] }
      have at "8 + DIFF i 8 = i" { diffs; arith }
      note both upper_digit "s" "k" "w" "c" "x" "DIFF i 8"
      have b "wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) (DIFF i 8) = vbyte (lane_odd s x 0 0) (DIFF i 8) /\ (!y. vbyte (lane_odd s y x 0) (8 + DIFF i 8) = wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) (DIFF i 8))" { apply both >> { assumption | { diffs; arith } } }
      have go "vbyte (lane_odd s y x 0) (8 + DIFF i 8) = wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) (DIFF i 8)" { cases b; apply h15 }
      have last "wput k (\i. DIV (vlane w x i) (pow2 (8 * k))) (DIFF i 8) = vbyte (lane_odd s y x 0) i" { unfold_at go [at]; arith }
      rewrite [t, select_no, last, small] } }
  apply step_narrow "1" "u" "o" "e" "d" "n" "m" "k" "w" "x" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { rewrite [same]; assumption }
qed

theorem narrow_plain: !t k w a b (r:num -> num) n m i. pow2 t = w ==> 2 * k = w ==> vget r n = vall a ==> vget r m = vall b ==> w * i + w <= 16 ==>
  wround 0 4 k (wlane w (lanes r n) i) (wlane w (lanes r m) i) = DIV (vlane w (lane_add t a b 0) i) (pow2 (8 * k))
proof
  intro; have size "pow2 t = w" { assumption }; have wide "8 * w = 16 * k" { arith }
  have x "wlane w (lanes r n) i = vlane w a i" { apply wlane_vget >> assumption }
  have y "wlane w (lanes r m) i = vlane w b i" { apply wlane_vget >> assumption }
  have sum "vlane w (vput w (\i. vlane w a i + vlane w b i)) i = MOD (vlane w a i + vlane w b i) (pow2 (8 * w))" { apply vlane_vput "w" "\i. vlane w a i + vlane w b i" "i"; assumption }
  have four "(4 = 4) = T" { simp }; have none "vlane w a i + vlane w b i + 0 * pow2 (DIFF (8 * k) 1) = vlane w a i + vlane w b i" { arith }
  unfold [wround_def, lane_add_def, lane_two_def]; rewrite [x, y, four, select_yes, size, sum, none, wide]
qed

theorem narrow_rounded: !t k w a b g (r:num -> num) n m i. pow2 t = w ==> 2 * k = w ==> vget r n = vall a ==> vget r m = vall b ==> w * i + w <= 16 ==> pow2 (DIFF (8 * k) 1) = g ==> g < pow2 (8 * w) ==>
  wround 1 4 k (wlane w (lanes r n) i) (wlane w (lanes r m) i) = DIV (vlane w (lane_add t (lane_add t a b 0) (lane_spread t g 0 0) 0) i) (pow2 (8 * k))
proof
  intro; have size "pow2 t = w" { assumption }; have wide "16 * k = 8 * w" { arith }; have half "pow2 (DIFF (8 * k) 1) = g" { assumption }
  have x "wlane w (lanes r n) i = vlane w a i" { apply wlane_vget >> assumption }
  have y "wlane w (lanes r m) i = vlane w b i" { apply wlane_vget >> assumption }
  have sum "!v u. vlane w (vput w (\i. vlane w v i + vlane w u i)) i = MOD (vlane w v i + vlane w u i) (pow2 (8 * w))" { intro; apply vlane_vput "w" "\i. vlane w v i + vlane w u i" "i"; assumption }
  have all "vlane w (lane_spread t g 0 0) i = g" { apply spread_vlane >> assumption }
  have pos "0 < pow2 (8 * w)" { apply pow2_pos }
  have turn "MOD (MOD (vlane w a i + vlane w b i) (pow2 (8 * w)) + g) (pow2 (8 * w)) = MOD (vlane w a i + vlane w b i + g) (pow2 (8 * w))" { have e "MOD (g + MOD (vlane w a i + vlane w b i) (pow2 (8 * w))) (pow2 (8 * w)) = MOD (g + (vlane w a i + vlane w b i)) (pow2 (8 * w))" { apply mod_carry; assumption }; have l "MOD (vlane w a i + vlane w b i) (pow2 (8 * w)) + g = g + MOD (vlane w a i + vlane w b i) (pow2 (8 * w))" { arith }; have m2 "g + (vlane w a i + vlane w b i) = vlane w a i + vlane w b i + g" { arith }; rewrite [l, e, m2] }
  have four "(4 = 4) = T" { simp }; have unit "1 * g = g" { arith }
  unfold [wround_def, lane_add_def, lane_two_def]; rewrite [x, y, four, select_yes, size, sum, all, half, unit, wide, turn]
qed

theorem narrow_half: !t v k w a g (r:num -> num) n m i. pow2 t = w ==> 2 * k = w ==> vget r n = vall a ==> vget r m = vall (lane_spread v 0 0 0) ==> w * i + w <= 16 ==> pow2 (DIFF (8 * k) 1) = g ==> g < pow2 (8 * w) ==>
  wround 1 4 k (wlane w (lanes r n) i) (wlane w (lanes r m) i) = DIV (vlane w (lane_add t a (lane_spread t g 0 0) 0) i) (pow2 (8 * k))
proof
  intro; have size "pow2 t = w" { assumption }; have wide "16 * k = 8 * w" { arith }; have half "pow2 (DIFF (8 * k) 1) = g" { assumption }
  have x "wlane w (lanes r n) i = vlane w a i" { apply wlane_vget >> assumption }
  have y "wlane w (lanes r m) i = vlane w (lane_spread v 0 0 0) i" { apply wlane_vget >> assumption }
  have none "vlane w (lane_spread v 0 0 0) i = 0" { have z "lane_spread v 0 0 0 = 0" { apply spread_none }; unfold [vlane_def]; rewrite [z]; apply load_none; intro; apply zero_byte }
  have sum "vlane w (vput w (\i. vlane w a i + vlane w (lane_spread t g 0 0) i)) i = MOD (vlane w a i + vlane w (lane_spread t g 0 0) i) (pow2 (8 * w))" { apply vlane_vput "w" "\i. vlane w a i + vlane w (lane_spread t g 0 0) i" "i"; assumption }
  have all "vlane w (lane_spread t g 0 0) i = g" { apply spread_vlane >> assumption }
  have four "(4 = 4) = T" { simp }; have unit "vlane w a i + 0 + 1 * g = vlane w a i + g" { arith }
  unfold [wround_def, lane_add_def, lane_two_def]; rewrite [x, y, none, four, select_yes, size, sum, all, half, unit, wide]
qed

theorem row_whole: !j g (h:num -> num) a b v. (!i. i < 16 * g ==> h (a + i) < 256) ==> j < g ==> a + 16 * j = b ==> load 16 h b = v ==>
  !i. i < 16 ==> (if i < 16 then (if 16 * j + i < 16 * g then h (a + (16 * j + i)) else 0) else 0) = vbyte v i
proof
  intro; have at "a + 16 * j = b" { assumption }
  have from "load 16 h (a + 16 * j) = v" { rewrite [at]; assumption }
  have go "vbyte v i = (if 16 * j + i < 16 * g then h (a + (16 * j + i)) else 0)" { apply load_spot >> { assumption | arith } }
  have yes "(i < 16) = T" { simp }
  rewrite [yes, select_yes, go]
qed

theorem row_half: !j g (h:num -> num) a b v. (!i. i < 8 * g ==> h (a + i) < 256) ==> j < g ==> a + 8 * j = b ==> load 8 h b = v ==>
  !i. i < 16 ==> (if i < 8 then (if 8 * j + i < 8 * g then h (a + (8 * j + i)) else 0) else 0) = vbyte (lane_join 3 v 0 0) i
proof
  intro; have bytes "!i. i < 8 * g ==> h (a + i) < 256" { assumption }
  have back "v = load 8 h b" { rewrite [h4] }
  have at "b = a + 8 * j" { arith }
  have go "vbyte (lane_join 3 v 0 0) i = (if i < 8 then vbyte v i else vbyte 0 (DIFF i 8))" { apply join_byte; assumption }
  have none "vbyte 0 (DIFF i 8) = 0" { apply zero_byte }
  rewrite [go, none]; cases "i < 8"
  { have in "8 * j + i < 8 * g" { arith }
    have own "vbyte (load 8 h b) i = h (b + i)" { unfold [vbyte_def]; apply load_digit { assumption } { intro; rewrite [at]; have e "a + 8 * j + i' = a + (8 * j + i')" { arith }; rewrite [e]; apply bytes; arith } }
    have there "b + i = a + (8 * j + i)" { arith }
    simp [in]; rewrite [back, own, there] }
  { simp }
qed

theorem level_minus: !a b c d. a + d = c + b ==> b <= WORD ==> d <= WORD ==> WSUB a b = WSUB c d
proof
  intro; unfold [WSUB_def]
  have same "a + DIFF WORD b = c + DIFF WORD d" { diffs; arith }
  rewrite [same]
qed

theorem wrap_same: !x y. x = y ==> x < 18446744073709551616 ==> x = MOD y 18446744073709551616
proof
  intro; have go "MOD y 18446744073709551616 = x" { apply arith_mod "y" "18446744073709551616" "0" "x" >> arith }
  rewrite [go]
qed

theorem above_yes: !x w nf vf. w < x ==> aholds 8 (x = w) (w <= x) nf vf = T
proof intro; have l "w <= x" { arith }; have n "~(x = w)" { intro; arith }; simp [aholds_def, l, n] qed

theorem above_no: !x w nf vf. x <= w ==> aholds 8 (x = w) (w <= x) nf vf = F
proof intro; simp [aholds_def]; intro; arith qed

theorem within_yes: !x w nf vf. x <= w ==> aholds 9 (x = w) (w <= x) nf vf = T
proof intro; simp [aholds_def]; intro; arith qed

theorem within_no: !x w nf vf. w < x ==> aholds 9 (x = w) (w <= x) nf vf = F
proof intro; have l "w <= x" { arith }; have n "~(x = w)" { intro; arith }; simp [aholds_def, l, n] qed

theorem or_contains: !n a b. a < pow2 n ==> a <= bitw or_bit n a b
proof
  apply num_induct
  { intro; unfold_at h1 [pow2_zero]; arith }
  { intro; unfold_at h2 [pow2_suc]
    have two "0 < 2" { arith }
    note da div_mod "a" "2"; note db div_mod "b" "2"
    have past "DIV a 2 <= bitw or_bit n (DIV a 2) (DIV b 2)" { apply h1; arith }
    have low "MOD a 2 <= or_bit (MOD a 2) (MOD b 2)"
    { have c "MOD a 2 = 0 \/ MOD a 2 = 1" { arith }; have d "MOD b 2 = 0 \/ MOD b 2 = 1" { arith }; cases c >> { cases d >> simp [or_bit_def] } }
    rewrite [bitw_suc]; arith }
qed

define clear_bytes v = !i. i < 16 ==> vbyte v i = 0;

theorem clear_left: !a b. clear_bytes (lane_or 0 a b 0) ==> clear_bytes a
proof
  unfold [clear_bytes_def]; intro
  have c "vbyte (lane_or 0 a b 0) i = 0" { apply h1; assumption }
  have o "vbyte (lane_or 0 a b 0) i = BOR (vbyte a i) (vbyte b i)" { apply look_or; assumption }
  have l "vbyte a i <= BOR (vbyte a i) (vbyte b i)" { unfold [BOR_def]; apply or_contains; rewrite [pow2_64]; note z vbyte_small "a" "i"; arith }
  arith
qed

theorem clear_right: !a b. clear_bytes (lane_or 0 a b 0) ==> clear_bytes b
proof
  unfold [clear_bytes_def]; intro
  have c "vbyte (lane_or 0 a b 0) i = 0" { apply h1; assumption }
  have o "vbyte (lane_or 0 a b 0) i = BOR (vbyte a i) (vbyte b i)" { apply look_or; assumption }
  note swap bor_comm "vbyte a i" "vbyte b i"
  have l "vbyte b i <= BOR (vbyte b i) (vbyte a i)" { unfold [BOR_def]; apply or_contains; rewrite [pow2_64]; note z vbyte_small "b" "i"; arith }
  arith
qed

theorem clear_lane: !s k v i. pow2 s = k ==> k * i + k <= 16 ==> clear_bytes v ==> lane_at s v i 0 = 0
proof
  intro
  have same "lane_at s v i 0 = lane_at s 0 i 0"
  { unfold [lane_at_def, vlane_def]; rewrite [h1]; apply load_same; intro; rewrite [zero_byte]; unfold_at h3 [clear_bytes_def]; apply h3; arith }
  rewrite [same, lane_none]
qed

define byte_max x y = wthree 1 12 8 0 x y;

theorem max_parts: !x y. x < 256 ==> y < 256 ==> byte_max x y < 256 /\ x <= byte_max x y /\ y <= byte_max x y
proof
  intro; unfold [byte_max_def, wthree_def, wless_def]
  cases "x < y" >> { simp [h3]; arith }
qed

theorem max_four: !(f:num -> num). (!i. i < 4 ==> f i < 256) ==> wfour byte_max f < 256 /\ (!i. i < 4 ==> f i <= wfour byte_max f)
proof
  intro; unfold [wfour_def]
  have a "byte_max (f 0) (f 1) < 256 /\ f 0 <= byte_max (f 0) (f 1) /\ f 1 <= byte_max (f 0) (f 1)" { apply max_parts >> { apply h1; arith } }
  have b "byte_max (f 2) (f 3) < 256 /\ f 2 <= byte_max (f 2) (f 3) /\ f 3 <= byte_max (f 2) (f 3)" { apply max_parts >> { apply h1; arith } }
  cases a; cases b
  have c "byte_max (byte_max (f 0) (f 1)) (byte_max (f 2) (f 3)) < 256 /\ (byte_max (f 0) (f 1)) <= byte_max (byte_max (f 0) (f 1)) (byte_max (f 2) (f 3)) /\ (byte_max (f 2) (f 3)) <= byte_max (byte_max (f 0) (f 1)) (byte_max (f 2) (f 3))" { apply max_parts >> arith }; cases c
  split
  { arith }
  { intro; have which "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
    cases which >> { rewrite [h12]; arith } }
qed

define max_part (f:num -> num) i = wfour byte_max (\j. f (4 * i + j));

theorem max_all: !(f:num -> num). (!i. i < 16 ==> f i < 256) ==> wfour byte_max (max_part f) < 256 /\ (!i. i < 16 ==> f i <= wfour byte_max (max_part f))
proof
  intro
  have part "!i. i < 4 ==> max_part f i < 256 /\ (!j. j < 4 ==> f (4 * i + j) <= max_part f i)"
  { intro; unfold [max_part_def]; apply max_four "\j. f (4 * i + j)"; intro; apply h1; arith }
  have all "wfour byte_max (max_part f) < 256 /\ (!i. i < 4 ==> max_part f i <= wfour byte_max (max_part f))"
  { apply max_four; intro; have one "max_part f i < 256 /\ (!j. j < 4 ==> f (4 * i + j) <= max_part f i)" { apply part; assumption }; cases one; assumption }
  cases all; split { assumption }
  { intro; have four "0 < 4" { arith }; note by div_mod "i" "4"
    have one "max_part f (DIV i 4) < 256 /\ (!j. j < 4 ==> f (4 * DIV i 4 + j) <= max_part f (DIV i 4))" { apply part; arith }
    cases one
    have high "max_part f (DIV i 4) <= wfour byte_max (max_part f)" { apply h3; arith }
    have low "f (4 * DIV i 4 + MOD i 4) <= max_part f (DIV i 4)" { apply h6; arith }
    have same "4 * DIV i 4 + MOD i 4 = i" { arith }; unfold_at low [same]; arith }
qed

theorem max_wall: !(f:num -> num). wall 1 (wthree 1 12 8 0) f = wfour byte_max (max_part f)
proof
  intro; unfold [wall_def, wfour_def, max_part_def, byte_max_def]; simp []
qed

theorem max_clear: !v. lane_at 0 (lane_join 3 (lane_largest 0 v 0 0) 0 0) 0 0 = 0 ==> clear_bytes v
proof
  intro
  have same "lane_largest 0 v 0 0 = wfour byte_max (max_part (vbyte v))"
  { have first "!i. vlane 1 v i = vbyte v i" { intro; have here "1 * i = i" { arith }; unfold [vlane_def]; rewrite [here, load_one] }
    have all "wall 1 (wthree 1 12 8 0) (vlane 1 v) = wall 1 (wthree 1 12 8 0) (vbyte v)" { apply wall_same { arith } { intro; apply first } }
    unfold [lane_largest_def]; have eight "8 * 1 = 8" { arith }; rewrite [pow2_zero, eight, all, max_wall] }
  have small "wfour byte_max (max_part (vbyte v)) < 256 /\ (!i. i < 16 ==> vbyte v i <= wfour byte_max (max_part (vbyte v)))" { apply max_all; intro; apply vbyte_small }
  cases small
  have low "!a. a < 256 ==> lane_at 0 (lane_join 3 a 0 0) 0 0 = a"
  { intro
    have pick "lane_at 0 (lane_join 3 a 0 0) 0 0 = lane_at 0 a 0 0" { apply join_low "0" "3" "1" { simp [pow2_num] } { arith } }
    rewrite [pick, look_byte]; unfold [vbyte_def]; rewrite [octet_pow]; simp [pow2_num]; arith }
  have z "lane_at 0 (lane_join 3 (lane_largest 0 v 0 0) 0 0) 0 0 = lane_largest 0 v 0 0" { apply low; arith }
  unfold [clear_bytes_def]; intro; have one "vbyte v i <= wfour byte_max (max_part (vbyte v))" { apply h3; assumption }; arith
qed

theorem clear_or: !s k c a b. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> clear_bytes (lane_or s a b 0) ==> clear_bytes (lane_or 0 a b 0)
proof
  unfold [clear_bytes_def]; intro
  have o "lane_at 0 (lane_or s a b 0) i 0 = lane_at 0 (lane_or 0 a b 0) i 0" { apply other_or "0" "s" "1" "k" "16" "c" >> { assumption | arith | simp [pow2_num] } }
  have c "vbyte (lane_or s a b 0) i = 0" { apply h4; assumption }
  unfold_at o [look_byte]; arith
qed
