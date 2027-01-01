define score_table v x f n =
  !i. i < 16 ==> vbyte v i = (if vbyte x i < n then f (vbyte x i) else 0);

theorem score_initial: !t x f.
  (!j. j < 16 ==> vbyte t j = f j) ==>
  score_table (lane_look 0 t x 0) x f 16
proof
  intro; unfold [score_table_def]; intro
  have start "vbyte (lane_look 0 t x 0) i = (if vbyte x i < 16 then vbyte t (vbyte x i) else 0)"
  { apply look_first; assumption }
  rewrite [start]; cases "vbyte x i < 16" >> { simp [h3] >> { apply h1; assumption } }
qed

theorem score_extend: !v t x f n m.
  score_table v x f n ==> 0 < n ==> n <= 240 ==> m = n + 16 ==>
  (!j. j < 16 ==> vbyte t j = f (n + j)) ==>
  score_table (lane_or 0 v (lane_look 0 t (lane_sub 0 x (lane_spread 0 n 0 0) 0) 0) 0) x f m
proof
  intro; unfold_at h1 [score_table_def]; unfold [score_table_def]; intro
  have left "vbyte v i = (if vbyte x i < n then f (vbyte x i) else 0)" { apply h1; assumption }
  have right "vbyte (lane_look 0 t (lane_sub 0 x (lane_spread 0 n 0 0) 0) 0) i = (if n <= vbyte x i /\ vbyte x i < n + 16 then vbyte t (DIFF (vbyte x i) n) else 0)"
  { apply look_piece >> assumption }
  have join "vbyte (lane_or 0 v (lane_look 0 t (lane_sub 0 x (lane_spread 0 n 0 0) 0) 0) 0) i = BOR (vbyte v i) (vbyte (lane_look 0 t (lane_sub 0 x (lane_spread 0 n 0 0) 0) 0) i)"
  { apply look_or; assumption }
  rewrite [join]
  cases "vbyte x i < n"
  { have small "vbyte x i < m" { arith }
    have no "~(n <= vbyte x i)" { arith }
    have zero "vbyte (lane_look 0 t (lane_sub 0 x (lane_spread 0 n 0 0) 0) 0) i = 0"
    { rewrite [right]; simp [no] }
    rewrite [zero, look_none]; rewrite [left, h7, small] }
  { have zero "vbyte v i = 0" { rewrite [left]; simp [h7] }
    have enough "n <= vbyte x i" { arith }
    rewrite [zero, look_rest]; rewrite [right, h4, enough]
    cases "vbyte x i < n + 16"
    { have back "n + DIFF (vbyte x i) n = vbyte x i" { diffs; arith }
      have use "vbyte t (DIFF (vbyte x i) n) = f (n + DIFF (vbyte x i) n)" { apply h5; diffs; arith }
      simp [h8, use, back] }
    { simp [h8] } }
qed

define score_map v x f =
  !i. i < 16 ==> lane_at 0 v i 0 = f (lane_at 0 x i 0);

theorem score_use_table: !v x f n g.
  score_table v x f n ==>
  (!b. b < 256 ==> (if b < n then f b else 0) = g b) ==>
  score_map v x g
proof
  intro; unfold_at h1 [score_table_def]; unfold [score_map_def]; intro
  have now "vbyte v i = (if vbyte x i < n then f (vbyte x i) else 0)" { apply h1; assumption }
  rewrite [look_byte, now]; apply h2; apply vbyte_small
qed

theorem score_unit: !v w x f (p:num -> bool) g.
  score_map v x f ==>
  (!i. i < 16 ==> lane_at 0 w i 0 = (if p (lane_at 0 x i 0) then 255 else 0)) ==>
  (!b. b < 256 ==> f b + (if p b then 1 else 0) = g b /\ g b < 256) ==>
  score_map (lane_sub 0 v w 0) x g
proof
  intro; unfold_at h1 [score_map_def]; unfold [score_map_def]; intro
  have sub "lane_at 0 (lane_sub 0 v w 0) i 0 = MOD (lane_at 0 v i 0 + DIFF 256 (lane_at 0 w i 0)) 256"
  { apply at_sub "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have old "lane_at 0 v i 0 = f (lane_at 0 x i 0)" { apply h1; assumption }
  have bits "lane_at 0 w i 0 = (if p (lane_at 0 x i 0) then 255 else 0)" { apply h2; assumption }
  have facts "f (lane_at 0 x i 0) + (if p (lane_at 0 x i 0) then 1 else 0) = g (lane_at 0 x i 0) /\ g (lane_at 0 x i 0) < 256"
  { apply h3; rewrite [look_byte]; apply vbyte_small }
  cases facts; rewrite [sub, old, bits]
  cases "p (lane_at 0 x i 0)"
  { have on "(if p (lane_at 0 x i 0) then 1 else 0) = 1" { simp [h7] }
    unfold_at h5 [on]; simp [h7] >> arith }
  { have off "(if p (lane_at 0 x i 0) then 1 else 0) = 0" { simp [h7] }
    unfold_at h5 [off]; simp [h7] >> arith }
qed

theorem score_pair: !a b f.
  (!j. j < 8 ==> vbyte a j = f j) ==>
  (!j. j < 8 ==> vbyte b j = f (8 + j)) ==>
  !j. j < 16 ==> vbyte (lane_join 3 a b 0) j = f j
proof
  intro
  have both "vbyte (lane_join 3 a b 0) j = (if j < 8 then vbyte a j else vbyte b (DIFF j 8))"
  { apply join_byte; assumption }
  rewrite [both]; cases "j < 8"
  { simp [h4]; apply h1; assumption }
  { have back "8 + DIFF j 8 = j" { diffs; arith }
    have taken "vbyte b (DIFF j 8) = f (8 + DIFF j 8)" { apply h2; diffs; arith }
    simp [h4, taken, back] }
qed

theorem score_byte: !v x f y i.
  score_map v x f ==> i < 16 ==> lane_at 0 x i 0 = y ==> lane_at 0 v i 0 = f y
proof
  intro; unfold_at h1 [score_map_def]
  have at "lane_at 0 v i 0 = f (lane_at 0 x i 0)" { apply h1; assumption }
  rewrite [at, h3]
qed

theorem score_repeat: !w f.
  (!j. j < 8 ==> vbyte w j = f j) ==>
  (!j. j < 8 ==> vbyte w j = f (8 + j)) ==>
  !j. j < 16 ==> vbyte (lane_spread 3 w 0 0) j = f j
proof
  intro
  have step "!i t k. i < 2 ==> t < 8 ==> k = 8 * i + t ==> vbyte (lane_spread 3 w 0 0) k = vbyte w t"
  { intro; have len "pow2 3 = 8" { simp [pow2_num] }
    unfold [lane_spread_def]; rewrite [len, h6]
    have e "vbyte (vput 8 (\z. w)) (8 * i + t) = MOD (DIV w (octet_limit t)) 256" { apply vput_byte "8" "\z. w" "i" "t" >> arith }
    rewrite [e]; unfold [vbyte_def] }
  cases "j < 8"
  { have e "vbyte (lane_spread 3 w 0 0) j = vbyte w j" { apply step "0" "j" >> arith }
    rewrite [e]; apply h1; assumption }
  { have e "vbyte (lane_spread 3 w 0 0) j = vbyte w (DIFF j 8)" { apply step "1" "DIFF j 8" >> { diffs; arith } }
    have k "vbyte w (DIFF j 8) = f (8 + DIFF j 8)" { apply h2; diffs; arith }
    have r "8 + DIFF j 8 = j" { diffs; arith }
    rewrite [e, k, r] }
qed

theorem score_rebase: !v x f a k g.
  score_table v (lane_sub 0 x (lane_spread 0 a 0 0) 0) f k ==>
  0 < a ==> 0 < k ==> a + k <= 256 ==>
  (!j. j < k ==> f j = g (a + j)) ==>
  (!b. b < 256 ==> (b < a \/ a + k <= b) ==> g b = 0) ==>
  score_map v x g
proof
  intro; unfold_at h1 [score_table_def]; unfold [score_map_def]; intro
  have prev "vbyte v i = (if vbyte (lane_sub 0 x (lane_spread 0 a 0 0) 0) i < k then f (vbyte (lane_sub 0 x (lane_spread 0 a 0 0) 0) i) else 0)"
  { apply h1; assumption }
  have at "vbyte (lane_sub 0 x (lane_spread 0 a 0 0) 0) i = MOD (vbyte x i + DIFF 256 a) 256" { apply look_past >> arith }
  have small "vbyte x i < 256" { apply vbyte_small }
  rewrite [look_byte, prev, at]
  cases "a <= vbyte x i"
  { cases "vbyte x i < a + k"
    { have short "MOD (vbyte x i + DIFF 256 a) 256 < k" { diffs; arith }
      have back "a + MOD (vbyte x i + DIFF 256 a) 256 = vbyte x i" { diffs; arith }
      have right "f (MOD (vbyte x i + DIFF 256 a) 256) = g (a + MOD (vbyte x i + DIFF 256 a) 256)" { apply h5; assumption }
      simp [short, right, back] }
    { have outside "~(MOD (vbyte x i + DIFF 256 a) 256 < k)" { diffs; arith }
      have zero "g (vbyte x i) = 0" { apply h6 { assumption } { right; arith } }
      simp [outside, zero] } }
  { have outside "~(MOD (vbyte x i + DIFF 256 a) 256 < k)" { diffs; arith }
    have zero "g (vbyte x i) = 0" { apply h6 { assumption } { left; arith } }
    simp [outside, zero] }
qed
