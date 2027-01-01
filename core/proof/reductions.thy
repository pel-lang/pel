define lane_phase v a b = MOD (v + b) 256 = MOD a 256;
define lane_combines u a b = MOD u 256 = MOD (a + b) 256;
define lane_opposites u v = MOD (u + v) 256 = 0;

theorem lane_phase_step: !m a b i j. lane_phase b m j ==> lane_phase a i m ==> lane_phase (a + b) i j
proof intro; unfold_at h1 [lane_phase_def]; unfold_at h2 [lane_phase_def]; unfold [lane_phase_def]; arith qed

theorem lane_combines_step: !a b c d e f. lane_combines a b c ==> lane_combines d e f ==> lane_combines (a + d) (b + e) (c + f)
proof intro; unfold_at h1 [lane_combines_def]; unfold_at h2 [lane_combines_def]; unfold [lane_combines_def]; arith qed

theorem lane_opposite_step: !a b x y. lane_opposites a b ==> lane_opposites x y ==> lane_opposites (a + x) (b + y)
proof intro; unfold_at h1 [lane_opposites_def]; unfold_at h2 [lane_opposites_def]; unfold [lane_opposites_def]; arith qed

theorem lane_phases_combine: !c a b i j p q. lane_combines c a b ==> lane_phase a i j ==> lane_phase b p q ==> lane_phase c (i + p) (j + q)
proof intro; unfold_at h1 [lane_combines_def]; unfold_at h2 [lane_phase_def]; unfold_at h3 [lane_phase_def]; unfold [lane_phase_def]; arith qed

theorem lane_phase_flip: !n i j a b. lane_phase a i j ==> lane_opposites b a ==> j = i + n ==> n < 256 ==> MOD b 256 = n
proof intro; unfold_at h1 [lane_phase_def]; unfold_at h2 [lane_opposites_def]; arith qed

theorem lane_sum_add: !a b.
  lane_combines (lane_sum 0 (lane_add 0 a b 0) 0 0) (lane_sum 0 a 0 0) (lane_sum 0 b 0 0)
proof
  intro
  have each "!i. i < 16 ==> lane_combines (lane_at 0 (lane_add 0 a b 0) i 0) (lane_at 0 a i 0) (lane_at 0 b i 0)"
  { intro
    have e "lane_at 0 (lane_add 0 a b 0) i 0 = MOD (lane_at 0 a i 0 + lane_at 0 b i 0) 256"
    { apply at_add "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
    unfold [lane_combines_def]; rewrite [e]; arith }
  rewrite [sum_lanes_0]
  repeat { apply lane_combines_step }
  apply each; arith
qed

theorem lane_sum_negative: !v.
  lane_opposites (lane_sum 0 (lane_sub 0 (lane_spread 0 0 0 0) v 0) 0 0) (lane_sum 0 v 0 0)
proof
  intro
  have each "!i. i < 16 ==> lane_opposites (lane_at 0 (lane_sub 0 (lane_spread 0 0 0 0) v 0) i 0) (lane_at 0 v i 0)"
  { intro
    have e "lane_at 0 (lane_sub 0 (lane_spread 0 0 0 0) v 0) i 0 = MOD (lane_at 0 (lane_spread 0 0 0 0) i 0 + DIFF 256 (lane_at 0 v i 0)) 256"
    { apply at_sub "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
    have z "lane_at 0 (lane_spread 0 0 0 0) i 0 = MOD 0 256"
    { apply at_spread "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
    have small "lane_at 0 v i 0 < 256" { apply lane_limit; simp [pow2_num] }
    unfold [lane_opposites_def]; rewrite [e, z]; diffs; arith }
  rewrite [sum_lanes_0]
  repeat { apply lane_opposite_step }
  apply each; arith
qed

define counts_hits (f:num -> num) (p:num -> bool) = f 0 = 0 /\ (!i. f (i + 1) = (if p i then f i + 1 else f i));

theorem and_choice: !(p:bool) (q:bool) (a:num) b.
  (if p /\ q then a else b) = (if p then (if q then a else b) else b)
proof intro; cases "p:bool" >> { cases "q:bool" >> { simp [h1, h2] } } qed

theorem or_choice: !(p:bool) (q:bool) (a:num) b.
  (if p \/ q then a else b) = (if p then a else (if q then a else b))
proof intro; cases "p:bool" >> { cases "q:bool" >> { simp [h1, h2] } } qed

theorem not_choice: !(p:bool) (a:num) b.
  (if ~p then a else b) = (if p then b else a)
proof intro; cases "p:bool" >> { simp [h1] } qed

theorem equal_choice: !(a:num) b (x:num) y. (if a = b then x else y) = (if b = a then x else y)
proof
  intro; cases "a = b"
  { rewrite [h1] }
  { have no "~(b = a)" { arith }; simp [h1, no] }
qed

theorem counts_limit: !f p. counts_hits f p ==> !n. f n <= n
proof
  intro; unfold_at h1 [counts_hits_def]; cases h1
  gen "n"; apply num_induct { arith }
  { intro
    have e "f (n + 1) = (if p n then f n + 1 else f n)" { apply h2 }
    have s "SUC n = n + 1" { arith }
    rewrite [s, e]; cases "p n" >> { simp [h4]; arith } }
qed

theorem count_change: !a b P. b = (if P then a + 1 else a) ==> lane_phase (if P then 255 else 0) a b
proof
  intro; unfold [lane_phase_def]; rewrite [h1]; cases "P:bool" >> { simp [h2]; arith }
qed

theorem count_block: !v f p n.
  counts_hits f p ==>
  (!i. i < 16 ==> lane_at 0 v i 0 = (if p (n + i) then 255 else 0)) ==>
  lane_phase (lane_sum 0 v 0 0) (f n) (f (n + 16))
proof
  intro
  have step "!i j. i < 16 ==> j = i + 1 ==> lane_phase (lane_at 0 v i 0) (f (n + i)) (f (n + j))"
  { intro
    have e "lane_at 0 v i 0 = (if p (n + i) then 255 else 0)" { apply h2; assumption }
    have s "n + j = (n + i) + 1" { arith }
    rewrite [e, s]; apply count_change; unfold_at h1 [counts_hits_def]; cases h1; apply h5 }
  rewrite [sum_lanes_0]
  apply lane_phase_step "f (n + 15)" { apply step >> arith }
  apply lane_phase_step "f (n + 14)" { apply step >> arith }
  apply lane_phase_step "f (n + 13)" { apply step >> arith }
  apply lane_phase_step "f (n + 12)" { apply step >> arith }
  apply lane_phase_step "f (n + 11)" { apply step >> arith }
  apply lane_phase_step "f (n + 10)" { apply step >> arith }
  apply lane_phase_step "f (n + 9)" { apply step >> arith }
  apply lane_phase_step "f (n + 8)" { apply step >> arith }
  apply lane_phase_step "f (n + 7)" { apply step >> arith }
  apply lane_phase_step "f (n + 6)" { apply step >> arith }
  apply lane_phase_step "f (n + 5)" { apply step >> arith }
  apply lane_phase_step "f (n + 4)" { apply step >> arith }
  apply lane_phase_step "f (n + 3)" { apply step >> arith }
  apply lane_phase_step "f (n + 2)" { apply step >> arith }
  apply lane_phase_step "f (n + 1)" { apply step >> arith }
  have first "lane_phase (lane_at 0 v 0 0) (f (n + 0)) (f (n + 1))" { apply step >> arith }
  unfold_at first [add_zero]; assumption
qed

theorem block_splat: !x i. i < 16 ==> x < 256 ==> lane_at 0 (lane_spread 0 x 0 0) i 0 = x
proof
  intro
  have e "lane_at 0 (lane_spread 0 x 0 0) i 0 = MOD x 256"
  { apply at_spread "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  rewrite [e]; arith
qed

theorem block_equal: !a b x y i. i < 16 ==> lane_at 0 a i 0 = x ==> lane_at 0 b i 0 = y ==>
  lane_at 0 (lane_equal 0 a b 0) i 0 = (if x = y then 255 else 0)
proof
  intro
  have e "lane_at 0 (lane_equal 0 a b 0) i 0 = (if lane_at 0 a i 0 = lane_at 0 b i 0 then DIFF 256 1 else 0)"
  { apply at_equal "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have top "DIFF 256 1 = 255" { diffs; arith }
  rewrite [e, h2, h3, top]
qed

theorem block_above: !a b x y i. i < 16 ==> lane_at 0 a i 0 = x ==> lane_at 0 b i 0 = y ==>
  lane_at 0 (lane_above 0 a b 0) i 0 = (if y < x then 255 else 0)
proof
  intro
  have e "lane_at 0 (lane_above 0 a b 0) i 0 = (if lane_at 0 b i 0 < lane_at 0 a i 0 then DIFF 256 1 else 0)"
  { apply at_above "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have top "DIFF 256 1 = 255" { diffs; arith }
  rewrite [e, h2, h3, top]
qed

theorem block_least: !a b x y i. i < 16 ==> lane_at 0 a i 0 = x ==> lane_at 0 b i 0 = y ==>
  lane_at 0 (lane_least 0 a b 0) i 0 = (if y <= x then 255 else 0)
proof
  intro
  have e "lane_at 0 (lane_least 0 a b 0) i 0 = (if lane_at 0 b i 0 <= lane_at 0 a i 0 then DIFF 256 1 else 0)"
  { apply at_least "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have top "DIFF 256 1 = 255" { diffs; arith }
  rewrite [e, h2, h3, top]
qed

theorem block_and: !a b (p:bool) (q:bool) i. i < 16 ==>
  lane_at 0 a i 0 = (if p then 255 else 0) ==> lane_at 0 b i 0 = (if q then 255 else 0) ==>
  lane_at 0 (lane_and 0 a b 0) i 0 = (if p /\ q then 255 else 0)
proof
  intro
  have e "lane_at 0 (lane_and 0 a b 0) i 0 = BAND (lane_at 0 a i 0) (lane_at 0 b i 0)"
  { apply at_and "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } { arith } }
  have all "BAND 0 0 = 0 /\ BAND 0 255 = 0 /\ BAND 255 0 = 0 /\ BAND 255 255 = 255"
  { apply full_and "0" { arith } { simp [pow2_num] } }
  rewrite [e, h2, h3]; cases "p:bool" >> { cases "q:bool" >> { simp [h4, h5, all] } }
qed

theorem block_or: !a b (p:bool) (q:bool) i. i < 16 ==>
  lane_at 0 a i 0 = (if p then 255 else 0) ==> lane_at 0 b i 0 = (if q then 255 else 0) ==>
  lane_at 0 (lane_or 0 a b 0) i 0 = (if p \/ q then 255 else 0)
proof
  intro
  have e "lane_at 0 (lane_or 0 a b 0) i 0 = BOR (lane_at 0 a i 0) (lane_at 0 b i 0)"
  { apply at_or "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } { arith } }
  have all "BOR 0 0 = 0 /\ BOR 0 255 = 255 /\ BOR 255 0 = 255 /\ BOR 255 255 = 255"
  { apply full_or "0" { arith } { simp [pow2_num] } }
  rewrite [e, h2, h3]; cases "p:bool" >> { cases "q:bool" >> { simp [h4, h5, all] } }
qed

theorem count_window: !v f p n m. counts_hits f p ==> n + 16 = m ==>
  (!i. i < 16 ==> lane_at 0 v i 0 = (if p (n + i) then 255 else 0)) ==>
  lane_phase (lane_sum 0 v 0 0) (f n) (f m)
proof
  intro
  have e "m = n + 16" { arith }
  rewrite [e]; apply count_block "v" "f" "p" "n" >> assumption
qed

theorem count_add: !a b i j p q. lane_phase (lane_sum 0 a 0 0) i j ==> lane_phase (lane_sum 0 b 0 0) p q ==>
  lane_phase (lane_sum 0 (lane_add 0 a b 0) 0 0) (i + p) (j + q)
proof
  intro; apply lane_phases_combine "lane_sum 0 (lane_add 0 a b 0) 0 0" "lane_sum 0 a 0 0" "lane_sum 0 b 0 0" { apply lane_sum_add } { assumption } { assumption }
qed

theorem count_finish: !v i j n. lane_phase (lane_sum 0 v 0 0) i j ==> j = i + n ==> n < 256 ==>
  MOD (lane_sum 0 (lane_sub 0 (lane_spread 0 0 0 0) v 0) 0 0) 256 = n
proof
  intro; apply lane_phase_flip "n" "i" "j" "lane_sum 0 v 0 0" { assumption } { apply lane_sum_negative } { assumption } { assumption }
qed

theorem counts_interval: !f p a. counts_hits f p ==> !n. f a <= f (a + n) /\ f (a + n) <= f a + n
proof
  intro; unfold_at h1 [counts_hits_def]; cases h1
  gen "n"; apply num_induct
  { rewrite [add_zero]; arith }
  { rewrite [add_zero]; arith }
  { intro
    have e "f (a + n + 1) = (if p (a + n) then f (a + n) + 1 else f (a + n))" { apply h2 }
    have s "a + SUC n = a + n + 1" { arith }
    rewrite [s, e]; split; cases "p (a + n)" >> { simp [h5]; arith } }
qed

theorem count_difference: !v i j a b k.
  lane_phase (lane_sum 0 v 0 0) i j ==> j + a = i + b ==>
  a <= b /\ b <= a + k ==> k < 256 ==>
  a + MOD (lane_sum 0 (lane_sub 0 (lane_spread 0 0 0 0) v 0) 0 0) 256 = b
proof
  intro
  have d "MOD (lane_sum 0 (lane_sub 0 (lane_spread 0 0 0 0) v 0) 0 0) 256 = DIFF b a"
  { apply count_finish "v" "i" "j" { assumption } { cases h3; diffs; arith } { cases h3; diffs; arith } }
  rewrite [d]; cases h3; diffs; arith
qed

theorem counts_opposite: !f p. counts_hits f (\i. ~(p i)) ==> counts_hits (\i. DIFF i (f i)) p
proof
  intro
  have bound "!i. f i <= i" { apply counts_limit "f" "\i. ~(p i)"; assumption }
  unfold_at h1 [counts_hits_def]; cases h1; unfold [counts_hits_def]
  split
  { rewrite [h1]; diffs; arith }
  { intro
    have small "f i <= i" { apply bound }
    have e "f (i + 1) = (if ~(p i) then f i + 1 else f i)" { apply h2 }
    rewrite [e]; cases "p i" >> { simp [h3]; diffs; arith } }
qed

theorem count_rest: !f p i k r.
  counts_hits f p ==>
  DIFF i (f i) + r = DIFF (i + k) (f (i + k)) ==>
  k < WORD ==> f i + WSUB k r = f (i + k)
proof
  intro
  have a "f i <= i" { apply counts_limit "f" "p"; assumption }
  have b "f (i + k) <= i + k" { apply counts_limit "f" "p"; assumption }
  have bounds "f i <= f (i + k) /\ f (i + k) <= f i + k" { apply counts_interval "f" "p" "i"; assumption }
  have small "r <= k" { cases bounds; diffs; arith }
  have exact "WSUB k r = DIFF k r" { apply checked_sub >> assumption }
  rewrite [exact]; diffs; arith
qed
