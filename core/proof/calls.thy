primrec settles:
  (!r z c p h nf vf (keep:(num -> num) -> bool) (m:num -> num) q.
    settles (Mach r z c p h nf vf) keep m q <=> p = q /\ h = m /\ keep r);

theorem landed: !t keep m q.
  settles t keep m q ==> ?u i j k l. t = Mach u i j q m k l /\ keep u
proof
  apply mach_induct; intro; unfold_at h1 [settles_def]
  exists "x0"; exists "x1"; exists "x2"; exists "x5"; exists "x6"
  split { have a "x3 = q" { assumption }; have b "x4 = m" { assumption }; rewrite [a, b] } { assumption }
qed

theorem follow: !Q f R W s P.
  returns f R W s Q ==> (!t. Q t ==> returns f R W t P) ==> returns f R W s P
proof
  intro; unfold_at h1 [returns_def]
  have rest "returns f R W t P" { apply h2; assumption }
  unfold_at rest [returns_def]; unfold [returns_def]
  exists "t'"; split { apply reaches_trans "f" "R" "W" "s" "t" >> assumption } { assumption }
qed

theorem live_extend: !part whole h m w.
  live whole h m ==> live part m w ==> (!x. part x ==> whole x) ==> live whole h w
proof
  intro; unfold_at h1 [live_def, framed_def]; unfold_at h2 [live_def, framed_def]
  unfold [live_def, framed_def]; split
  { intro; have out "~part x" { intro; have in "whole x" { apply h3; assumption }; absurd }
    have a "w x = m x" { apply h2; assumption }
    have b "m x = h x" { apply h1; assumption }
    rewrite [a, b] }
  { intro; have a "w x = m x \/ w x < 256" { apply h5 }
    cases a
    { have b "m x = h x \/ m x < 256" { apply h4 }
      cases b { left; arith } { right; arith } }
    { right; assumption } }
qed

theorem view_inside: !p n a k x.
  a + k <= n ==> byte_in (p + a) k x ==> byte_in p n x
proof intro; unfold_at h2 [byte_in_def]; unfold [byte_in_def]; split >> arith qed

theorem view_misses: !p a k x.
  x + 1 <= a \/ a + k <= x ==> ~byte_in (p + a) k (p + x)
proof
  intro; unfold_at h2 [byte_in_def]; cases h1 >> arith
qed

theorem put_apply: !(s:num -> num) x v y. UPDATE s x v y = (if y = x then v else s y)
proof intro; unfold [UPDATE_def]; simp qed

theorem dget_below: !(r:num -> num) d f n. n < d ==> dget (setv r d f) n = dget r n
proof intro; apply dget_other; arith qed

theorem dget_above: !(r:num -> num) d f n. d < n ==> dget (setv r d f) n = dget r n
proof intro; apply dget_other; arith qed

theorem calm_low: !(r:num -> num) d f i. d < 8 ==> ~scratch i ==> setv r d f i = r i
proof
  intro; unfold_at h2 [scratch_def]; apply setv_other
  cases "i < 64 + 16 * d" { left; assumption } { right; cases "64 + 16 * d + 16 <= i" { assumption } { have inside "64 <= i /\ (i < 192 \/ 320 <= i /\ i < 576)" { split { arith } { left; arith } }; absurd } }
qed

theorem calm_high: !(r:num -> num) d f i. 15 < d ==> d < 32 ==> ~scratch i ==> setv r d f i = r i
proof
  intro; unfold_at h3 [scratch_def]; apply setv_other
  cases "i < 64 + 16 * d" { left; assumption } { right; cases "64 + 16 * d + 16 <= i" { assumption } { have inside "64 <= i /\ (i < 192 \/ 320 <= i /\ i < 576)" { split { arith } { right; split >> arith } }; absurd } }
qed

define hput (r:num -> num) d v = setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256);

theorem vgo_hput: !d n R r z c p h nf vf. vgo (Vinsh d n) R r z c p h nf vf = Mach (hput r d (r n)) z c (WADD p 4) h nf vf
proof intro; simp [vgo_def, hput_def] qed

theorem hput_put: !(r:num -> num) d v x. x < 64 ==> hput r d v x = r x
proof intro; unfold [hput_def]; apply setv_other; left; arith qed

theorem hget_below: !(r:num -> num) d f n. n < d ==> hget (setv r d f) n = hget r n
proof intro; apply hget_other; arith qed

theorem hget_above: !(r:num -> num) d f n. d < n ==> hget (setv r d f) n = hget r n
proof intro; apply hget_other; arith qed

theorem hget_hbelow: !(r:num -> num) d v n. n < d ==> hget (hput r d v) n = hget r n
proof intro; unfold [hput_def]; apply hget_other; arith qed

theorem hget_habove: !(r:num -> num) d v n. d < n ==> hget (hput r d v) n = hget r n
proof intro; unfold [hput_def]; apply hget_other; arith qed

theorem hcalm_low: !(r:num -> num) d v i. d < 8 ==> ~scratch i ==> hput r d v i = r i
proof intro; unfold [hput_def]; apply calm_low >> assumption qed

theorem hcalm_high: !(r:num -> num) d v i. 15 < d ==> d < 32 ==> ~scratch i ==> hput r d v i = r i
proof intro; unfold [hput_def]; apply calm_high >> assumption qed

theorem still_update: !(u:num -> num) d v j a. ~(j = d) ==> u j = a ==> UPDATE u d v j = a
proof intro; rewrite [put_apply]; have pick "(if j = d then v else u j) = u j" { apply take_no { assumption } { rewrite [reflexive] } }; rewrite [pick]; assumption qed

theorem still_low: !(u:num -> num) d f j a. d < 8 ==> ~scratch j ==> u j = a ==> setv u d f j = a
proof intro; have same "setv u d f j = u j" { apply calm_low >> assumption }; rewrite [same]; assumption qed

theorem still_high: !(u:num -> num) d f j a. 15 < d ==> d < 32 ==> ~scratch j ==> u j = a ==> setv u d f j = a
proof intro; have same "setv u d f j = u j" { apply calm_high >> assumption }; rewrite [same]; assumption qed

theorem still_hput: !(u:num -> num) d v j a. d < 8 \/ 15 < d /\ d < 32 ==> ~scratch j ==> u j = a ==> hput u d v j = a
proof
  intro; have same "hput u d v j = u j" { cases h1 { apply hcalm_low >> assumption } { apply hcalm_high >> assumption } }
  rewrite [same]; assumption
qed

theorem dget_hput: !(r:num -> num) d v n. dget (hput r d v) n = dget r n
proof
  intro; unfold [hput_def]; cases "n = d"
  { rewrite [h1]; unfold [dget_def]
    have l0 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 0 = lanes r d 0" { have a "0 < 16" { arith }; have b "0 < 8" { arith }; simp [setv_lane, a, b] }
    have l1 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 1 = lanes r d 1" { have a "1 < 16" { arith }; have b "1 < 8" { arith }; simp [setv_lane, a, b] }
    have l2 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 2 = lanes r d 2" { have a "2 < 16" { arith }; have b "2 < 8" { arith }; simp [setv_lane, a, b] }
    have l3 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 3 = lanes r d 3" { have a "3 < 16" { arith }; have b "3 < 8" { arith }; simp [setv_lane, a, b] }
    have l4 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 4 = lanes r d 4" { have a "4 < 16" { arith }; have b "4 < 8" { arith }; simp [setv_lane, a, b] }
    have l5 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 5 = lanes r d 5" { have a "5 < 16" { arith }; have b "5 < 8" { arith }; simp [setv_lane, a, b] }
    have l6 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 6 = lanes r d 6" { have a "6 < 16" { arith }; have b "6 < 8" { arith }; simp [setv_lane, a, b] }
    have l7 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 7 = lanes r d 7" { have a "7 < 16" { arith }; have b "7 < 8" { arith }; simp [setv_lane, a, b] }
    rewrite [l0, l1, l2, l3, l4, l5, l6, l7] }
  { apply dget_other; assumption }
qed

theorem hget_hput: !(r:num -> num) d v. v < WORD ==> hget (hput r d v) d = v
proof
  intro; have same "dget (setv r d (dput v)) d = v" { apply dget_dput; assumption }
  unfold_at same [dget_def]; unfold [hput_def, hget_def]
  have m0 "lanes (setv r d (dput v)) d 0 = dput v 0" { apply setv_lane; arith }
  have l0 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 8 = dput v 0" { have a "8 < 16" { arith }; have b "~(8 < 8)" { arith }; have c "0 < 8" { arith }; have e "DIFF 8 8 = 0" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have m1 "lanes (setv r d (dput v)) d 1 = dput v 1" { apply setv_lane; arith }
  have l1 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 9 = dput v 1" { have a "9 < 16" { arith }; have b "~(9 < 8)" { arith }; have c "1 < 8" { arith }; have e "DIFF 9 8 = 1" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have m2 "lanes (setv r d (dput v)) d 2 = dput v 2" { apply setv_lane; arith }
  have l2 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 10 = dput v 2" { have a "10 < 16" { arith }; have b "~(10 < 8)" { arith }; have c "2 < 8" { arith }; have e "DIFF 10 8 = 2" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have m3 "lanes (setv r d (dput v)) d 3 = dput v 3" { apply setv_lane; arith }
  have l3 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 11 = dput v 3" { have a "11 < 16" { arith }; have b "~(11 < 8)" { arith }; have c "3 < 8" { arith }; have e "DIFF 11 8 = 3" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have m4 "lanes (setv r d (dput v)) d 4 = dput v 4" { apply setv_lane; arith }
  have l4 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 12 = dput v 4" { have a "12 < 16" { arith }; have b "~(12 < 8)" { arith }; have c "4 < 8" { arith }; have e "DIFF 12 8 = 4" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have m5 "lanes (setv r d (dput v)) d 5 = dput v 5" { apply setv_lane; arith }
  have l5 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 13 = dput v 5" { have a "13 < 16" { arith }; have b "~(13 < 8)" { arith }; have c "5 < 8" { arith }; have e "DIFF 13 8 = 5" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have m6 "lanes (setv r d (dput v)) d 6 = dput v 6" { apply setv_lane; arith }
  have l6 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 14 = dput v 6" { have a "14 < 16" { arith }; have b "~(14 < 8)" { arith }; have c "6 < 8" { arith }; have e "DIFF 14 8 = 6" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have m7 "lanes (setv r d (dput v)) d 7 = dput v 7" { apply setv_lane; arith }
  have l7 "lanes (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) d 15 = dput v 7" { have a "15 < 16" { arith }; have b "~(15 < 8)" { arith }; have c "7 < 8" { arith }; have e "DIFF 15 8 = 7" { diffs; arith }; simp [setv_lane, dput_def, a, b, c, e] }
  have sum "MOD (dput v 0) 256 + 256 * (MOD (dput v 1) 256 + 256 * (MOD (dput v 2) 256 + 256 * (MOD (dput v 3) 256 + 256 * (MOD (dput v 4) 256 + 256 * (MOD (dput v 5) 256 + 256 * (MOD (dput v 6) 256 + 256 * (MOD (dput v 7) 256 ))))))) = v"
  { have a "MOD (dput v 0) 256 + 256 * (MOD (dput v 1) 256 + 256 * (MOD (dput v 2) 256 + 256 * (MOD (dput v 3) 256 + 256 * (MOD (dput v 4) 256 + 256 * (MOD (dput v 5) 256 + 256 * (MOD (dput v 6) 256 + 256 * (MOD (dput v 7) 256 ))))))) = MOD (lanes (setv r d (dput v)) d 0) 256 + 256 * (MOD (lanes (setv r d (dput v)) d 1) 256 + 256 * (MOD (lanes (setv r d (dput v)) d 2) 256 + 256 * (MOD (lanes (setv r d (dput v)) d 3) 256 + 256 * (MOD (lanes (setv r d (dput v)) d 4) 256 + 256 * (MOD (lanes (setv r d (dput v)) d 5) 256 + 256 * (MOD (lanes (setv r d (dput v)) d 6) 256 + 256 * (MOD (lanes (setv r d (dput v)) d 7) 256 )))))))" { rewrite [m0, m1, m2, m3, m4, m5, m6, m7] }; rewrite [a]; assumption }
  rewrite [l0, l1, l2, l3, l4, l5, l6, l7]; assumption
qed

theorem most_if: !c n x y. (c ==> x <= n) ==> (~c ==> y <= n) ==> (if c then x else y) <= n
proof
  intro; cases "c:bool"
  { have pick "(if c then x else y) = x" { apply take_yes { assumption } { rewrite [reflexive] } }; rewrite [pick]; apply h1; assumption }
  { have pick "(if c then x else y) = y" { apply take_no { assumption } { rewrite [reflexive] } }; rewrite [pick]; apply h2; assumption }
qed
theorem if_frame: !c d (a:num) b x y. (c <=> d) ==> (c ==> a = b) ==> (~c ==> x = y) ==>
  (if c then a else x) = (if d then b else y)
proof
  intro; rewrite [h1]; cases "d:bool"
  { have pick "!u v. (if d then u else (v:num)) = u" { intro; apply take_yes { assumption } { rewrite [reflexive] } }; rewrite [pick]; apply h2; rewrite [h1]; assumption }
  { have pick "!u v. (if d then u else (v:num)) = v" { intro; apply take_no { assumption } { rewrite [reflexive] } }; rewrite [pick]; apply h3; rewrite [h1]; assumption }
qed
theorem if_when: !c x. (if c then x else 0) = 1 ==> c /\ x = 1
proof
  intro; cases "c:bool"
  { have pick "(if c then x else 0) = x" { apply take_yes { assumption } { rewrite [reflexive] } }; split { assumption } { arith } }
  { have pick "(if c then x else 0) = 0" { apply take_no { assumption } { rewrite [reflexive] } }; arith }
qed
theorem if_unless: !c x. (if c then 0 else x) = 1 ==> ~c /\ x = 1
proof
  intro; cases "c:bool"
  { have pick "(if c then 0 else x) = 0" { apply take_yes { assumption } { rewrite [reflexive] } }; arith }
  { have pick "(if c then 0 else x) = x" { apply take_no { assumption } { rewrite [reflexive] } }; split { assumption } { arith } }
qed
theorem if_known: !c y (x:num) n. (if c then x else y) = n ==> c ==> x = n
proof
  intro; have pick "(if c then x else y) = x" { apply take_yes { assumption } { rewrite [reflexive] } }; arith
qed
theorem if_other: !c (x:num) y n. (if c then x else y) = n ==> ~c ==> y = n
proof
  intro; have pick "(if c then x else y) = y" { apply take_no { assumption } { rewrite [reflexive] } }; arith
qed
theorem bit_if: !c x y. x <= 1 ==> y <= 1 ==> (if c then x else y) <= 1
proof intro; cases "c" >> { simp >> arith } qed
