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

theorem bit_if: !c x y. x <= 1 ==> y <= 1 ==> (if c then x else y) <= 1
proof intro; cases "c" >> { simp >> arith } qed
