theorem ratio_upper: !l u d f e r. 0 < d ==> 0 < r ==> f * d = l * u + e ==> e * r < f ==> l < d * (r + 1) ==>
  !x. x < l ==> DIV (x * f + 0) (l * u) = DIV x d
proof
  intro
  have same "x * f + 0 = x * f" { arith }
  rewrite [same]
  apply quotient_scale "x" "d" "f" "l * u" "e" "r" >> { assumption | arith }
qed

theorem ratio_lower: !l u d f e r. 0 < d ==> 0 < e ==> l * u = f * d + e ==> e * r <= f ==> l <= d * (r + 1) ==>
  !x. x < l ==> DIV (x * f + f) (l * u) = DIV x d
proof
  intro
  have raw "x = d * DIV x d + MOD x d" { note cuts arith_div_mod "x" "d"; arith }
  have rem "MOD x d < d" { note cuts arith_div_mod "x" "d"; arith }
  have bound "DIV x d <= r"
  { cases "DIV x d <= r" { assumption }
    { have over "d * (r + 1) <= d * DIV x d" { apply arith_le_mul; arith }
      arith } }
  have least "e * DIV x d <= e * r" { apply arith_le_mul; assumption }
  have top "f * (MOD x d + 1) <= f * d" { apply arith_le_mul; arith }
  have scaled "f * x = DIV x d * (f * d) + f * MOD x d" { apply table_parts; assumption }
  note left arith_mult_comm "x" "f"
  note right arith_mult_comm "DIV x d" "e"
  unfold_at top [arith_mult_add]
  apply arith_div "x * f + f" "l * u" "DIV x d" "DIFF (f * MOD x d + f) (e * DIV x d)"
  { rewrite [h3, arith_mult_add, right, left]; diffs; arith }
  { diffs; arith }
qed

define ratio_bias t b v = if b = 0 then v else lane_add t (lane_spread t b 0 0) v 0;

theorem ratio_biased: !t w m b v i z.
  pow2 t = w ==> pow2 (8 * w) = m ==> i * w + w <= 16 ==> lane_at t v i 0 = z ==> z + b < m ==>
  lane_at t (ratio_bias t b v) i 0 = z + b
proof
  intro
  cases "b = 0"
  { simp [ratio_bias_def, h6, h4] }
  { have sum "lane_at t (lane_add t (lane_spread t b 0 0) v 0) i 0 = MOD (lane_at t (lane_spread t b 0 0) i 0 + lane_at t v i 0) m"
    { apply at_add "t" "w" "m" >> assumption }
    have factor "lane_at t (lane_spread t b 0 0) i 0 = MOD b m" { apply at_spread "t" "w" "m" >> assumption }
    have kept "MOD b m = b" { apply table_small; arith }
    have unchanged "MOD (b + z) m = b + z" { apply table_small; arith }
    have taken "(b = 0) = F" { simp }
    rewrite [ratio_bias_def, taken, select_no, sum, factor, kept, h4, unchanged]; arith }
qed

theorem ratio_room: !i c w. i < c ==> w * c = 16 ==> i * w + w <= 16
proof
  intro
  have room "w * (i + 1) <= w * c" { apply arith_le_mul; arith }
  note turn arith_mult_comm "w" "i"
  unfold_at room [arith_mult_add]
  arith
qed

theorem ratio_product: !s t k w l m f b v i x.
  pow2 s = k ==> pow2 t = w ==> w = 2 * k ==> pow2 (8 * k) = l ==> pow2 (8 * w) = m ==>
  f < m ==> l * f + b < m ==> i * w + w <= 16 ==> lane_at t v i 0 = x ==> x < l ==>
  lane_at s (ratio_bias t b (lane_mul t v (lane_spread t f 0 0) 0)) (i * 2 + 1) 0 = DIV (x * f + b) l
proof
  intro
  have upper "lane_at s (ratio_bias t b (lane_mul t v (lane_spread t f 0 0) 0)) (i * 2 + 1) 0 = DIV (lane_at t (ratio_bias t b (lane_mul t v (lane_spread t f 0 0) 0)) i 0) l"
  { apply lane_high "s" "t" "k" "w" "l" >> { assumption | arith } }
  have product "lane_at t (lane_mul t v (lane_spread t f 0 0) 0) i 0 = MOD (lane_at t v i 0 * lane_at t (lane_spread t f 0 0) i 0) m"
  { apply at_mul "t" "w" "m" >> assumption }
  have factor "lane_at t (lane_spread t f 0 0) i 0 = MOD f m" { apply at_spread "t" "w" "m" >> assumption }
  have bound "x * f <= l * f" { apply factors_most >> arith }
  have unchanged "MOD (x * f) m = x * f" { apply table_small; arith }
  have kept "MOD f m = f" { apply table_small; assumption }
  have biased "lane_at t (ratio_bias t b (lane_mul t v (lane_spread t f 0 0) 0)) i 0 = x * f + b"
  { apply ratio_biased "t" "w" "m" >> { assumption | rewrite [product, factor, kept, h9, unchanged] | arith } }
  rewrite [upper, biased]
qed

theorem ratio_packed: !s t k w l m c f b a left right i.
  pow2 s = k ==> pow2 t = w ==> w = 2 * k ==> pow2 (8 * k) = l ==> pow2 (8 * w) = m ==>
  DIV 8 k = c ==> c * k = 8 ==> w * c = 16 ==> f < m ==> l * f + b < m ==>
  left = ratio_bias t b (lane_mul t (lane_ziplow s a (lane_spread s 0 0 0) 0) (lane_spread t f 0 0) 0) ==>
  right = ratio_bias t b (lane_mul t (lane_ziphigh s a (lane_spread s 0 0 0) 0) (lane_spread t f 0 0) 0) ==>
  i * k + k <= 16 ==> i < 2 * c ==>
  lane_at s (lane_odd s left right 0) i 0 = DIV (lane_at s a i 0 * f + b) l
proof
  intro
  have small "lane_at s a i 0 < l" { apply lane_limit; rewrite [h1]; assumption }
  have half "DIV 8 k * k = 8" { rewrite [h6]; assumption }
  cases "i < c"
  { have room "i * w + w <= 16" { apply ratio_room "i" "c" >> assumption }
    have low "lane_at t (lane_ziplow s a (lane_spread s 0 0 0) 0) i 0 = lane_at s a i 0"
    { apply ziplow_none "s" "t" "k" "w" "l" >> assumption }
    have odd "lane_at s (lane_odd s left right 0) i 0 = lane_at s left (i * 2 + 1) 0"
    { apply odd_low "s" "k" "l" "c" >> { assumption | arith } }
    rewrite [odd]; rewrite [h11]; apply ratio_product "s" "t" "k" "w" "l" "m" "f" "b" >> assumption }
  { have under "DIFF i c < c" { diffs; arith }
    have room "DIFF i c * w + w <= 16" { apply ratio_room "DIFF i c" "c" >> assumption }
    have high "lane_at t (lane_ziphigh s a (lane_spread s 0 0 0) 0) (DIFF i c) 0 = lane_at s a (DIV 8 k + DIFF i c) 0"
    { apply ziphigh_none "s" "t" "k" "w" "l" >> assumption }
    have spot "DIV 8 k + DIFF i c = i" { rewrite [h6]; diffs; arith }
    unfold_at high [spot]
    have odd "lane_at s (lane_odd s left right 0) i 0 = lane_at s right (DIFF i c * 2 + 1) 0"
    { apply odd_high "s" "k" "l" "c" >> { assumption | arith } }
    rewrite [odd]; rewrite [h12]; apply ratio_product "s" "t" "k" "w" "l" "m" "f" "b" >> assumption }
qed

theorem ratio_divide: !s t k w l m c f b p u d a left right i.
  pow2 s = k ==> pow2 t = w ==> w = 2 * k ==> pow2 (8 * k) = l ==> pow2 (8 * w) = m ==>
  DIV 8 k = c ==> c * k = 8 ==> w * c = 16 ==> f < m ==> l * f + b < m ==>
  pow2 p = u ==> (!x. x < l ==> DIV (x * f + b) (l * u) = DIV x d) ==>
  left = ratio_bias t b (lane_mul t (lane_ziplow s a (lane_spread s 0 0 0) 0) (lane_spread t f 0 0) 0) ==>
  right = ratio_bias t b (lane_mul t (lane_ziphigh s a (lane_spread s 0 0 0) 0) (lane_spread t f 0 0) 0) ==>
  i * k + k <= 16 ==> i < 2 * c ==>
  lane_at s (lane_right p s (lane_odd s left right 0) 0 0) i 0 = DIV (lane_at s a i 0) d
proof
  intro
  have small "lane_at s a i 0 < l" { apply lane_limit; rewrite [h1]; assumption }
  have positive "0 < u" { note some pow2_pos "p"; unfold_at some [h11]; assumption }
  have upper "lane_at s (lane_odd s left right 0) i 0 = DIV (lane_at s a i 0 * f + b) l"
  { apply ratio_packed "s" "t" "k" "w" "l" "m" "c" "f" "b" >> assumption }
  have shifted "lane_at s (lane_right p s (lane_odd s left right 0) 0 0) i 0 = DIV (lane_at s (lane_odd s left right 0) i 0) u"
  { apply at_right "s" "k" "p" "u" >> assumption }
  have whole "DIV (DIV (lane_at s a i 0 * f + b) l) u = DIV (lane_at s a i 0 * f + b) (l * u)"
  { apply table_divide >> arith }
  rewrite [shifted, upper, whole]
  apply h12; assumption
qed

theorem ratio_cut: !l x d. x < l ==> 0 < d ==> d < l ==>
  MOD (x + DIFF l (MOD (DIV x d * MOD d l) l)) l = DIFF x (DIV x d * d)
proof
  intro
  have same "MOD d l = d" { apply table_small; assumption }
  note bound arith_div_mod "x" "d"
  note commute arith_mult_comm "DIV x d" "d"
  have fits "DIV x d * d <= x" { arith }
  have full "MOD (DIV x d * d) l = DIV x d * d" { apply table_small; arith }
  rewrite [same, full]
  apply arith_mod "x + DIFF l (DIV x d * d)" "l" "1" "DIFF x (DIV x d * d)" >> { diffs; arith }
qed

theorem ratio_remainder: !s k l d a q i.
  pow2 s = k ==> pow2 (8 * k) = l ==> 0 < d ==> d < l ==> i * k + k <= 16 ==>
  lane_at s q i 0 = DIV (lane_at s a i 0) d ==>
  lane_at s (lane_sub s a (lane_mul s q (lane_spread s d 0 0) 0) 0) i 0 =
  DIFF (lane_at s a i 0) (DIV (lane_at s a i 0) d * d)
proof
  intro
  have small "lane_at s a i 0 < l" { apply lane_limit; rewrite [h1]; assumption }
  have sub "lane_at s (lane_sub s a (lane_mul s q (lane_spread s d 0 0) 0) 0) i 0 = MOD (lane_at s a i 0 + DIFF l (lane_at s (lane_mul s q (lane_spread s d 0 0) 0) i 0)) l"
  { apply at_sub "s" "k" "l" >> assumption }
  have product "lane_at s (lane_mul s q (lane_spread s d 0 0) 0) i 0 = MOD (lane_at s q i 0 * lane_at s (lane_spread s d 0 0) i 0) l"
  { apply at_mul "s" "k" "l" >> assumption }
  have by "lane_at s (lane_spread s d 0 0) i 0 = MOD d l" { apply at_spread "s" "k" "l" >> assumption }
  rewrite [sub, product, by, h6]
  apply ratio_cut >> assumption
qed
