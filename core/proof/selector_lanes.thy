theorem selector_zip: !m a b c d g x y.
  g < 8 ==> lane_at 0 m (2 * g) 0 = x ==> lane_at 0 m (2 * g + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  lane_at 2 (if g < 4 then lane_ziplow 0 (count_rows a b m) (count_rows c d m) 0
    else lane_ziphigh 0 (count_rows a b m) (count_rows c d m) 0) (MOD g 4) 0 =
    vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y) /\
  lane_at 2 (count_tile m a b c d g) (MOD g 4) 0 =
    DIV (vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y)) (pow2 (4 * wbits x))
proof
  intro; unfold [count_tile_def]
  cases "g < 4"
  { have low "(g < 4) = T" { simp }
    have at "MOD g 4 = g" { arith }
    note word count_pack_low "m" "a" "b" "c" "d" "g" "x" "y"
    note shift shift_count_low "m" "lane_ziplow 0 (count_rows a b m) (count_rows c d m) 0" "g"
    rewrite [low, select_yes, at, count_low_def, shift, word, h2]; split >> simp }
  { have high "(g < 4) = F" { simp }
    have lane "MOD g 4 < 4" { arith }
    have at "8 + 2 * MOD g 4 = 2 * g" { arith }
    have first "lane_at 0 m (8 + 2 * MOD g 4) 0 = x" { rewrite [at]; assumption }
    have last "lane_at 0 m (8 + 2 * MOD g 4 + 1) 0 = y" { rewrite [at]; assumption }
    note word count_pack_high "m" "a" "b" "c" "d" "MOD g 4" "x" "y"
    note shift shift_count_high "m" "lane_ziphigh 0 (count_rows a b m) (count_rows c d m) 0" "MOD g 4"
    rewrite [high, select_no, count_high_def, shift, word, first]; split >> simp }
qed

define selector_counts m = lane_at 3 (lane_sub 0 (lane_spread 0 8 0 0)
  (lane_pairs 0 (lane_cnt 0 m 0 0) (lane_cnt 0 m 0 0) 0) 0) 0 0;

define selector_vector m g = count_tile m 4112 158782817667724909582135624279842383188
  325796146621045775713516282589746 158798437896437949597794739394448947062 g;

theorem selector_group: !m g x y f keep.
  g < 8 ==> lane_at 0 m (2 * g) 0 = x ==> lane_at 0 m (2 * g + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  pack_rank f keep 8 ==> (!u. u < 4 ==> keep u = selector_keep x u) ==>
  (!u. u < 4 ==> keep (4 + u) = selector_keep y u) ==>
  vbyte (selector_counts m) g = f 8 /\
  (!j. j < 8 ==> keep j ==> f j < 8 /\ unpack_digit (selector_vector m g) (MOD g 4) (f j) = j)
proof
  intro; use selector_compiled "f" "keep" "x" "y"
  split
  { have first "lane_at 0 m (2 * g) 0 < 16" { rewrite [h2]; assumption }
    have last "lane_at 0 m (2 * g + 1) 0 < 16" { rewrite [h3]; assumption }
    note count count_group "m" "g"
    rewrite [selector_counts_def, count, h2, h3, h10] }
  { intro; split
    { have early "f j <= j" { apply pack_limit "f" "keep" "8" { assumption } { arith } }; arith }
    { use selector_zip "m" "4112" "158782817667724909582135624279842383188" "325796146621045775713516282589746" "158798437896437949597794739394448947062" "g" "x" "y"
      unfold [selector_vector_def, unpack_digit_def]; rewrite [h15]; apply h11 >> assumption } }
qed

theorem selector_window: !f keep n b t. pack_rank f keep n ==> b + t <= n ==>
  pack_rank (\j. DIFF (f (b + j)) (f b)) (\j. keep (b + j)) t
proof
  intro; unfold [pack_rank_def]; split
  { rewrite [add_zero]; diffs; arith }
  { intro
    have step "f (b + j + 1) = f (b + j) + (if keep (b + j) then 1 else 0)"
    { apply pack_next "f" "keep" "n" { assumption } { arith } }
    have span "f b <= f (b + j) /\ f (b + j) + b <= f b + (b + j)"
    { apply pack_bounds "b + j" "f" "keep" "n" { assumption } { arith } { arith } }
    have pos "b + (j + 1) = b + j + 1" { arith }
    cases span; rewrite [pos, step]; diffs; arith }
qed

theorem selector_lanes_at: !f keep n i m g.
  pack_rank f keep n ==> i + 64 <= n ==> drop_masks (\r. keep (i + r)) m ==> g < 8 ==>
  vbyte (selector_counts m) g = DIFF (f (i + 8 * g + 8)) (f (i + 8 * g)) /\
  (!j. j < 8 ==> keep (i + 8 * g + j) ==>
    DIFF (f (i + 8 * g + j)) (f (i + 8 * g)) < 8 /\
    unpack_digit (selector_vector m g) (MOD g 4) (DIFF (f (i + 8 * g + j)) (f (i + 8 * g))) = j)
proof
  intro
  have first "2 * g < 16" { arith }
  have last "2 * g + 1 < 16" { arith }
  use drop_mask_at "\r. keep (i + r)" "m" "2 * g"
  use drop_mask_at "\r. keep (i + r)" "m" "2 * g + 1"
  apply selector_group "m" "g" "lane_at 0 m (2 * g) 0" "lane_at 0 m (2 * g + 1) 0" "\j. DIFF (f (i + 8 * g + j)) (f (i + 8 * g))" "\j. keep (i + 8 * g + j)"
  { assumption } { simp } { simp } { assumption } { assumption }
  { apply selector_window "f" "keep" "n" { assumption } { arith } }
  { intro; have pos "i + 8 * g + u = i + (4 * (2 * g) + u)" { arith }
    rewrite [pos, selector_keep_def]; apply h6; assumption }
  { intro; have pos "i + 8 * g + (4 + u) = i + (4 * (2 * g + 1) + u)" { arith }
    rewrite [pos, selector_keep_def]; apply h8; assumption }
qed

theorem selector_lanes: !f keep n i m.
  pack_rank f keep n ==> i + 64 <= n ==> drop_masks (\r. keep (i + r)) m ==>
  (!g. g < 8 ==> vbyte (selector_counts m) g = DIFF (f (i + 8 * g + 8)) (f (i + 8 * g))) /\
  (!g j. g < 8 ==> j < 8 ==> keep (i + 8 * g + j) ==>
    DIFF (f (i + 8 * g + j)) (f (i + 8 * g)) < 8 /\
    unpack_digit (if g < 4 then count_low m 4112 158782817667724909582135624279842383188
      325796146621045775713516282589746 158798437896437949597794739394448947062
      else count_high m 4112 158782817667724909582135624279842383188
      325796146621045775713516282589746 158798437896437949597794739394448947062)
      (MOD g 4) (DIFF (f (i + 8 * g + j)) (f (i + 8 * g))) = j)
proof
  intro; split
  { intro; use selector_lanes_at "f" "keep" "n" "i" "m" "g"; assumption }
  { intro; use selector_lanes_at "f" "keep" "n" "i" "m" "g"
    note digit h8 "j"; unfold_at digit [selector_vector_def, count_tile_def]; split >> assumption }
qed

theorem selector_advance: !f keep n i m g.
  pack_rank f keep n ==> i + 64 <= n ==> drop_masks (\r. keep (i + r)) m ==> g < 8 ==>
  f (i + 8 * g + 8) = f (i + 8 * g) + vbyte (selector_counts m) g /\ vbyte (selector_counts m) g <= 8
proof
  intro; use selector_lanes_at "f" "keep" "n" "i" "m" "g"
  have span "f (i + 8 * g) <= f (i + 8 * g + 8) /\ f (i + 8 * g + 8) + (i + 8 * g) <= f (i + 8 * g) + (i + 8 * g + 8)"
  { apply pack_bounds "i + 8 * g + 8" "f" "keep" "n" { assumption } { arith } { arith } }
  cases span; split >> { diffs; arith }
qed

theorem selector_repeated: !v k. k < 256 ==>
  (lane_at 3 v 0 0 = load 8 (\j. k) 0) = (!g. g < 8 ==> vbyte (lane_at 3 v 0 0) g = k)
proof
  intro; split
  { intro; rewrite [h2, vbyte_def]
    apply load_digit "g" "8" "\j. k" "0" { assumption } { intro; assumption } }
  { intro
    have eight "pow2 3 = 8" { simp [pow2_num] }
    unfold [lane_at_def, vlane_def]; rewrite [eight, arith_mult_0r]
    apply load_same; intro
    have fit "j < 8" { cases h3; arith }
    note at count_extract "v" "j"
    note byte h2 "j"; unfold_at byte [at, look_byte]; assumption }
qed

theorem selector_sum: !g (f:num -> num) i k.
  (!t. t < 8 ==> f (i + 8 * t + 8) = f (i + 8 * t) + k) ==>
  g <= 8 ==> f (i + 8 * g) = f i + k * g
proof
  apply num_induct
  { intro; rewrite [arith_mult_0r, add_zero] }
  { intro
    have prev "f (i + 8 * n) = f i + k * n" { apply h1 { assumption } { arith } }
    have step "f (i + 8 * n + 8) = f (i + 8 * n) + k" { apply h2; arith }
    have at "i + 8 * SUC n = i + 8 * n + 8" { arith }
    rewrite [at]; rewrite [mult_suc]; arith }
qed

theorem selector_uniform: !f keep n i m k.
  pack_rank f keep n ==> i + 64 <= n ==> drop_masks (\r. keep (i + r)) m ==> k = 0 \/ k = 8 ==>
  (selector_counts m = load 8 (\j. k) 0) = (f (i + 64) = f i + k * 8)
proof
  intro
  note each selector_advance "f" "keep" "n" "i" "m"
  have fit "k < 256" { cases h4 >> arith }
  have repeated "(selector_counts m = load 8 (\j. k) 0) = (!g. g < 8 ==> vbyte (selector_counts m) g = k)"
  { unfold [selector_counts_def]; apply selector_repeated; assumption }
  rewrite [repeated]; split
  { intro
    have sum "f (i + 8 * 8) = f i + k * 8"
    { apply selector_sum
      { intro; use each "t"; note byte h5 "t"; arith }
      { arith } }
    have len "8 * 8 = 64" { arith }; unfold_at sum [len]; assumption }
  { intro
    use each "g"
    have before "f i <= f (i + 8 * g) /\ f (i + 8 * g) + i <= f i + (i + 8 * g)"
    { apply pack_bounds "i + 8 * g" "f" "keep" "n" { assumption } { arith } { arith } }
    have after "f (i + 8 * g + 8) <= f (i + 64) /\ f (i + 64) + (i + 8 * g + 8) <= f (i + 8 * g + 8) + (i + 64)"
    { apply pack_bounds "i + 64" "f" "keep" "n" { assumption } { arith } { arith } }
    cases before; cases after; cases h4 >> arith }
qed

theorem selector_extremes: !f keep n i m.
  pack_rank f keep n ==> i + 64 <= n ==> drop_masks (\r. keep (i + r)) m ==>
  ((selector_counts m = 0) = (f (i + 64) = f i)) /\
  ((selector_counts m = 578721382704613384) = (f (i + 64) = f i + 64))
proof
  intro
  have none "0 = 0 \/ 0 = 8" { left; arith }
  have all "8 = 0 \/ 8 = 8" { right; arith }
  note zero selector_uniform "f" "keep" "n" "i" "m" "0"
  note full selector_uniform "f" "keep" "n" "i" "m" "8"
  simp_at zero [spread8, add_zero]; simp_at full [spread8]; split >> assumption
qed
