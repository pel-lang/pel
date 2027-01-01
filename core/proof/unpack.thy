define unpack_digit v g k = MOD (DIV (lane_at 2 v g 0) (pow2 (4 * k))) 16;

define unpack_nibble x k = if MOD k 2 = 0 then MOD x 16 else DIV x 16;

define unpack_zip a b g = if g < 2 then lane_ziplow 0 a b 0 else lane_ziphigh 0 a b 0;

define unpack_biased v = lane_or 0 v (lane_spread 3 9838263503687778304 0 0) 0;

define unpack_indices v g =
  unpack_zip (lane_and 0 (unpack_biased v) (lane_spread 0 15 0 0) 0) (lane_right 4 0 (unpack_biased v) 0 0) g;

theorem unpack_byte: !v g k. k < 8 ==>
  unpack_nibble (vbyte v (4 * g + DIV k 2)) k = unpack_digit v g k
proof
  intro
  have byte "vbyte v (4 * g + DIV k 2) = MOD (DIV (vlane 4 v g) (octet_limit (DIV k 2))) 256" { apply lane_byte; arith }
  unfold [unpack_digit_def, unpack_nibble_def, lane_at_def]; rewrite [pow2_2, byte, octet_pow]
  cases "MOD k 2 = 0"
  { have e "4 * k = 8 * DIV k 2" { arith }
    have yes "(MOD k 2 = 0) = T" { simp }
    rewrite [e, yes, select_yes]; arith }
  { have e "4 * k = 8 * DIV k 2 + 4" { arith }
    have no "(MOD k 2 = 0) = F" { simp }
    have high "DIV (DIV (vlane 4 v g) (pow2 (8 * DIV k 2))) 16 = DIV (vlane 4 v g) (pow2 (8 * DIV k 2) * 16)"
    { apply table_divide { apply pow2_pos } { arith } }
    rewrite [e, no, select_no, table_power, pow2_4]; arith }
qed

theorem unpack_offset: !g t. g < 4 ==> t < 4 ==>
  vbyte (lane_spread 3 9838263503687778304 0 0) (4 * g + t) = 136 * MOD g 2
proof
  intro
  have rep "load 8 (\i. 136 * DIV i 4) 0 = 9838263503687778304" { rewrite [spread8]; simp }
  have part "!j. j < 8 ==> MOD (DIV 9838263503687778304 (octet_limit j)) 256 = 136 * DIV j 4"
  { intro
    note read load_digit "j" "8" "\i. 136 * DIV i 4" "0"
    have r "MOD (DIV (load 8 (\i. 136 * DIV i 4) 0) (octet_limit j)) 256 = 136 * DIV (0 + j) 4"
    { apply read; intro; arith }
    have z "0 + j = j" { arith }
    unfold_at r [rep, z]; assumption }
  have word "vbyte (lane_spread 3 9838263503687778304 0 0) (4 * g + t) = MOD (DIV 9838263503687778304 (octet_limit (MOD (4 * g + t) 8))) 256"
  { apply spread_digit "3" "8" { simp [pow2_num] } { arith } { arith } }
  have at "MOD (DIV 9838263503687778304 (octet_limit (MOD (4 * g + t) 8))) 256 = 136 * DIV (MOD (4 * g + t) 8) 4" { apply part; arith }
  rewrite [word, at]; arith
qed

theorem unpack_or: !b x k. b < 2 ==> unpack_nibble x k < 8 ==>
  unpack_nibble (BOR x (136 * b)) k = 8 * b + unpack_nibble x k
proof
  intro
  have shift "!n a. 3 <= n ==> 16 <= pow2 n ==> a < 8 ==> bitw or_bit n (8 * b) a = 8 * b + a"
  { intro
    have e "b * pow2 3 = 8 * b" { simp [pow2_num]; arith }
    have go "bitw or_bit n (b * pow2 3) a = b * pow2 3 + a"
    { apply bor_disjoint_n { assumption } { simp [pow2_num]; arith } { rewrite [e]; arith } }
    unfold_at go [e]; assumption }
  have l "MOD (136 * b) 16 = 8 * b" { arith }
  have h "DIV (136 * b) 16 = 8 * b" { arith }
  have full "4 + 60 = 64" { arith }
  have separate "bitw or_bit 64 (136 * b) x = bitw or_bit 4 (136 * b) x + 16 * bitw or_bit 60 (8 * b) (DIV x 16)"
  { note go bitw_split "or_bit" "4" "60" "136 * b" "x"
    unfold_at go [full, pow2_4, h]; assumption }
  note wide bitw_width "or_bit"
  have bound "bitw or_bit 4 (136 * b) x < pow2 4" { apply wide; apply or_bit2 }
  unfold_at bound [pow2_4]
  note swapped bor_comm "x" "136 * b"
  unfold [unpack_nibble_def]; rewrite [swapped, BOR_def, separate]
  cases "MOD k 2 = 0"
  { have yes "(MOD k 2 = 0) = T" { simp }
    unfold_at h2 [unpack_nibble_def, yes, select_yes]
    note sm smooth_or; unfold_at sm [smooth_def]
    note commute bitw_comm "or_bit"
    have turn "!a c. bitw or_bit 4 a c = bitw or_bit 4 c a" { intro; apply commute; assumption }
    note first bitw_low "or_bit" "4" "136 * b" "x"
    note second bitw_low "or_bit" "4" "x" "8 * b"
    unfold_at first [pow2_4, l]; unfold_at second [pow2_4]
    have value "bitw or_bit 4 (8 * b) (MOD x 16) = 8 * b + MOD x 16"
    { apply shift { arith } { rewrite [pow2_4]; arith } { assumption } }
    note one turn "x" "8 * b"; note two turn "MOD x 16" "8 * b"
    rewrite [yes, select_yes]; arith }
  { have no "(MOD k 2 = 0) = F" { simp }
    unfold_at h2 [unpack_nibble_def, no, select_no]
    have value "bitw or_bit 60 (8 * b) (DIV x 16) = 8 * b + DIV x 16"
    { apply shift { arith } { simp [pow2_num] } { assumption } }
    rewrite [no, select_no]; arith }
qed

theorem unpack_zip_byte: !a b g k. g < 4 ==> k < 8 ==>
  lane_at 0 (unpack_zip a b g) (8 * MOD g 2 + k) 0 =
  (if MOD k 2 = 0 then lane_at 0 a (4 * g + DIV k 2) 0 else lane_at 0 b (4 * g + DIV k 2) 0)
proof
  intro
  have read "!(f:num -> num). vlane 1 (vput 1 f) (8 * MOD g 2 + k) = MOD (f (8 * MOD g 2 + k)) (pow2 (8 * 1))"
  { intro; apply vlane_vput; arith }
  have small "!x i. MOD (vlane 1 x i) (pow2 8) = vlane 1 x i" { intro; apply table_small; note p vlane_small "1" "x" "i"; simp_at p; assumption }
  have parity "MOD (8 * MOD g 2 + k) 2 = MOD k 2" { arith }
  unfold [unpack_zip_def, lane_at_def]; rewrite [pow2_zero]
  cases "g < 2"
  { have yes "(g < 2) = T" { simp }
    have low "DIV (8 * MOD g 2 + k) 2 = 4 * g + DIV k 2" { arith }
    rewrite [yes, select_yes, lane_ziplow_def, pow2_zero, read, parity, low]
    cases "MOD k 2 = 0" >> simp [small] }
  { have no "(g < 2) = F" { simp }
    have high "8 + DIV (8 * MOD g 2 + k) 2 = 4 * g + DIV k 2" { arith }
    rewrite [no, select_no, lane_ziphigh_def, pow2_zero, read, parity, high]
    cases "MOD k 2 = 0" >> simp [small] }
qed

theorem unpack_split: !v g k. g < 4 ==> k < 8 ==>
  lane_at 0 (unpack_zip (lane_and 0 v (lane_spread 0 15 0 0) 0) (lane_right 4 0 v 0 0) g) (8 * MOD g 2 + k) 0 =
  unpack_nibble (vbyte v (4 * g + DIV k 2)) k
proof
  intro
  have mask "lane_at 0 (lane_spread 0 15 0 0) (4 * g + DIV k 2) 0 = MOD 15 256"
  { apply at_spread "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have low "lane_at 0 (lane_and 0 v (lane_spread 0 15 0 0) 0) (4 * g + DIV k 2) 0 = BAND (lane_at 0 v (4 * g + DIV k 2) 0) (lane_at 0 (lane_spread 0 15 0 0) (4 * g + DIV k 2) 0)"
  { apply at_and "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } { arith } }
  have high "lane_at 0 (lane_right 4 0 v 0 0) (4 * g + DIV k 2) 0 = DIV (lane_at 0 v (4 * g + DIV k 2) 0) 16"
  { apply at_right "0" "1" "4" "16" { simp } { rewrite [pow2_4] } { arith } }
  note go unpack_zip_byte "lane_and 0 v (lane_spread 0 15 0 0) 0" "lane_right 4 0 v 0 0" "g" "k"
  rewrite [go, low, high, mask, band_15, look_byte, unpack_nibble_def]
qed

theorem unpack_index: !v g k. g < 4 ==> k < 8 ==> unpack_digit v g k < 8 ==>
  lane_at 0 (unpack_indices v g) (8 * MOD g 2 + k) 0 = 8 * MOD g 2 + unpack_digit v g k
proof
  intro
  note parts unpack_split "unpack_biased v" "g" "k"
  note digit unpack_byte "v" "g" "k"
  have bias "vbyte (lane_spread 3 9838263503687778304 0 0) (4 * g + DIV k 2) = 136 * MOD g 2"
  { apply unpack_offset { assumption } { arith } }
  have byte "vbyte (unpack_biased v) (4 * g + DIV k 2) = BOR (vbyte v (4 * g + DIV k 2)) (136 * MOD g 2)"
  { unfold [unpack_biased_def]
    have fit "4 * g + DIV k 2 < 16" { arith }
    note go look_or "v" "lane_spread 3 9838263503687778304 0 0" "4 * g + DIV k 2"
    rewrite [go, bias] }
  have add "unpack_nibble (BOR (vbyte v (4 * g + DIV k 2)) (136 * MOD g 2)) k = 8 * MOD g 2 + unpack_nibble (vbyte v (4 * g + DIV k 2)) k"
  { apply unpack_or { arith } { rewrite [digit]; assumption } }
  unfold [unpack_indices_def]; rewrite [parts, byte, add, digit]
qed

theorem unpack_lookup: !v t g k. g < 4 ==> k < 8 ==> unpack_digit v g k < 8 ==>
  lane_at 0 (lane_look 0 t (unpack_indices v g) 0) (8 * MOD g 2 + k) 0 =
  lane_at 0 t (8 * MOD g 2 + unpack_digit v g k) 0
proof
  intro
  note index unpack_index "v" "g" "k"
  have out "8 * MOD g 2 + k < 16" { arith }
  have in "lane_at 0 (unpack_indices v g) (8 * MOD g 2 + k) 0 < 16" { rewrite [index]; arith }
  note lookup at_look_known "t" "unpack_indices v g" "8 * MOD g 2 + k"
  rewrite [lookup, index]
qed
