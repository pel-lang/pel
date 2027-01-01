define unpack_data a b d e r = if r = 0 then a else if r = 1 then b else if r = 2 then d else e;

define unpack_words x y a b d e r =
  lane_look 0 (unpack_data a b d e r) (unpack_indices (if r < 2 then x else y) (2 * MOD r 2)) 0;

theorem unpack_group: !x y a b d e t j k. t < 8 ==> j < 8 ==> k < 8 ==>
  unpack_digit (if t < 4 then x else y) (MOD t 4) k = j ==>
  vbyte (unpack_words x y a b d e (DIV t 2)) (8 * MOD t 2 + k) =
  vbyte (unpack_data a b d e (DIV t 2)) (8 * MOD t 2 + j)
proof
  intro
  have src "(DIV t 2 < 2) = (t < 4)" { split >> { intro; arith } }
  have half "(2 * MOD (DIV t 2) 2 < 2) = (MOD t 4 < 2)" { split >> { intro; arith } }
  have parity "MOD (MOD t 4) 2 = MOD t 2" { arith }
  have same "unpack_indices (if DIV t 2 < 2 then x else y) (2 * MOD (DIV t 2) 2) = unpack_indices (if t < 4 then x else y) (MOD t 4)"
  { unfold [unpack_indices_def, unpack_zip_def]; rewrite [src, half] }
  have digit "unpack_digit (if t < 4 then x else y) (MOD t 4) k = j" { assumption }
  have group "MOD t 4 < 4" { arith }
  have bound "unpack_digit (if t < 4 then x else y) (MOD t 4) k < 8" { rewrite [digit]; assumption }
  note read unpack_lookup "if t < 4 then x else y" "unpack_data a b d e (DIV t 2)" "MOD t 4" "k"
  unfold_at read [digit, parity, look_byte]
  unfold [unpack_words_def]; rewrite [same]; assumption
qed

theorem unpack_windows: !h p i. (!r. r < 64 ==> h (p + i + r) < 256) ==>
  !t j. t < 8 ==> j < 8 ==>
    vbyte (unpack_data (load 16 h (p + i)) (load 16 h (p + i + 16)) (load 16 h (p + i + 32)) (load 16 h (p + i + 48)) (DIV t 2))
      (8 * MOD t 2 + j) = h (p + i + 8 * t + j)
proof
  intro
  have window "!r. r < 4 ==> unpack_data (load 16 h (p + i)) (load 16 h (p + i + 16)) (load 16 h (p + i + 32)) (load 16 h (p + i + 48)) r = load 16 h (p + i + 16 * r)"
  { intro
    have which "r = 0 \/ r = 1 \/ r = 2 \/ r = 3" { arith }
    cases which >> simp [unpack_data_def, add_zero] }
  have fit "DIV t 2 < 4" { arith }
  note group window "DIV t 2"
  have address "p + i + 16 * DIV t 2 + (8 * MOD t 2 + j) = p + i + 8 * t + j" { arith }
  have read "vbyte (load 16 h (p + i + 16 * DIV t 2)) (8 * MOD t 2 + j) = h (p + i + 16 * DIV t 2 + (8 * MOD t 2 + j))"
  { unfold [vbyte_def]; apply load_digit { arith }
    { intro
      have at "p + i + 16 * DIV t 2 + i' = p + i + (16 * DIV t 2 + i')" { arith }
      rewrite [at]; apply h1; arith } }
  rewrite [group, read, address]
qed

theorem unpack_words64: !x y a b d e keep f i h p.
  (!t j. t < 8 ==> j < 8 ==>
    vbyte (unpack_data a b d e (DIV t 2)) (8 * MOD t 2 + j) = h (p + i + 8 * t + j)) ==>
  (!t j. t < 8 ==> j < 8 ==> keep (i + 8 * t + j) ==>
    DIFF (f (i + 8 * t + j)) (f (i + 8 * t)) < 8 /\
    unpack_digit (if t < 4 then x else y) (MOD t 4) (DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = j) ==>
  !t j. t < 8 ==> j < 8 ==> keep (i + 8 * t + j) ==>
    vbyte (vlane 8 (unpack_words x y a b d e (DIV t 2)) (MOD t 2)) (DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = h (p + i + 8 * t + j)
proof
  intro
  note chosen h2 "t" "j"; cases chosen
  note read h1 "t" "j"
  note select unpack_group "x" "y" "a" "b" "d" "e" "t" "j" "DIFF (f (i + 8 * t + j)) (f (i + 8 * t))"
  note byte lane_byte "8" "unpack_words x y a b d e (DIV t 2)" "MOD t 2" "DIFF (f (i + 8 * t + j)) (f (i + 8 * t))"
  unfold_at select [byte, read]; unfold [vbyte_def]; assumption
qed
