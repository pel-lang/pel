define pack_writes_frame (v:num -> num) (u:num -> num) =
  (!j. ~(j = 3) ==> ~(j = 10) ==> ~(j = 11) ==> u j = v j) /\
  (!j. vget u j = vget v j);

theorem pack_writes_tables: !v u. pack_writes_frame v u ==> pack_tables v ==> pack_tables u
proof
  intro; unfold_at h1 [pack_writes_frame_def]
  have eq "u 9 = v 9" { apply h1 >> arith }
  unfold [pack_tables_def]; rewrite [eq, h3]; unfold_at h2 [pack_tables_def]; conjs >> assumption
qed

theorem pack_written: !v u d x a. pack_writes_frame v u ==> d = 10 \/ d = 11 ==>
  pack_writes_frame v (UPDATE (UPDATE u d x) 3 a)
proof
  intro; unfold_at h1 [pack_writes_frame_def]; unfold [pack_writes_frame_def]
  split
  { intro; have other "~(j = d)" { cases h2 >> arith }
    have eq "u j = v j" { apply h1 >> assumption }
    simp [UPDATE_def, other, eq] }
  { intro
    have one "vget (UPDATE u d x) j = vget u j" { apply vget_upd; cases h2 >> arith }
    have two "vget (UPDATE (UPDATE u d x) 3 a) j = vget (UPDATE u d x) j" { apply vget_upd; arith }
    rewrite [two, one]; apply h3 }
qed

theorem pack_write_field: !t d v p q R W z c m nf vf.
  v 8 < WORD ==> ~(d = 31) ==> WADD p 4 = q ==>
  go (Ext (Bfm 1 2 d 8 (8 * t) (8 * t + 7))) R W v z c p m nf vf =
    Mach (UPDATE v d (vbyte (v 8) t)) z c q m nf vf
proof
  intro
  have yes "(8 * t <= 8 * t + 7) = T" { simp; arith }
  have width "DIFF (8 * t + 7 + 1) (8 * t) = 8" { diffs; arith }
  have get "aget 1 v 8 = v 8" { simp [aget_def, alim_def]; apply within_word; assumption }
  have extract "abfm 1 2 (8 * t) (8 * t + 7) (aget 1 v d) (v 8) = vbyte (v 8) t"
  { simp [abfm_def, abfsrc_def, abfk_def, abfpos_def, afield_def, vbyte_def, yes, width, octet_pow, pow2_num]; arith }
  have small "MOD (vbyte (v 8) t) WORD = vbyte (v 8) t"
  { apply within_word; note bound vbyte_small "v 8" "t"; unfold [WORD_def]; arith }
  rewrite [go_def, ago_def, get, extract, h3]
  simp [aput_def, alim_def, small]
qed

theorem pack_write_pair: !f R W p base n keep rank i data v z c nf vf post.
  pack_rank rank keep n ==> i + 64 <= n ==> base + n < WORD ==> permits W base n ==>
  v 8 < WORD ==>
  (!t. t < 8 ==> vbyte (v 8) t = DIFF (rank (i + 8 * t + 8)) (rank (i + 8 * t))) ==>
  (!t. t < 4 ==> vget v t = vall (data t)) ==> p + 64 < WORD ==>
  !t d u m. t < 8 ==> d = 10 \/ d = 11 ==>
  f (p + 8 * t) = Ext (Bfm 1 2 d 8 (8 * t) (8 * t + 7)) ==>
  f (p + (8 * t + 4)) = Wide (Wstlane (MOD t 2) d (DIV t 2) 3) ==>
  pack_writes_frame v u ==> u 3 = base + rank (i + 8 * t) ==>
  (!s. pack_writes_frame v s ==> s 3 = base + rank (i + (8 * t + 8)) ==>
    returns f R W (Mach s z c (p + (8 * t + 8))
      (store 8 m (base + rank (i + 8 * t)) (pack_words data t)) nf vf) post) ==>
  returns f R W (Mach u z c (p + 8 * t) m nf vf) post
proof
  intro
  have start "rank (i + 8 * t) <= i + 8 * t" { apply pack_limit "rank" "keep" "n" { assumption } { arith } }
  have onward "WADD (base + rank (i + 8 * t)) (vbyte (v 8) t) = base + rank (i + (8 * t + 8))"
  { have room "i + 8 * t + 8 <= n" { arith }
    have all "8 <= 8" { arith }
    note inc pack_advance8 "rank" "keep" "n" "i + 8 * t" "8"
    have end "i + (8 * t + 8) = i + 8 * t + 8" { arith }
    have stride "vbyte (v 8) t = DIFF (rank (i + 8 * t + 8)) (rank (i + 8 * t))" { apply h6; assumption }
    cases inc; rewrite [end]; apply wadd_small { rewrite [stride]; arith } { arith } }
  have same "pack_writes_frame v u" { assumption }
  unfold_at same [pack_writes_frame_def]
  have eight "u 8 = v 8" { apply h16 >> arith }
  have dst "~(d = 31)" { cases h10 >> arith }
  have low "d < 64" { cases h10 >> arith }
  have live "vget (UPDATE u d (vbyte (v 8) t)) (DIV t 2) = vall (data (DIV t 2))"
  { have old "vget (UPDATE u d (vbyte (v 8) t)) (DIV t 2) = vget u (DIV t 2)" { apply vget_upd; assumption }
    rewrite [old, h17]; apply h7; arith }
  have lane "wlane 8 (lanes (UPDATE u d (vbyte (v 8) t)) (DIV t 2)) (MOD t 2) = pack_words data t"
  { unfold [pack_words_def]; apply wlane_vget { assumption } { arith } }
  apply write_form "Ext (Bfm 1 2 d 8 (8 * t) (8 * t + 7))" "UPDATE u d (vbyte (u 8) t)" "z" "c" "nf" "vf" "p + (8 * t + 4)"
  { assumption }
  { apply pack_write_field { rewrite [eight]; assumption } { assumption } { apply wadd_small >> arith } }
  rewrite [eight]
  apply step_moved_out "Wide (Wstlane (MOD t 2) d (DIV t 2) 3)" "8" "DIV t 2" "MOD t 2" "3" "base + rank (i + 8 * t)" "base + rank (i + (8 * t + 8))" "store 8 m (base + rank (i + 8 * t)) (pack_words data t)" "p + (8 * t + 8)"
  { assumption }
  { apply wadd_small >> arith }
  { apply word_stlane "MOD t 2" "d" "DIV t 2" "3" "base + rank (i + 8 * t)" "vbyte (v 8) t"
    { have diff "~(3 = d)" { cases h10 >> arith }; simp [UPDATE_def, diff, h14] }
    { simp [UPDATE_def, dst] }
    { simp }
    { assumption } }
  { arith }
  { arith }
  { intro; have pos "base + rank (i + 8 * t) + j = base + (rank (i + 8 * t) + j)" { arith }
    rewrite [pos]; apply may_access "W" "base" "n" { assumption } { arith } }
  { rewrite [lane] }
  apply h15 { apply pack_written >> assumption } { simp [UPDATE_def] }
qed

define pack_writes_code (f:num -> instr) p =
  f p = Ext (Bfm 1 2 10 8 0 7) /\
  f (p + 4) = Wide (Wstlane 0 10 0 3) /\
  f (p + 8) = Ext (Bfm 1 2 11 8 8 15) /\
  f (p + 12) = Wide (Wstlane 1 11 0 3) /\
  f (p + 16) = Ext (Bfm 1 2 10 8 16 23) /\
  f (p + 20) = Wide (Wstlane 0 10 1 3) /\
  f (p + 24) = Ext (Bfm 1 2 11 8 24 31) /\
  f (p + 28) = Wide (Wstlane 1 11 1 3) /\
  f (p + 32) = Ext (Bfm 1 2 10 8 32 39) /\
  f (p + 36) = Wide (Wstlane 0 10 2 3) /\
  f (p + 40) = Ext (Bfm 1 2 11 8 40 47) /\
  f (p + 44) = Wide (Wstlane 1 11 2 3) /\
  f (p + 48) = Ext (Bfm 1 2 10 8 48 55) /\
  f (p + 52) = Wide (Wstlane 0 10 3 3) /\
  f (p + 56) = Ext (Bfm 1 2 11 8 56 63) /\
  f (p + 60) = Wide (Wstlane 1 11 3 3);

theorem pack_writes: !f R W p base n keep rank i data v z c m nf vf post.
  pack_writes_code f p ==> p + 64 < WORD ==>
  pack_rank rank keep n ==> i + 64 <= n ==> base + n < WORD ==> permits W base n ==>
  v 3 = base + rank i ==> v 8 < WORD ==>
  (!t. t < 8 ==> vbyte (v 8) t = DIFF (rank (i + 8 * t + 8)) (rank (i + 8 * t))) ==>
  (!t. t < 4 ==> vget v t = vall (data t)) ==>
  (!u. pack_writes_frame v u ==> u 3 = base + rank (i + 64) ==>
    returns f R W (Mach u z c (p + 64) (pack_stores 8 m base i rank (pack_words data)) nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  note pair pack_write_pair "f" "R" "W" "p" "base" "n" "keep" "rank" "i" "data" "v" "z" "c" "nf" "vf" "post"
  unfold_at h1 [pack_writes_code_def]
  note s0 pair "0" "10"; simp_at s0 []
  note s1 pair "1" "11"; simp_at s1 []
  note s2 pair "2" "10"; simp_at s2 []
  note s3 pair "3" "11"; simp_at s3 []
  note s4 pair "4" "10"; simp_at s4 []
  note s5 pair "5" "11"; simp_at s5 []
  note s6 pair "6" "10"; simp_at s6 []
  note s7 pair "7" "11"; simp_at s7 []
  have same "pack_writes_frame v v" { unfold [pack_writes_frame_def]; simp }
  apply h27 { assumption } { assumption }; intro
  apply h28 { assumption } { assumption }; intro
  apply h29 { assumption } { assumption }; intro
  apply h30 { assumption } { assumption }; intro
  apply h31 { assumption } { assumption }; intro
  apply h32 { assumption } { assumption }; intro
  apply h33 { assumption } { assumption }; intro
  apply h34 { assumption } { assumption }; intro
  unfold_at h11 [pack_stores_eight]
  apply h11 >> assumption
qed
