theorem pack_pair_span: !A a b.
  permits A a 64 ==> a <= b ==> b + 16 <= a + 64 ==> !j. j < 16 ==> A (b + j)
proof
  intro; have at "b + j = a + (DIFF b a + j)" { diffs; arith }
  rewrite [at]; apply may_access "A" "a" "64" { assumption } { diffs; arith }
qed

theorem pack_pair_bytes: !m a b.
  ordinary a 64 m ==> a <= b ==> b + 16 <= a + 64 ==> !j. j < 16 ==> m (b + j) < 256
proof
  intro; have at "b + j = a + (DIFF b a + j)" { diffs; arith }
  rewrite [at]; apply typed_at "a" "64" { assumption } { diffs; arith }
qed

theorem pack_pair_forward: !a.
  a + 64 < WORD ==>
  WADD a (MOD (wsign 7 2 * 16) WORD) = a + 32 /\
  WADD a (MOD (wsign 7 4 * 16) WORD) = a + 64
proof
  intro; split >> { simp [wsign_def, wtop_def, pow2_num, WORD_def] >> { apply wadd_small >> arith } }
qed

theorem pack_pair_backward: !a.
  a + 64 < WORD ==>
  WADD (a + 64) (MOD (wsign 7 124 * 16) WORD) = a /\
  WADD (a + 64) (MOD (wsign 7 126 * 16) WORD) = a + 32
proof
  intro; unfold_at h1 [WORD_def]
  split >> { simp [wsign_def, wtop_def, pow2_num, WADD_def, WORD_def] >> arith }
qed

theorem pack_load_pairs: !base i f R W v z c p m nf vf post.
  f p = Wide (Wtwin 2 1 2 3 4 2) ==> f (p + 4) = Wide (Wtwins 2 1 0 0 1 4 4) ==>
  p + 8 < WORD ==> v 4 = base + i ==> ordinary (base + i) 64 m ==> permits R (base + i) 64 ==>
  (!u. pack_fixed (UPDATE v 4 (base + i + 64)) u ==>
    vget u 0 = vall (load 16 m (base + i + 0)) ==> vget u 1 = vall (load 16 m (base + i + 16)) ==>
    vget u 2 = vall (load 16 m (base + i + 32)) ==> vget u 3 = vall (load 16 m (base + i + 48)) ==>
    returns f R W (Mach u z c (p + 8) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have end "base + i + 64 < WORD" { unfold_at h5 [ordinary_def]; assumption }
  have offsets "WADD (base + i) (MOD (wsign 7 2 * 16) WORD) = base + i + 32 /\ WADD (base + i) (MOD (wsign 7 4 * 16) WORD) = base + i + 64"
  { apply pack_pair_forward; assumption }
  cases offsets
  apply step_two_in "Wide (Wtwin 2 1 2 3 4 2)" "16" "2" "3" "4" "base + i + 32" "base + i + 48" "load 16 m (base + i + 32)" "load 16 m (base + i + 48)" "p + 4"
  { assumption } { apply wadd_small >> arith }
  { apply word_wtwin "2" "16" "1" "2" "3" "4" "2" "base + i" { assumption } { simp [pow2_num] } { assumption } }
  { arith } { arith } { arith }
  { apply pack_pair_span "R" "base + i" >> { assumption | arith } }
  { apply pack_pair_span "R" "base + i" >> { assumption | arith } }
  { apply whole_vload { apply pack_pair_bytes "m" "base + i" >> { assumption | arith } } { simp } }
  { apply whole_vload { apply pack_pair_bytes "m" "base + i" >> { assumption | arith } } { simp } }
  apply step_both_in "Wide (Wtwins 2 1 0 0 1 4 4)" "16" "0" "1" "4" "base + i + 0" "base + i + 64" "base + i + 16" "load 16 m (base + i + 0)" "load 16 m (base + i + 16)" "p + 8"
  { assumption } { apply wadd_small >> arith }
  { apply word_wtwins_after "2" "16" "1" "0" "1" "4" "4" "base + i"
    { simp [setv_low] } { simp [pow2_num] } { assumption } { arith } }
  { arith } { arith } { arith }
  { apply pack_pair_span "R" "base + i" >> { assumption | arith } }
  { apply pack_pair_span "R" "base + i" >> { assumption | arith } }
  { apply whole_vload { apply pack_pair_bytes "m" "base + i" >> { assumption | arith } } { simp } }
  { apply whole_vload { apply pack_pair_bytes "m" "base + i" >> { assumption | arith } } { simp } }
  apply h7
  { apply pack_update
    { apply pack_vec
      { apply pack_vec
        { apply pack_vec
          { apply pack_vec { apply pack_same } { left; arith } { arith } }
          { left; arith } { arith } }
        { left; arith } { arith } }
      { left; arith } { arith } }
    { arith } }
  { simp [vget_upd, vget_own, vget_below, vget_above] }
  { simp [vget_upd, vget_own, vget_below, vget_above] }
  { simp [vget_upd, vget_own, vget_below, vget_above] }
  { simp [vget_upd, vget_own, vget_below, vget_above] }
qed

theorem pack_write_pairs: !base k data f R W v z c p m nf vf post.
  f p = Wide (Wtwin 2 0 0 1 3 124) ==> f (p + 4) = Wide (Wtwin 2 0 2 3 3 126) ==>
  p + 8 < WORD ==> v 3 = base + k + 64 ==> base + k + 64 < WORD ==> permits W (base + k) 64 ==>
  vget v 0 = vall (data 0) ==> vget v 1 = vall (data 1) ==>
  vget v 2 = vall (data 2) ==> vget v 3 = vall (data 3) ==>
  returns f R W (Mach v z c (p + 8) (pack_store_pairs m (base + k) data) nf vf) post ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have offsets "WADD (base + k + 64) (MOD (wsign 7 124 * 16) WORD) = base + k /\ WADD (base + k + 64) (MOD (wsign 7 126 * 16) WORD) = base + k + 32"
  { apply pack_pair_backward; assumption }
  cases offsets
  apply step_two_out "Wide (Wtwin 2 0 0 1 3 124)" "16" "0" "1" "3" "base + k" "base + k + 16" "pack_store_pair m (base + k) data 0" "p + 4"
  { assumption } { apply wadd_small >> arith }
  { apply word_wtwin "2" "16" "0" "0" "1" "3" "124" "base + k + 64" { assumption } { simp [pow2_num] } { assumption } }
  { arith } { arith } { arith }
  { apply pack_pair_span "W" "base + k" >> { assumption | arith } }
  { apply pack_pair_span "W" "base + k" >> { assumption | arith } }
  { have one "0 + 1 = 1" { arith }; rewrite [pack_store_pair_def, one]; apply whole_puts >> assumption }
  apply step_two_out "Wide (Wtwin 2 0 2 3 3 126)" "16" "2" "3" "3" "base + k + 32" "base + k + 32 + 16" "pack_store_pairs m (base + k) data" "p + 8"
  { assumption } { apply wadd_small >> arith }
  { apply word_wtwin "2" "16" "0" "2" "3" "3" "126" "base + k + 64" { assumption } { simp [pow2_num] } { assumption } }
  { arith } { arith } { arith }
  { apply pack_pair_span "W" "base + k" >> { assumption | arith } }
  { apply pack_pair_span "W" "base + k" >> { assumption | arith } }
  { have three "2 + 1 = 3" { arith }; rewrite [pack_store_pairs_def, pack_store_pair_def, three]; apply whole_puts >> assumption }
  assumption
qed
