theorem cs_inverse_0_0: !v p1 f p d k r z c A Q. f p = Ext (Movw 0 0 d 0 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> DIFF 4294967295 (k * 1) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 0 0 d 0 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (anot 0 (k * 1)) = UPDATE r d (DIFF 4294967295 (k * 1))" {
      apply a64_word_inverse >> { assumption | { simp [alim_def, WORD_def] } | arith } }
    rewrite [go_def, ago_def]; simp [pow2_num, u, h2, h5] } }
qed

theorem cs_inverse_0_1: !v p1 f p d k r z c A Q. f p = Ext (Movw 0 0 d 1 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> DIFF 4294967295 (k * 65536) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 0 0 d 1 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (anot 0 (k * 65536)) = UPDATE r d (DIFF 4294967295 (k * 65536))" {
      apply a64_word_inverse >> { assumption | { simp [alim_def, WORD_def] } | arith } }
    rewrite [go_def, ago_def]; simp [pow2_num, u, h2, h5] } }
qed

theorem cs_inverse_1_0: !v p1 f p d k r z c A Q. f p = Ext (Movw 1 0 d 0 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> DIFF 18446744073709551615 (k * 1) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 1 0 d 0 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (anot 1 (k * 1)) = UPDATE r d (DIFF 18446744073709551615 (k * 1))" {
      apply a64_word_inverse >> { assumption | { simp [alim_def, WORD_def] } | arith } }
    rewrite [go_def, ago_def]; simp [pow2_num, u, h2, h5] } }
qed

theorem cs_inverse_1_1: !v p1 f p d k r z c A Q. f p = Ext (Movw 1 0 d 1 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> DIFF 18446744073709551615 (k * 65536) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 1 0 d 1 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (anot 1 (k * 65536)) = UPDATE r d (DIFF 18446744073709551615 (k * 65536))" {
      apply a64_word_inverse >> { assumption | { simp [alim_def, WORD_def] } | arith } }
    rewrite [go_def, ago_def]; simp [pow2_num, u, h2, h5] } }
qed

theorem cs_inverse_1_2: !v p1 f p d k r z c A Q. f p = Ext (Movw 1 0 d 2 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> DIFF 18446744073709551615 (k * 4294967296) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 1 0 d 2 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (anot 1 (k * 4294967296)) = UPDATE r d (DIFF 18446744073709551615 (k * 4294967296))" {
      apply a64_word_inverse >> { assumption | { simp [alim_def, WORD_def] } | arith } }
    rewrite [go_def, ago_def]; simp [pow2_num, u, h2, h5] } }
qed

theorem cs_inverse_1_3: !v p1 f p d k r z c A Q. f p = Ext (Movw 1 0 d 3 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> DIFF 18446744073709551615 (k * 281474976710656) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 1 0 d 3 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (anot 1 (k * 281474976710656)) = UPDATE r d (DIFF 18446744073709551615 (k * 281474976710656))" {
      apply a64_word_inverse >> { assumption | { simp [alim_def, WORD_def] } | arith } }
    rewrite [go_def, ago_def]; simp [pow2_num, u, h2, h5] } }
qed
