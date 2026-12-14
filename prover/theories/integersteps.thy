theorem cs_madd: !t v p1 f p d n m a r z c A Q. f p = Ext (Dp3 1 0 0 d n m a) ==> WADD p 4 = p1 ==>
  d < 31 /\ n < 31 /\ m < 31 /\ a < 31 ==> WMUL (r n) (r m) = t ==> WADD t (r a) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Dp3 1 0 0 d n m a)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (adp3 1 0 0 (aget 1 r a) (aget 1 r n) (aget 1 r m)) = UPDATE r d (WADD (WMUL (r n) (r m)) (r a))" { apply a64_word_madd >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h7, h8] } }
qed

theorem cs_wide_1: !v p1 f p d k r z c A Q. f p = Ext (Movw 1 2 d 1 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> k * 65536 = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 1 2 d 1 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (k * pow2 16) = UPDATE r d (k * 65536)" { apply a64_word_wide_16 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5] } }
qed

theorem cs_wide_2: !v p1 f p d k r z c A Q. f p = Ext (Movw 1 2 d 2 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> k * 4294967296 = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 1 2 d 2 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (k * pow2 32) = UPDATE r d (k * 4294967296)" { apply a64_word_wide_32 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5] } }
qed

theorem cs_wide_3: !v p1 f p d k r z c A Q. f p = Ext (Movw 1 2 d 3 k) ==> WADD p 4 = p1 ==>
  d < 31 /\ k < 65536 ==> k * 281474976710656 = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Movw 1 2 d 3 k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (k * pow2 48) = UPDATE r d (k * 281474976710656)" { apply a64_word_wide_48 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5] } }
qed
