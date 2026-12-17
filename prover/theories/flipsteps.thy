theorem cs_flip2: !b0 b1 p1 f p d n r z c A Q. f p = Ext (Dp1 0 1 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==> r n = b0 + 256 * (b1) ==> b0 < 256 ==> b1 < 256 ==>
  tri f (cst p1 (UPDATE r d (b1 + 256 * (b0))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Dp1 0 1 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (b1 + 256 * (b0))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (aone 0 1 (aget 0 r n)) = UPDATE r d (packed_flip2 (r n))" { apply packed_rev_2 >> assumption }
    have eq "packed_flip2 (b0 + 256 * (b1)) = b1 + 256 * (b0)" { apply packed_flip_2 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5, eq] } }
qed

theorem cs_flip4: !b0 b1 b2 b3 p1 f p d n r z c A Q. f p = Ext (Dp1 0 2 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==> r n = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3))) ==> b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==>
  tri f (cst p1 (UPDATE r d (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Dp1 0 2 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (aone 0 2 (aget 0 r n)) = UPDATE r d (packed_flip4 (r n))" { apply packed_rev_4 >> assumption }
    have eq "packed_flip4 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))) = b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))" { apply packed_flip_4 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5, eq] } }
qed

theorem cs_flip8: !b0 b1 b2 b3 b4 b5 b6 b7 p1 f p d n r z c A Q. f p = Ext (Dp1 1 3 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==> r n = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))))) ==> b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  tri f (cst p1 (UPDATE r d (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))))))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Ext (Dp1 1 3 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))))))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (aone 1 3 (aget 1 r n)) = UPDATE r d (packed_flip8 (r n))" { apply packed_rev_8 >> assumption }
    have eq "packed_flip8 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) = b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))" { apply packed_flip_8 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5, eq] } }
qed
