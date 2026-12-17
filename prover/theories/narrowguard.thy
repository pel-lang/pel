theorem cs_sxt_7_r: !v p1 f p d n r z c A Q lim0. f p = Ext (Bfm 0 0 d n 0 7) ==> WADD p 4 = p1 ==>
  d < 31 /\ n < 31 ==> MOD (MOD (MOD (r n) 256 + 128) 256 + 4294967168) 4294967296 = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Bfm 0 0 d n 0 7)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (abfm 0 0 0 7 (aget 0 r d) (aget 0 r n)) = UPDATE r d (MOD (MOD (MOD (r n) 256 + 128) 256 + 4294967168) 4294967296)" { apply narrow_word_8 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h6] } }
qed

theorem cs_sxt_15_r: !v p1 f p d n r z c A Q lim0. f p = Ext (Bfm 0 0 d n 0 15) ==> WADD p 4 = p1 ==>
  d < 31 /\ n < 31 ==> MOD (MOD (MOD (r n) 65536 + 32768) 65536 + 4294934528) 4294967296 = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Bfm 0 0 d n 0 15)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (abfm 0 0 0 15 (aget 0 r d) (aget 0 r n)) = UPDATE r d (MOD (MOD (MOD (r n) 65536 + 32768) 65536 + 4294934528) 4294967296)" { apply narrow_word_16 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h6] } }
qed

theorem cs_addiw_r: !v p1 f p d n k r z c A Q lim0. f p = Ext (AddI 0 0 0 d n k) ==> WADD p 4 = p1 ==>
  d < 31 /\ n < 31 /\ k < 4096 ==> MOD (r n + k) 4294967296 = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (AddI 0 0 0 d n k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    rewrite [go_def, ago_def]; simp [aadd_def, asum_def, anot_def, aputsp_def, agetsp_def, alim_def, narrow_add_word, h2, h7] } }
qed

theorem cs_subiw_r: !v p1 f p d n k r z c A Q lim0. f p = Ext (AddI 0 1 0 d n k) ==> WADD p 4 = p1 ==>
  d < 31 /\ n < 31 /\ k < 4096 ==> MOD (r n + DIFF 4294967296 k) 4294967296 = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (AddI 0 1 0 d n k)" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have norm "MOD (MOD (r n) 4294967296 + DIFF 4294967295 (MOD k 4294967296) + 1) 4294967296 = MOD (r n + DIFF 4294967296 k) 4294967296" { apply narrow_sub_word; assumption }
    have hi "DIFF 4294967296 1 = 4294967295" { arith }
    rewrite [go_def, ago_def]; simp [aadd_def, asum_def, anot_def, aputsp_def, agetsp_def, alim_def, hi, norm, h2, h7] } }
qed
