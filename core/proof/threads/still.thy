theorem amem_still: !g k kd t n a r s A B z c p h nf vf. amem k kd t n a r s A B z c p g nf vf = Mach r z c p g nf vf ==>
  amem k kd t n a r s A B z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [amem_def]; unfold [amem_def]; cases "kd = 0"
  { cases "aok B r n a k" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok A r n a k" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem apair_still: !g k kd l t u n a r s A B z c p h nf vf. apair k kd l t u n a r s A B z c p g nf vf = Mach r z c p g nf vf ==>
  apair k kd l t u n a r s A B z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [apair_def]; unfold [apair_def]; cases "l = 0"
  { cases "aok B r n a (2 * k)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok A r n a (2 * k)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem mach_if: !b (x:mach) y s. (if b then x else y) = s <=> (b /\ x = s) \/ (~b /\ y = s)
proof intro; cases "b:bool" >> simp qed

theorem vgo_still: !v g A r z c p h nf vf. vgo v A r z c p g nf vf = Mach r z c p g nf vf ==>
  vgo v A r z c p h nf vf = Mach r z c p h nf vf
proof
  apply vinstr_induct
  { intro; note o onward "p"; unfold_at h1 [vgo_def]; unfold [vgo_def]
    cases "!i. i < x0 ==> (A:num -> bool) (WADD (WADD (r x2) (r x3)) i)"
    { simp_at h1 [h2, mach_Mach_inj]; arith } { simp [h2] } }
  repeat { { intro; note o onward "p"; simp_at h1 [vgo_def, mach_Mach_inj]; arith } | { intro; note o onward "p"; unfold_at h1 [vgo_def]; unfold [vgo_def]; cases "(r:num -> num) 32 = 0" { simp_at h1 [h2, mach_Mach_inj]; arith } { simp [h2] } } }
qed

theorem ago_still: !x g A B r z c p h nf vf. ago x A B r z c p g nf vf = Mach r z c p g nf vf ==>
  ago x A B r z c p h nf vf = Mach r z c p h nf vf
proof
  apply ainstr_induct
  { intro; have e "ago (Movw x0 x1 x2 x3 x4) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Movw x0 x1 x2 x3 x4) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (AddI x0 x1 x2 x3 x4 x5) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (AddI x0 x1 x2 x3 x4 x5) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (LogI x0 x1 x2 x3 x4 x5 x6) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (LogI x0 x1 x2 x3 x4 x5 x6) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Bfm x0 x1 x2 x3 x4 x5) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Bfm x0 x1 x2 x3 x4 x5) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Extr x0 x1 x2 x3 x4) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Extr x0 x1 x2 x3 x4) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Pcrel x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Pcrel x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (LogR x0 x1 x2 x3 x4 x5 x6 x7) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (LogR x0 x1 x2 x3 x4 x5 x6 x7) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (AddR x0 x1 x2 x3 x4 x5 x6 x7) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (AddR x0 x1 x2 x3 x4 x5 x6 x7) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (AddX x0 x1 x2 x3 x4 x5 x6 x7) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (AddX x0 x1 x2 x3 x4 x5 x6 x7) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Adc x0 x1 x2 x3 x4 x5) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Adc x0 x1 x2 x3 x4 x5) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Ccmp x0 x1 x2 x3 x4 x5 x6) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Ccmp x0 x1 x2 x3 x4 x5 x6) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Csel x0 x1 x2 x3 x4 x5 x6) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Csel x0 x1 x2 x3 x4 x5 x6) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Dp1 x0 x1 x2 x3) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Dp1 x0 x1 x2 x3) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Dp2 x0 x1 x2 x3 x4) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Dp2 x0 x1 x2 x3 x4) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Dp3 x0 x1 x2 x3 x4 x5 x6) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Dp3 x0 x1 x2 x3 x4 x5 x6) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Bcond x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Bcond x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Bl x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Bl x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Breg x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Breg x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Cbr x0 x1 x2 x3) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Cbr x0 x1 x2 x3) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "ago (Tbr x0 x1 x2 x3) A B r z c p h nf vf = Mach r z c p h nf vf <=> ago (Tbr x0 x1 x2 x3) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [ago_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; unfold_at h1 [ago_def]; rewrite [ago_def]; apply amem_still "g"; assumption }
  { intro; unfold_at h1 [ago_def]; rewrite [ago_def]; apply amem_still "g"; assumption }
  { intro; unfold_at h1 [ago_def]; rewrite [ago_def]; apply amem_still "g"; assumption }
  { intro; unfold_at h1 [ago_def]; rewrite [ago_def]; apply apair_still "g"; assumption }
qed

theorem wmem_still: !x l k t n a r A B z c p h nf vf. wmem l k t n a A B r z c p x nf vf = Mach r z c p x nf vf ==>
  wmem l k t n a A B r z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [wmem_def, wload_def, wstore_def]; unfold [wmem_def, wload_def, wstore_def]; cases "l = 1"
  { cases "aok A r n a k" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok B r n a k" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem wpair_still: !x l k t u n a r A B z c p h nf vf. wpair l k t u n a A B r z c p x nf vf = Mach r z c p x nf vf ==>
  wpair l k t u n a A B r z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [wpair_def]; unfold [wpair_def]; cases "l = 1"
  { cases "aok A r n a (2 * k)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok B r n a (2 * k)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem wmoved_still: !x l k t lane n a v r A B z c p h nf vf. wmoved l k t lane n a v A B r z c p x nf vf = Mach r z c p x nf vf ==>
  wmoved l k t lane n a v A B r z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [wmoved_def]; unfold [wmoved_def]; cases "l = 1"
  { cases "aok A r n a k" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok B r n a k" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem wmore_still: !x l b g k y t n a v r A B z c p h nf vf. wmore l b g k y t n a v A B r z c p x nf vf = Mach r z c p x nf vf ==>
  wmore l b g k y t n a v A B r z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [wmore_def]; unfold [wmore_def]; cases "l = 1"
  { cases "aok A r n a (y * g)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok B r n a (y * g)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem wpaired_still: !x l k t u n a v r A B z c p h nf vf. wpaired l k t u n a v A B r z c p x nf vf = Mach r z c p x nf vf ==>
  wpaired l k t u n a v A B r z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [wpaired_def]; unfold [wpaired_def]; cases "l = 1"
  { cases "aok A r n a (2 * k)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok B r n a (2 * k)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem wmany_still: !x l g k t n a r A B z c p h nf vf. wmany l g k t n a A B r z c p x nf vf = Mach r z c p x nf vf ==>
  wmany l g k t n a A B r z c p h nf vf = Mach r z c p h nf vf
proof
  intro; note o onward "p"; unfold_at h1 [wmany_def]; unfold [wmany_def]; cases "l = 1"
  { cases "aok A r n a (16 * g)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
  { cases "aok B r n a (16 * g)" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp } }
qed

theorem wgo_still: !v g A B r z c p h nf vf. wgo v A B r z c p g nf vf = Mach r z c p g nf vf ==>
  wgo v A B r z c p h nf vf = Mach r z c p h nf vf
proof
  apply winstr_induct
  repeat { { intro; unfold_at h1 [wgo_def]; rewrite [wgo_def]; { apply wmem_still "g"; assumption } } | { intro; unfold_at h1 [wgo_def]; rewrite [wgo_def]; apply wpair_still "g"; assumption } | { intro; unfold_at h1 [wgo_def]; rewrite [wgo_def]; apply wmany_still "g"; assumption } | { intro; unfold_at h1 [wgo_def]; rewrite [wgo_def]; apply wmoved_still "g"; assumption } | { intro; unfold_at h1 [wgo_def]; rewrite [wgo_def]; apply wmore_still "g"; assumption } | { intro; unfold_at h1 [wgo_def]; rewrite [wgo_def]; apply wpaired_still "g"; assumption } |
    { intro; note o onward "p"; simp_at h1 [wgo_def, wset_def, mach_Mach_inj]; arith } |
    { intro; note o onward "p"; unfold_at h1 [wgo_def]; unfold [wgo_def]; cases "(r:num -> num) 32 = 0" { simp_at h1 [h2, wset_def, mach_Mach_inj]; arith } { simp [h2] } } }
qed

theorem go_still: !i g A B r z c p h nf vf. go i A B r z c p g nf vf = Mach r z c p g nf vf ==>
  go i A B r z c p h nf vf = Mach r z c p h nf vf
proof
  apply instr_induct
  { intro; have e "go (Movz x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Movz x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Mov x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Mov x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Add x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Add x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Lsr8 x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Lsr8 x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Cmp x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Cmp x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (CsetEq x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (CsetEq x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (CsetLo x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (CsetLo x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; note o onward "p"; cases "(A:num -> bool) (WADD (r x1) (r x2))" { simp_at h1 [h2, mach_Mach_inj]; arith } { simp [h2] } }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; note o onward "p"; cases "(B:num -> bool) (WADD (r x1) (r x2))" { simp_at h1 [h2, mach_Mach_inj]; arith } { simp [h2] } }
  { intro; have e "go (Cbz x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Cbz x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Branch x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Branch x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go Ret A B r z c p h nf vf = Mach r z c p h nf vf <=> go Ret A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go Undefined A B r z c p h nf vf = Mach r z c p h nf vf <=> go Undefined A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Addi x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Addi x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Subi x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Subi x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Bne x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Bne x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Blo x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Blo x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; apply vgo_still "x0" "g"; assumption }
  { intro; have e "go (Mul x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Mul x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Subsp x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Subsp x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Addsp x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Addsp x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; note o onward "p"; cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (B:num -> bool) (r 31 + x1 + j))" { simp_at h1 [h2, h3, h4, mach_Mach_inj]; arith } { simp [h2] } }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; note o onward "p"; cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (A:num -> bool) (r 31 + x1 + j))" { simp_at h1 [h2, h3, h4, mach_Mach_inj]; arith } { simp [h2] } }
  { intro; have e "go (Adr x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Adr x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Blr x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Blr x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Sub x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Sub x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Udiv x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Udiv x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Andx x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Andx x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Orr x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Orr x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Eor x0 x1 x2) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Eor x0 x1 x2) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; have e "go (Spadd x0 x1) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Spadd x0 x1) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; note o onward "p"; cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (A:num -> bool) (r x1 + 8 * r x2 + j))" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp [h2] } }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; note o onward "p"; cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (B:num -> bool) (r x1 + 8 * r x2 + j))" { simp_at h1 [h2, h3, mach_Mach_inj]; arith } { simp [h2] } }
  { intro; have e "go (Bhs x0) A B r z c p h nf vf = Mach r z c p h nf vf <=> go (Bhs x0) A B r z c p g nf vf = Mach r z c p g nf vf" { simp [go_def, mach_Mach_inj, mach_if, aadd_def, alogic_def] }; rewrite [e]; assumption }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; apply ago_still "x0" "g"; assumption }
  { intro; unfold_at h1 [go_def]; rewrite [go_def]; apply wgo_still "x0" "g"; assumption }
qed
