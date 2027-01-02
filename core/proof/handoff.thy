theorem handoff_step: !R W s t. runs R W s t ==> !u. dstep t R W = u ==> runs R W s u
proof
  apply runs_induct
  { intro; apply runs_rule2; rewrite [h1]; apply runs_rule1 }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem handoff_move: !R W u z c pc h nf vf off target dst src v.
  fetch h pc = Branch off ==> WADD pc off = target ==>
  fetch h target = Mov dst src ==> target + 4 < WORD ==> u src = v ==>
  dstep (Mach u z c pc h nf vf) R W = Mach u z c target h nf vf /\
  dstep (Mach u z c target h nf vf) R W = Mach (UPDATE u dst v) z c (target + 4) h nf vf
proof
  intro
  have next "WADD target 4 = target + 4" { apply wadd_small >> arith }
  rewrite [dstep_def, h1, h3, go_def, h2, h5, next]; simp
qed

theorem handoff_spill: !R W u z c pc h nf vf dst off sp v.
  fetch h pc = Strx dst off ==> pc + 4 < WORD ==>
  u 31 = sp ==> MOD sp 16 = 0 ==> sp + off + 8 < WORD ==>
  permits W (sp + off) 8 ==> u dst = v ==> v < WORD ==>
  dstep (Mach u z c pc h nf vf) R W =
    Mach u z c (pc + 4) (store 8 h (sp + off) v) nf vf /\
  load 8 (store 8 h (sp + off) v) (sp + off) = v /\
  framed (byte_in (sp + off) 8) h (store 8 h (sp + off) v)
proof
  intro; split
  { have next "WADD pc 4 = pc + 4" { apply wadd_small >> arith }
    unfold_at h6 [permits_def]
    rewrite [dstep_def, h1, go_def, h3, h4, h5, h6, h7, next]; simp }
  split
  { apply packed_roundtrip; rewrite [octet_limit_word]; assumption }
  apply frame_packed { intro; unfold [byte_in_def]; split >> assumption } { apply frame_empty }
qed
