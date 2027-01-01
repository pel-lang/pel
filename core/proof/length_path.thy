define bounded_path lo hi R W h s t =
  reaches (within lo hi (fetch h)) R W s t /\ runs R W s t;

theorem path_append: !u lo hi R W h s t.
  bounded_path lo hi R W h s u ==> bounded_path lo hi R W h u t ==>
  bounded_path lo hi R W h s t
proof
  have compose "!A B x y. runs A B x y ==> !v. runs A B y v ==> runs A B x v"
  { apply runs_induct
    { intro; assumption }
    { intro; apply runs_rule2; apply h1; assumption } }
  intro; unfold_at h1 [bounded_path_def]; unfold_at h2 [bounded_path_def]
  unfold [bounded_path_def]; split
  { apply reaches_trans "within lo hi (fetch h)" "R" "W" "s" "u" >> assumption }
  { apply compose "R" "W" "s" "u" >> assumption }
qed

theorem path_step: !op lo hi p R W (r:num -> num) z c (h:num -> num) nf vf t.
  fetch h p = op ==> lo <= p ==> p + 4 <= hi ==>
  go op R W r z c p h nf vf = t ==>
  bounded_path lo hi R W h (Mach r z c p h nf vf) t
proof
  intro
  have at "within lo hi (fetch h) p = op"
  { have inside "lo <= p /\ p + 4 <= hi" { split >> assumption }
    unfold [within_def]; simp [inside, h1] }
  unfold [bounded_path_def]; split
  { apply reaches_rule2; rewrite [step_def, at, h4]; apply reaches_rule1 }
  { apply runs_rule2; rewrite [dstep_def, h1, h4]; apply runs_rule1 }
qed

theorem length_path: !lo hi p k off R W (r:num -> num) z c (h:num -> num) nf vf.
  fetch h p = Ext (AddI 1 1 1 31 1 k) ==> fetch h (p + 4) = Bne off ==>
  lo <= p ==> p + 8 <= hi ==> p + 4 + off <= hi ==> hi < WORD ==>
  r 1 < WORD ==> k < 4096 ==>
  ?y g n o. bounded_path lo hi R W h (Mach r z c p h nf vf)
    (Mach r y g (if r 1 = k then p + 8 else p + 4 + off) h n o)
proof
  intro
  have next "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have fall "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have taken "WADD (p + 4) off = p + 4 + off" { apply wadd_small >> arith }
  obtain "?g n o. bounded_path lo hi R W h (Mach r z c p h nf vf) (Mach r (r 1 = k) g (p + 4) h n o)"
  { have flags "(MOD (asum 1 1 (MOD (r 1) (alim 1)) k T) (alim 1) = 0 <=> r 1 = k) /\ (alim 1 <= asum 1 1 (MOD (r 1) (alim 1)) k T <=> k <= r 1)"
    { apply compare_word >> assumption }
    cases flags
    exists "k <= r 1" "aneg 1 (MOD (asum 1 1 (MOD (r 1) (alim 1)) k T) (alim 1))"
    exists "aov 1 1 (MOD (r 1) (alim 1)) k T"
    apply path_step "Ext (AddI 1 1 1 31 1 k)" { assumption } { assumption } { arith }
    simp [go_def, ago_def, aadd_def, aput_def, agetsp_def, next] }
  exists "r 1 = k" "g" "n" "o"
  apply path_append "Mach r (r 1 = k) g (p + 4) h n o" { assumption }
  apply path_step "Bne off" { assumption } { arith } { arith }
  rewrite [go_def, fall, taken]
qed

theorem return_path: !lo hi p R W (r:num -> num) z c (h:num -> num) nf vf.
  fetch h p = Ret ==> lo <= p ==> p + 4 <= hi ==>
  bounded_path lo hi R W h (Mach r z c p h nf vf) (Mach r z c (r 30) h nf vf)
proof
  intro; apply path_step "Ret" { assumption } { assumption } { assumption }
  rewrite [go_def]
qed

theorem constant_path: !lo hi p k R W (r:num -> num) z c (h:num -> num) nf vf.
  fetch h p = Movz 0 k ==> lo <= p ==> p + 4 <= hi ==> hi < WORD ==> k < 65536 ==>
  bounded_path lo hi R W h (Mach r z c p h nf vf)
    (Mach (UPDATE r 0 k) z c (p + 4) h nf vf)
proof
  intro; have next "WADD p 4 = p + 4" { apply wadd_small >> arith }
  apply path_step "Movz 0 k" { assumption } { assumption } { assumption }
  rewrite [go_def, next]
qed
