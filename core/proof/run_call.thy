theorem within_confined: !f R W s t. reaches f R W s t ==>
  !h lo hi. f = within lo hi (fetch h) ==> untouched W lo hi ==>
    (!q. ~W q ==> memory s q = h q) ==>
    confined lo hi R W s t
proof
  apply reaches_induct
  { intro; apply confined_rule1 }
  { intro; use mach_cases "s"
    have old "!q. ~W q ==> memory s q = h q" { assumption }
    unfold_at old [h5, memory_def]
    have rest "confined lo hi R W (step s f R W) t"
    { apply h1 "h" "lo" "hi" { assumption } { assumption }
      intro1; intro1
      note a go_memory "f x3" "R" "W" "x0" "x1" "x2" "x3" "x4" "q" "x5" "x6"
      note b h6 "q"
      rewrite [h5, step_def, a, b] }
    have fixed "f x3 = Undefined \/ fetch x4 x3 = f x3"
    { rewrite [h2]; apply fetch_fixed "W" "lo" "hi" "h" "x3" "x4" >> assumption }
    cases fixed
    { have e "step s f R W = s" { rewrite [h5, step_def, h7, go_def] }
      unfold_at rest [e]; assumption }
    cases "lo <= x3 /\ x3 + 4 <= hi"
    { apply confined_rule2 { rewrite [h5, place_of_def]; arith } { rewrite [h5, place_of_def]; arith }
      have e "dstep s R W = step s f R W" { rewrite [h5, dstep_def, step_def, h7] }
      rewrite [e]; assumption }
    { have bad "f x3 = Undefined" { simp [h2, within_def] }
      have e "step s f R W = s" { rewrite [h5, step_def, bad, go_def] }
      unfold_at rest [e]; assumption } }
qed

theorem run_call_memory: !R W s t. runs R W s t ==> !q. ~W q ==> memory t q = memory s q
proof
  apply runs_induct
  { intro; simp }
  { intro; use mach_cases "s"
    have rest "memory t q = memory (dstep s R W) q" { apply h1; assumption }
    have same "memory (go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6) q = x4 q" { apply go_memory; assumption }
    rewrite [rest, h3, dstep_def, same, memory_def] }
qed

theorem run_call_result: !t r link h law.
  promises 16 law (UPDATE r 30 link) h t ==>
  ?u z c m nf vf. t = Mach u z c link m nf vf /\ call_kept r u /\ law (UPDATE r 30 link) h (u 0) m
proof
  apply mach_induct
  intro; unfold_at h1 [promises_def, observed_def]
  have back "x3 = link" { simp_at h1 [UPDATE_def]; assumption }
  exists "x0" "x1" "x2" "x4" "x5" "x6"
  split { rewrite [back] }
  split
  { unfold [call_kept_def]; intro
    have equal "x0 i = UPDATE r 30 link i" { apply h4 >> assumption }
    rewrite [equal]; simp [UPDATE_def] }
  { rewrite [h2, h3]; assumption }
qed

theorem run_call: !image admit law pc delta target R W r z c h nf vf post.
  fetch h pc = Ext (Bl delta) ==> pc + 4 < WORD ==> WADD pc delta = target ==>
  aligned target ==> loaded image h target ==> target + extent image < WORD ==>
  untouched W target (target + extent image) ==>
  (pc + 4 < target \/ target + extent image <= pc + 4) ==>
  conforms admit (\r h t. promises 16 law r h t) image ==>
  admit R W (UPDATE r 30 (pc + 4)) h ==>
  (!u z1 c1 m nf1 vf1. call_kept r u ==> (!q. ~W q ==> m q = h q) ==>
    law (UPDATE r 30 (pc + 4)) h (u 0) m ==>
    post u z1 c1 m nf1 vf1) ==>
  called image target pc R W r z c h nf vf post
proof
  intro
  have next "WADD pc 4 = pc + 4" { apply wadd_small >> arith }
  have link "UPDATE r 30 (pc + 4) 30 = pc + 4" { simp [UPDATE_def] }
  have apart "UPDATE r 30 (pc + 4) 30 < target \/ target + extent image <= UPDATE r 30 (pc + 4) 30"
  { rewrite [link]; assumption }
  unfold_at h9 [conforms_def]
  use h9 "R" "W" "UPDATE r 30 (pc + 4)" "z" "c" "target" "h" "nf" "vf"
  use run_call_result "t" "r" "pc + 4" "h" "law"
  have fixed "!q. ~W q ==> m q = h q"
  { have same "!q. ~W q ==> memory t q = memory (Mach (UPDATE r 30 (pc + 4)) z c target h nf vf) q"
    { apply run_call_memory "R" "W"; assumption }
    unfold_at same [h15, memory_def]; assumption }
  have path "confined target (target + extent image) R W (Mach (UPDATE r 30 (pc + 4)) z c target h nf vf) t"
  { note bounded within_confined "within target (target + extent image) (fetch h)" "R" "W" "Mach (UPDATE r 30 (pc + 4)) z c target h nf vf" "t"
    apply bounded "h" { simp } { assumption } { simp [memory_def] } }
  unfold [called_def]; conjs
  { exists "delta"; split >> assumption }
  { assumption }
  { assumption }
  { rewrite [dstep_def, h1, go_def, ago_def, next, h3] }
  exists "u" "z'" "c'" "m" "nf'" "vf'"
  unfold_at path [h15]; conjs >> { assumption | { apply h11 >> assumption } }
qed

theorem run_reload: !image h p W m.
  loaded image h p ==> untouched W p (p + extent image) ==>
  (!q. ~W q ==> m q = h q) ==> loaded image m p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  intro; unfold_at h2 [loaded_def]; unfold_at h3 [untouched_def, extent_def]
  unfold [loaded_def]; split
  { have same "m p = h p" { apply h4; apply h3 >> arith }
    rewrite [same]; assumption }
  apply h1 "h" "p + 1" "W" "m"
    { assumption }
    { unfold [untouched_def]; intro; apply h3 "q" >> { arith | assumption } }
    { assumption }
qed
