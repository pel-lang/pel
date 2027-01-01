define same_on (U:num -> bool) s t =
  ?r z c p h g nf vf. s = Mach r z c p h nf vf /\ t = Mach r z c p g nf vf /\ (!q. U q ==> g q = h q);

theorem twin_mach: !U r z c p h g nf vf. (!q. U q ==> g q = h q) ==> same_on U (Mach r z c p h nf vf) (Mach r z c p g nf vf)
proof
  intro; unfold [same_on_def]; exists "r"; exists "z"; exists "c"; exists "p"; exists "h"; exists "g"; exists "nf"; exists "vf"
  split { simp }; split { simp }; assumption
qed

theorem twin_if: !U (b:bool) s0 t0 s1 t1. (b ==> same_on U s0 t0) ==> (~b ==> same_on U s1 t1) ==> same_on U (if b then s0 else s1) (if b then t0 else t1)
proof
  intro; cases "b:bool"
  { simp; apply h1; assumption }
  { simp; apply h2; assumption }
qed

theorem twin_update: !(U:num -> bool) (h:num -> num) (g:num -> num) a (v:num). (!q. U q ==> g q = h q) ==> !q. U q ==> UPDATE g a v q = UPDATE h a v q
proof
  intro; unfold [UPDATE_def]; cases "q = (a:num)" { simp } { simp; apply h1; assumption }
qed

theorem twin_store: !n (U:num -> bool) (h:num -> num) (g:num -> num) a v. (!q. U q ==> g q = h q) ==> !q. U q ==> store n g a v q = store n h a v q
proof
  apply num_induct
  { intro; simp [store_def]; apply h1; assumption }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    rewrite [store_def]
    apply h1; apply twin_update; assumption }
qed

theorem twin_load: !n (R:num -> bool) (U:num -> bool) (h:num -> num) (g:num -> num) a.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> (!j. j < n ==> R (a + j)) ==> load n g a = load n h a
proof
  intro; apply load_same; intro
  have there "R (a + DIFF j a)" { apply h3; note d diff_spec "j" "a"; arith }
  have e "a + DIFF j a = j" { note d diff_spec "j" "a"; arith }
  unfold_at there [e]; apply h2; apply h1; assumption
qed

theorem twin_bytes: !k (R:num -> bool) (U:num -> bool) (h:num -> num) (g:num -> num) a.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> (!j. j < k ==> R (a + j)) ==> (\i. if i < k then g (a + i) else 0) = (\i. if i < k then h (a + i) else 0)
proof
  intro; ext; cases "x < (k:num)" { simp; apply h2; apply h1; apply h3; assumption } { simp }
qed

theorem vgo_alike: !v (R:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (vgo v R r z c p h nf vf) (vgo v R r z c p g nf vf)
proof
  apply vinstr_induct >> { intro; rewrite [vgo_def]; { apply twin_mach; assumption } | { apply twin_if >> { intro; apply twin_mach; assumption } } | { apply twin_if
    { intro
      have same "(\i. if i < x0 then g (WADD (WADD (r x2) (r x3)) i) else 0) = (\i. if i < x0 then h (WADD (WADD (r x2) (r x3)) i) else 0)"
      { ext; cases "x < (x0:num)" { simp; apply h2; apply h1; apply h3; assumption } { simp } }
      rewrite [same]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } } }
qed

theorem amem_alike: !k kd t n a r s (R:num -> bool) (W:num -> bool) (U:num -> bool) z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (amem k kd t n a r s R W z c p h nf vf) (amem k kd t n a r s R W z c p g nf vf)
proof
  intro; unfold [amem_def]; apply twin_if
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; unfold_at h4 [aok_def]
      have same "load k g a = load k h a" { apply twin_load "k" "R" "U" >> assumption }
      rewrite [same]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem apair_alike: !k kd l t u n a r s (R:num -> bool) (W:num -> bool) (U:num -> bool) z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (apair k kd l t u n a r s R W z c p h nf vf) (apair k kd l t u n a r s R W z c p g nf vf)
proof
  intro; unfold [apair_def]; apply twin_if
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; unfold_at h4 [aok_def]
      have all "!j. j < 2 * k ==> (R:num -> bool) (a + j)" { assumption }
      have same "load k g a = load k h a" { apply twin_load "k" "R" "U" { assumption } { assumption } { intro; apply all; arith } }
      have next "load k g (a + k) = load k h (a + k)" { apply twin_load "k" "R" "U" { assumption } { assumption } { intro; have e "a + k + j = a + (k + j)" { arith }; rewrite [e]; apply all; arith } }
      rewrite [same, next]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem aadd_alike: !sf op s sp d x y ci r z c p (U:num -> bool) (h:num -> num) (g:num -> num) nf vf.
  (!q. U q ==> g q = h q) ==> same_on U (aadd sf op s sp d x y ci r z c p h nf vf) (aadd sf op s sp d x y ci r z c p g nf vf)
proof intro; unfold [aadd_def]; apply twin_if >> { intro; apply twin_mach; assumption } qed

theorem alogic_alike: !sf opc sp d x y r z c p (U:num -> bool) (h:num -> num) (g:num -> num) nf vf.
  (!q. U q ==> g q = h q) ==> same_on U (alogic sf opc sp d x y r z c p h nf vf) (alogic sf opc sp d x y r z c p g nf vf)
proof intro; unfold [alogic_def]; apply twin_if >> { intro; apply twin_mach; assumption } qed

theorem ago_alike: !x (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (ago x R W r z c p h nf vf) (ago x R W r z c p g nf vf)
proof
  apply ainstr_induct >> { intro; rewrite [ago_def]; { apply twin_mach; assumption } | { apply aadd_alike; assumption } | { apply alogic_alike; assumption }
    | { apply amem_alike >> assumption } | { apply apair_alike >> assumption } | { apply twin_if >> { intro; apply twin_mach; assumption } } }
qed

theorem wmem_alike: !l k t n a (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (wmem l k t n a R W r z c p h nf vf) (wmem l k t n a R W r z c p g nf vf)
proof
  intro; unfold [wmem_def, wload_def, wstore_def]; apply twin_if
  { intro; apply twin_if
    { intro; unfold_at h4 [aok_def]
      have same "(\i. if i < k then g (a + i) else 0) = (\i. if i < k then h (a + i) else 0)" { apply twin_bytes "k" "R" "U" >> assumption }
      rewrite [same]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem wpair_alike: !l k t u n a (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (wpair l k t u n a R W r z c p h nf vf) (wpair l k t u n a R W r z c p g nf vf)
proof
  intro; unfold [wpair_def]; apply twin_if
  { intro; apply twin_if
    { intro; unfold_at h4 [aok_def]
      have all "!j. j < 2 * k ==> (R:num -> bool) (a + j)" { assumption }
      have same "(\i. if i < k then g (a + i) else 0) = (\i. if i < k then h (a + i) else 0)" { apply twin_bytes "k" "R" "U" { assumption } { assumption } { intro; apply all; arith } }
      have next "(\i. if i < k then g (a + (k + i)) else 0) = (\i. if i < k then h (a + (k + i)) else 0)"
      { ext; cases "x < (k:num)" { simp; apply h2; apply h1; apply all; arith } { simp } }
      rewrite [same, next]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem wmoved_alike: !l k t lane n a v (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (wmoved l k t lane n a v R W r z c p h nf vf) (wmoved l k t lane n a v R W r z c p g nf vf)
proof
  intro; unfold [wmoved_def]; apply twin_if
  { intro; apply twin_if
    { intro; unfold_at h4 [aok_def]
      have same "(\i. if i < k then g (a + i) else 0) = (\i. if i < k then h (a + i) else 0)" { apply twin_bytes "k" "R" "U" >> assumption }
      rewrite [same]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem wmore_alike: !l b g k y t n a v (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (m:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> m q = h q) ==> same_on U (wmore l b g k y t n a v R W r z c p h nf vf) (wmore l b g k y t n a v R W r z c p m nf vf)
proof
  intro; unfold [wmore_def]; apply twin_if
  { intro; apply twin_if
    { intro; unfold_at h4 [aok_def]
      have same "(\i. if i < y * g then m (a + i) else 0) = (\i. if i < y * g then h (a + i) else 0)" { apply twin_bytes "y * g" "R" "U" >> assumption }
      rewrite [same]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem wpaired_alike: !l k t u n a v (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (wpaired l k t u n a v R W r z c p h nf vf) (wpaired l k t u n a v R W r z c p g nf vf)
proof
  intro; unfold [wpaired_def]; apply twin_if
  { intro; apply twin_if
    { intro; unfold_at h4 [aok_def]
      have all "!j. j < 2 * k ==> (R:num -> bool) (a + j)" { assumption }
      have same "(\i. if i < k then g (a + i) else 0) = (\i. if i < k then h (a + i) else 0)" { apply twin_bytes "k" "R" "U" { assumption } { assumption } { intro; apply all; arith } }
      have next "(\i. if i < k then g (a + (k + i)) else 0) = (\i. if i < k then h (a + (k + i)) else 0)"
      { ext; cases "x < (k:num)" { simp; apply h2; apply h1; apply all; arith } { simp } }
      rewrite [same, next]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem pick_inside: !k g i j. (k = 1 \/ k = 2 \/ k = 4 \/ k = 8) ==> (g = 2 \/ g = 3 \/ g = 4) ==> i < 16 ==> j < g ==> (DIV i k * g + j) * k + MOD i k < 16 * g
proof
  intro
  have pos "0 < k" { cases h1 >> { rewrite [h1]; simp } | arith }
  note d div_mod "i" "k"
  cases h1 >> { cases h2 >> { simp_at d [h1]; simp [h1, h2]; arith } }
qed

theorem pick_alike: !k g a (R:num -> bool) (U:num -> bool) (h:num -> num) (m:num -> num) (r:num -> num) t j.
  (k = 1 \/ k = 2 \/ k = 4 \/ k = 8) ==> (g = 2 \/ g = 3 \/ g = 4) ==> j < g ==>
  (!q. R q ==> U q) ==> (!q. U q ==> m q = h q) ==> (!i. i < 16 * g ==> R (a + i)) ==>
  setv r t (wpick g k m a j) = setv r t (wpick g k h a j)
proof
  intro; apply setv_same; intro; unfold [wpick_def]
  apply h5; apply h4; apply h6; apply pick_inside >> assumption
qed

theorem wfill_alike: !k g t a (R:num -> bool) (U:num -> bool) (h:num -> num) (m:num -> num) (r:num -> num).
  (k = 1 \/ k = 2 \/ k = 4 \/ k = 8) ==> (g = 2 \/ g = 3 \/ g = 4) ==>
  (!q. R q ==> U q) ==> (!q. U q ==> m q = h q) ==> (!i. i < 16 * g ==> R (a + i)) ==>
  wfill g k t a m r = wfill g k t a h r
proof
  intro
  have one "!s d j. j < g ==> setv s d (wpick g k m a j) = setv s d (wpick g k h a j)"
  { intro; apply pick_alike "k" "g" "a" "R" "U" >> assumption }
  unfold [wfill_def]; cases h2
  { have e "g = 2" { assumption }; have s0 "!s d. setv s d (wpick g k m a 0) = setv s d (wpick g k h a 0)" { intro; apply one; arith }; have s1 "!s d. setv s d (wpick g k m a 1) = setv s d (wpick g k h a 1)" { intro; apply one; arith }
    rewrite [s0, s1]; simp [e] }
  { have e "g = 3" { assumption }; have s0 "!s d. setv s d (wpick g k m a 0) = setv s d (wpick g k h a 0)" { intro; apply one; arith }; have s1 "!s d. setv s d (wpick g k m a 1) = setv s d (wpick g k h a 1)" { intro; apply one; arith }; have s2 "!s d. setv s d (wpick g k m a 2) = setv s d (wpick g k h a 2)" { intro; apply one; arith }
    rewrite [s0, s1, s2]; simp [e] }
  { have e "g = 4" { assumption }; have s0 "!s d. setv s d (wpick g k m a 0) = setv s d (wpick g k h a 0)" { intro; apply one; arith }; have s1 "!s d. setv s d (wpick g k m a 1) = setv s d (wpick g k h a 1)" { intro; apply one; arith }; have s2 "!s d. setv s d (wpick g k m a 2) = setv s d (wpick g k h a 2)" { intro; apply one; arith }; have s3 "!s d. setv s d (wpick g k m a 3) = setv s d (wpick g k h a 3)" { intro; apply one; arith }
    rewrite [s0, s1, s2, s3]; simp [e] }
qed

theorem wmany_alike: !l g k t n a (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (m:num -> num) nf vf.
  (k = 1 \/ k = 2 \/ k = 4 \/ k = 8) ==> (g = 2 \/ g = 3 \/ g = 4) ==>
  (!q. R q ==> U q) ==> (!q. U q ==> m q = h q) ==> same_on U (wmany l g k t n a R W r z c p h nf vf) (wmany l g k t n a R W r z c p m nf vf)
proof
  intro; unfold [wmany_def]; apply twin_if
  { intro; apply twin_if
    { intro; unfold_at h6 [aok_def]
      have same "wfill g k t a m r = wfill g k t a h r" { apply wfill_alike "k" "g" "t" "a" "R" "U" >> assumption }
      rewrite [same]; apply twin_mach; assumption }
    { intro; apply twin_mach; assumption } }
  { intro; apply twin_if
    { intro; apply twin_mach; apply twin_store; assumption }
    { intro; apply twin_mach; assumption } }
qed

theorem width_four: !e. wbyte (MOD e 4) = 1 \/ wbyte (MOD e 4) = 2 \/ wbyte (MOD e 4) = 4 \/ wbyte (MOD e 4) = 8
proof
  intro; have pos "0 < 4" { simp }; note d div_mod "e" "4"
  have few "MOD e 4 = 0 \/ MOD e 4 = 1 \/ MOD e 4 = 2 \/ MOD e 4 = 3" { arith }
  cases few >> { simp [h1, wbyte_def, pow2_num] }
qed

theorem count_four: !o. wregs o = 2 \/ wregs o = 3 \/ wregs o = 4
proof intro; unfold [wregs_def]; cases "o = 8" { simp } { cases "o = 4" { simp } { simp } } qed

theorem wgo_alike: !x (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (wgo x R W r z c p h nf vf) (wgo x R W r z c p g nf vf)
proof
  apply winstr_induct >> { intro; rewrite [wgo_def]; { apply wmem_alike >> assumption } | { apply wpair_alike >> assumption } | { apply wmoved_alike >> assumption } | { apply wmore_alike >> assumption } | { apply wpaired_alike >> assumption }
    | { apply wmany_alike >> { apply width_four | apply count_four | assumption } }
    | { unfold [wset_def]; apply twin_mach; assumption } | { apply twin_mach; assumption }
    | { apply twin_if >> { intro; { apply twin_mach; assumption } | { unfold [wset_def]; apply twin_mach; assumption } } } }
qed

theorem go_alike: !x (R:num -> bool) (W:num -> bool) (U:num -> bool) r z c p (h:num -> num) (g:num -> num) nf vf.
  (!q. R q ==> U q) ==> (!q. U q ==> g q = h q) ==> same_on U (go x R W r z c p h nf vf) (go x R W r z c p g nf vf)
proof
  apply instr_induct >> { intro; rewrite [go_def]; { apply twin_mach; assumption } | { apply ago_alike >> assumption } | { apply wgo_alike >> assumption } | { apply vgo_alike >> assumption }
    | { apply twin_if >> { intro; { apply twin_mach; assumption } | { apply twin_mach; apply twin_update; assumption } | { apply twin_mach; apply twin_store; assumption } } }
    | { apply twin_if
        { intro
          have here "!a. (R:num -> bool) a ==> g a = h a" { intro; apply h2; apply h1; assumption }
          have same "g (WADD (r x1) (r x2)) = h (WADD (r x1) (r x2))" { apply here; assumption }
          rewrite [same]; apply twin_mach; assumption }
        { intro; apply twin_mach; assumption } }
    | { apply twin_if
        { intro
          have same "load 8 g (r 31 + x1) = load 8 h (r 31 + x1)" { apply twin_load "8" "R" "U" >> assumption }
          rewrite [same]; apply twin_mach; assumption }
        { intro; apply twin_mach; assumption } }
    | { apply twin_if
        { intro
          have same "load 8 g (r x1 + 8 * r x2) = load 8 h (r x1 + 8 * r x2)" { apply twin_load "8" "R" "U" >> assumption }
          rewrite [same]; apply twin_mach; assumption }
        { intro; apply twin_mach; assumption } } }
qed

theorem step_alike: !f (R:num -> bool) (W:num -> bool) (U:num -> bool) s t.
  (!q. R q ==> U q) ==> same_on U s t ==> same_on U (step s f R W) (step t f R W)
proof
  intro; unfold_at h2 [same_on_def]; cases h2; rewrite [h2, h3, step_def]; apply go_alike >> assumption
qed

define level_code (f:num -> instr) = !s (R:num -> bool) (W:num -> bool). stack_top (step s f R W) = stack_top s;

primrec vkeeps_sp:
  (!x0 x1 x2 x3. vkeeps_sp (Vldr x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2. vkeeps_sp (Vceq x0 x1 x2) <=> T) /\
  (!x0 x1 x2. vkeeps_sp (Vmin x0 x1 x2) <=> T) /\
  (!x0 x1. vkeeps_sp (Vminv x0 x1) <=> T) /\
  (!x0 x1. vkeeps_sp (Vmov x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. vkeeps_sp (Vfadd x0 x1 x2) <=> T) /\
  (!x0 x1 x2. vkeeps_sp (Vfmul x0 x1 x2) <=> T) /\
  (!x0 x1. vkeeps_sp (Vfmovd x0 x1) <=> T) /\
  (!x0 x1. vkeeps_sp (Vfmovx x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. vkeeps_sp (Vadd4 x0 x1 x2) <=> T) /\
  (!x0 x1 x2. vkeeps_sp (Veor x0 x1 x2) <=> T) /\
  (!x0 x1 x2. vkeeps_sp (Vshl4 x0 x1 x2) <=> T) /\
  (!x0 x1 x2. vkeeps_sp (Vsri4 x0 x1 x2) <=> T) /\
  (!x0 x1 x2 x3. vkeeps_sp (Vext x0 x1 x2 x3) <=> T) /\
  (!x0 x1. vkeeps_sp (Vinsh x0 x1) <=> T) /\
  (!x0 x1. vkeeps_sp (Vmovh x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. vkeeps_sp (Vand x0 x1 x2) <=> T) /\
  (!x0 x1 x2. vkeeps_sp (Vhi x0 x1 x2) <=> T) /\
  (!x0 x1. vkeeps_sp (Vshrn x0 x1) <=> T);

primrec akeeps_sp:
  (!x0 x1 x2 x3 x4. akeeps_sp (Movw x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4 x5. akeeps_sp (AddI x0 x1 x2 x3 x4 x5) <=> ~(x2 = 0 /\ x3 = 31)) /\
  (!x0 x1 x2 x3 x4 x5 x6. akeeps_sp (LogI x0 x1 x2 x3 x4 x5 x6) <=> (x1 = 3 \/ ~(x2 = 31))) /\
  (!x0 x1 x2 x3 x4 x5. akeeps_sp (Bfm x0 x1 x2 x3 x4 x5) <=> T) /\
  (!x0 x1 x2 x3 x4. akeeps_sp (Extr x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2. akeeps_sp (Pcrel x0 x1 x2) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6 x7. akeeps_sp (LogR x0 x1 x2 x3 x4 x5 x6 x7) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6 x7. akeeps_sp (AddR x0 x1 x2 x3 x4 x5 x6 x7) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6 x7. akeeps_sp (AddX x0 x1 x2 x3 x4 x5 x6 x7) <=> ~(x2 = 0 /\ x3 = 31)) /\
  (!x0 x1 x2 x3 x4 x5. akeeps_sp (Adc x0 x1 x2 x3 x4 x5) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6. akeeps_sp (Ccmp x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6. akeeps_sp (Csel x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1 x2 x3. akeeps_sp (Dp1 x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3 x4. akeeps_sp (Dp2 x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6. akeeps_sp (Dp3 x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1. akeeps_sp (Bcond x0 x1) <=> T) /\
  (!x0. akeeps_sp (Bl x0) <=> T) /\
  (!x0 x1. akeeps_sp (Breg x0 x1) <=> T) /\
  (!x0 x1 x2 x3. akeeps_sp (Cbr x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3. akeeps_sp (Tbr x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3 x4 x5. akeeps_sp (Ldst x0 x1 x2 x3 x4 x5) <=> (x4 = 0 \/ ~(x3 = 31))) /\
  (!x0 x1 x2 x3 x4 x5 x6. akeeps_sp (Ldsr x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1 x2 x3. akeeps_sp (Ldlit x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6. akeeps_sp (Ldp x0 x1 x2 x3 x4 x5 x6) <=> (x5 = 0 \/ ~(x4 = 31)));

primrec wkeeps_sp:
  (!x0 x1 x2 x3 x4 x5. wkeeps_sp (Wthree x0 x1 x2 x3 x4 x5) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wlogic x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6. wkeeps_sp (Wlong x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6. wkeeps_sp (Wpart x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6 x7. wkeeps_sp (Wpartl x0 x1 x2 x3 x4 x5 x6 x7) <=> T) /\
  (!x0 x1. wkeeps_sp (Wnot x0 x1) <=> T) /\
  (!x0 x1. wkeeps_sp (Wcnt x0 x1) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wrev x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wsign x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wpairs x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wcut x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wsum x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Wadds x0 x1 x2) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wmost x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wmix x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wtable x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wshift x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wtake x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wgrow x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Wcopy x0 x1 x2) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Wdup x0 x1 x2) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Wput x0 x1 x2) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wget x0 x1 x2 x3) <=> T) /\
  (!x0 x1. wkeeps_sp (Wfmovw x0 x1) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wtwo x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Wone x0 x1 x2) <=> T) /\
  (!x0 x1 x2 x3 x4 x5. wkeeps_sp (Wfuse x0 x1 x2 x3 x4 x5) <=> T) /\
  (!x0 x1. wkeeps_sp (Wtest x0 x1) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Wreal x0 x1 x2) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Wwhole x0 x1 x2) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wq x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Ws x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wqnear x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wsnear x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wqfar x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4 x5. wkeeps_sp (Wsfar x0 x1 x2 x3 x4 x5) <=> T) /\
  (!x0 x1 x2 x3 x4 x5. wkeeps_sp (Wtwin x0 x1 x2 x3 x4 x5) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wmany x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4. wkeeps_sp (Wconst x0 x1 x2 x3 x4) <=> T) /\
  (!x0 x1 x2 x3 x4 x5 x6. wkeeps_sp (Wlow x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1. wkeeps_sp (Whalves x0 x1) <=> T) /\
  (!x0 x1 x2 x3 x4 x5. wkeeps_sp (Wmove x0 x1 x2 x3 x4 x5) <=> ~(x4 = 31)) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wstlane x0 x1 x2 x3) <=> ~(x3 = 31)) /\
  (!x0 x1 x2 x3 x4 x5 x6. wkeeps_sp (Wtwins x0 x1 x2 x3 x4 x5 x6) <=> ~(x5 = 31)) /\
  (!x0 x1 x2 x3 x4 x5 x6 x7. wkeeps_sp (Wmore x0 x1 x2 x3 x4 x5 x6 x7) <=> ~(x7 = 31)) /\
  (!x0 x1 x2 x3 x4 x5 x6. wkeeps_sp (Wnarrow x0 x1 x2 x3 x4 x5 x6) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Waddp x0 x1 x2 x3) <=> T) /\
  (!x0 x1 x2. wkeeps_sp (Worr x0 x1 x2) <=> T) /\
  (!x0 x1 x2 x3. wkeeps_sp (Wushl x0 x1 x2 x3) <=> T);

primrec keeps_sp:
  (!x0 x1. keeps_sp (Movz x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1. keeps_sp (Mov x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Add x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1. keeps_sp (Lsr8 x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1. keeps_sp (Cmp x0 x1) <=> T) /\
  (!x0. keeps_sp (CsetEq x0) <=> ~(x0 = 31)) /\
  (!x0. keeps_sp (CsetLo x0) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Ldrb x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Strb x0 x1 x2) <=> T) /\
  (!x0 x1. keeps_sp (Cbz x0 x1) <=> T) /\
  (!x0. keeps_sp (Branch x0) <=> T) /\
  (keeps_sp (Ret) <=> T) /\
  (keeps_sp (Undefined) <=> T) /\
  (!x0 x1 x2. keeps_sp (Addi x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Subi x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0. keeps_sp (Bne x0) <=> T) /\
  (!x0. keeps_sp (Blo x0) <=> T) /\
  (!x0. keeps_sp (Vector x0) <=> vkeeps_sp x0) /\
  (!x0 x1 x2. keeps_sp (Mul x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0. keeps_sp (Subsp x0) <=> F) /\
  (!x0. keeps_sp (Addsp x0) <=> F) /\
  (!x0 x1. keeps_sp (Strx x0 x1) <=> T) /\
  (!x0 x1. keeps_sp (Ldrx x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1. keeps_sp (Adr x0 x1) <=> ~(x0 = 31)) /\
  (!x0. keeps_sp (Blr x0) <=> T) /\
  (!x0 x1 x2. keeps_sp (Sub x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Udiv x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Andx x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Orr x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Eor x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1. keeps_sp (Spadd x0 x1) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Ldrq x0 x1 x2) <=> ~(x0 = 31)) /\
  (!x0 x1 x2. keeps_sp (Strq x0 x1 x2) <=> T) /\
  (!x0. keeps_sp (Bhs x0) <=> T) /\
  (!x0. keeps_sp (Ext x0) <=> akeeps_sp x0) /\
  (!x0. keeps_sp (Wide x0) <=> wkeeps_sp x0);

theorem top_if: !(b:bool) s t n. (b ==> stack_top s = n) ==> (~b ==> stack_top t = n) ==> stack_top (if b then s else t) = n
proof intro; cases "b:bool" { simp; apply h1; assumption } { simp; apply h2; assumption } qed

theorem top_mach: !(r:num -> num) z c p (h:num -> num) nf vf n. r 31 = n ==> stack_top (Mach r z c p h nf vf) = n
proof intro; rewrite [stack_top_def]; assumption qed

theorem top_setv: !(r:num -> num) d f. setv r d f 31 = r 31
proof intro; unfold [setv_def, splice_def]; have low "~(64 + 16 * d <= 31 /\ 31 < 64 + 16 * d + 16)" { intro; arith }; simp [low] qed

theorem top_beside: !(r:num -> num) d (v:num). ~(d = 31) ==> UPDATE r d v 31 = r 31
proof intro; unfold [UPDATE_def]; have e "~(31 = (d:num))" { intro; apply h1; arith }; simp [e] qed

theorem top_put: !sf (r:num -> num) d v. aput sf r d v 31 = r 31
proof intro; unfold [aput_def]; cases "d = 31" { simp } { simp; apply top_beside; assumption } qed

theorem vgo_rests: !v (R:num -> bool) (r:num -> num) z c p (h:num -> num) nf vf. vkeeps_sp v ==> stack_top (vgo v R r z c p h nf vf) = r 31
proof
  apply vinstr_induct >> { intro; rewrite [vgo_def]
    { apply top_mach; apply top_setv }
    | { unfold_at h1 [vkeeps_sp_def]; apply top_mach; apply top_beside; assumption }
    | { apply top_if >> { intro; apply top_mach; { apply top_setv } | { simp } } } }
qed

theorem top_fill: !g k t a (h:num -> num) (r:num -> num). wfill g k t a h r 31 = r 31
proof
  intro; unfold [wfill_def]; cases "g = 2" { simp [top_setv] } { cases "g = 3" { simp [top_setv] } { simp [top_setv] } }
qed

theorem top_deal: !b g k y t (x:num -> num) (r:num -> num). wdeal b g k y t x r 31 = r 31
proof
  intro; unfold [wdeal_def]; cases "g = 1" { simp [top_setv] } { cases "g = 2" { simp [top_setv] } { cases "g = 3" { simp [top_setv] } { simp [top_setv] } } }
qed

theorem wgo_rests: !x (R:num -> bool) (W:num -> bool) (r:num -> num) z c p (h:num -> num) nf vf. wkeeps_sp x ==> stack_top (wgo x R W r z c p h nf vf) = r 31
proof
  apply winstr_induct >> { intro; rewrite [wgo_def]
    { unfold [wset_def]; apply top_mach; apply top_setv }
    | { apply top_mach; apply top_put }
    | { unfold [wmem_def, wload_def, wstore_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; { apply top_setv } | { simp } } } }
    | { unfold [wpair_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; simp [top_setv] } } }
    | { unfold_at h1 [wkeeps_sp_def]; unfold [wmoved_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; { simp [] } | { simp [top_beside, top_setv, h1] } } } }
    | { unfold_at h1 [wkeeps_sp_def]; unfold [wmore_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; { simp [] } | { simp [top_beside, top_deal, h1] } } } }
    | { unfold_at h1 [wkeeps_sp_def]; unfold [wpaired_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; { simp [] } | { simp [top_beside, top_setv, h1] } } } }
    | { unfold [wmany_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; { apply top_fill } | { simp } } } }
    | { apply top_if >> { intro; { unfold [wset_def]; apply top_mach; apply top_setv } | { apply top_mach; { apply top_put } | { simp } } } } }
qed

theorem aadd_rests: !sf op s sp d x y ci (r:num -> num) z c p (h:num -> num) nf vf. ~(s = 0 /\ sp /\ d = 31) ==> stack_top (aadd sf op s sp d x y ci r z c p h nf vf) = r 31
proof
  intro; unfold [aadd_def]; apply top_if
  { intro; apply top_mach; cases "sp:bool"
    { have other "~(d = 31)" { intro; apply h1; simp [h2, h3, h4] }
      simp [h3]; unfold [aputsp_def]; apply top_beside; assumption }
    { simp [h3]; apply top_put } }
  { intro; apply top_mach; apply top_put }
qed

theorem alogic_rests: !sf opc sp d x y (r:num -> num) z c p (h:num -> num) nf vf. (opc = 3 \/ ~(sp /\ d = 31)) ==> stack_top (alogic sf opc sp d x y r z c p h nf vf) = r 31
proof
  intro; unfold [alogic_def]; apply top_if
  { intro; apply top_mach; apply top_put }
  { intro; have left "~(sp /\ d = 31)" { cases h1 { note no h2; simp_at no [h1] } { assumption } }
    apply top_mach; cases "sp:bool"
    { have other "~(d = 31)" { intro; apply left; simp [h3, h4] }
      simp [h3]; unfold [aputsp_def]; apply top_beside; assumption }
    { simp [h3]; apply top_put } }
qed

theorem back_rests: !(r:num -> num) n am off. (am = 0 \/ ~(n = 31)) ==> awb r n am off 31 = r 31
proof
  intro; unfold [awb_def]; cases "am = 0" { simp } { have other "~(n = 31)" { cases h1 { note no h2; simp_at no [h1] } { assumption } }; simp [h2]; apply top_beside; assumption }
qed

theorem amem_rests: !k kd t n a (r:num -> num) (s:num -> num) (R:num -> bool) (W:num -> bool) z c p (h:num -> num) nf vf. s 31 = r 31 ==> stack_top (amem k kd t n a r s R W z c p h nf vf) = r 31
proof
  intro; unfold [amem_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; simp [top_put, h1] } }
qed

theorem apair_rests: !k kd l t u n a (r:num -> num) (s:num -> num) (R:num -> bool) (W:num -> bool) z c p (h:num -> num) nf vf. s 31 = r 31 ==> stack_top (apair k kd l t u n a r s R W z c p h nf vf) = r 31
proof
  intro; unfold [apair_def]; apply top_if >> { intro; apply top_if >> { intro; apply top_mach; simp [top_put, h1] } }
qed

theorem link_rests: !(b:bool) (r:num -> num) (v:num). (if b then UPDATE r 30 v else r) 31 = r 31
proof intro; cases "b:bool" { simp [UPDATE_def] } { simp } qed

theorem ago_rests: !x (R:num -> bool) (W:num -> bool) (r:num -> num) z c p (h:num -> num) nf vf. akeeps_sp x ==> stack_top (ago x R W r z c p h nf vf) = r 31
proof
  apply ainstr_induct >> { intro; unfold_at h1 [akeeps_sp_def]; rewrite [ago_def]
    { apply top_mach; apply top_put }
    | { apply top_mach; rewrite [] }
    | { apply aadd_rests; simp [h1] } | { apply aadd_rests; simp [] }
    | { apply alogic_rests; simp [h1] } | { apply alogic_rests; simp [] }
    | { apply amem_rests; apply back_rests; assumption } | { apply amem_rests; simp [] }
    | { apply apair_rests; apply back_rests; assumption }
    | { apply top_mach; simp [UPDATE_def] }
    | { apply top_mach; apply link_rests }
    | { apply top_if >> { intro; apply top_mach; simp [] } } }
qed

theorem go_rests: !x (R:num -> bool) (W:num -> bool) (r:num -> num) z c p (h:num -> num) nf vf. keeps_sp x ==> stack_top (go x R W r z c p h nf vf) = r 31
proof
  apply instr_induct >> { intro; unfold_at h1 [keeps_sp_def]; rewrite [go_def]
    { apply top_mach; apply top_beside; assumption }
    | { apply ago_rests; assumption } | { apply wgo_rests; assumption } | { apply vgo_rests; assumption }
    | { apply top_mach; simp [UPDATE_def] }
    | { apply top_if >> { intro; apply top_mach; { apply top_beside; assumption } | { simp [] } } }
    | { apply top_mach; rewrite [] } }
qed

theorem keeps_level: !f. (!p. keeps_sp (f p)) ==> level_code f
proof
  intro; unfold [level_code_def]; apply mach_induct; intro; rewrite [step_def, stack_top_def]; apply go_rests; apply h1
qed

primrec all_keep_sp: (all_keep_sp Nil <=> T) /\ (!i c. all_keep_sp (Cons i c) <=> keeps_sp i /\ all_keep_sp c);

theorem rests_inside: !c (f:num -> instr) lo. installed c f lo ==> all_keep_sp c ==> aligned lo ==> !p. lo <= p ==> p + 4 <= lo + size c ==> aligned p ==> keeps_sp (f p)
proof
  apply code_induct
  { intro; unfold_at h5 [size_def]; have no "F" { arith }; simp_at no [] }
  { intro
    note a h4; note b h7; unfold_at a [aligned_def]; unfold_at b [aligned_def]
    unfold_at h2 [installed_def]; unfold_at h3 [all_keep_sp_def]; unfold_at h6 [size_def]
    cases "p = (lo:num)"
    { have here "f lo = x0" { assumption }; have at "p = (lo:num)" { assumption }; rewrite [at, here]; assumption }
    { have lt "lo < p" { arith }; have less "4 * k < 4 * k'" { arith }; have few "k + 1 <= k'" { arith }; have far "lo + 4 <= p" { arith }
      apply h1 "f" "lo + 4" { assumption } { assumption } { apply aligned_next; assumption } { assumption } { arith } { assumption } } }
qed

theorem never_moves_level: !c (h:num -> num) lo. aligned lo ==> installed c (fetch h) lo ==> all_keep_sp c ==> level_code (within lo (lo + size c) (fetch h))
proof
  intro; apply keeps_level; intro; unfold [within_def]
  cases "lo <= p /\ p + 4 <= lo + size c"
  { simp [h4]; cases "aligned p"
    { apply rests_inside "c" "fetch h" "lo" >> assumption }
    { have e "fetch h p = Undefined" { unfold [fetch_def]; simp [h5] }; rewrite [e, keeps_sp_def] } }
  { rewrite [h4, cond_false, keeps_sp_def] }
qed

define never_moves_sp image = ?c. all_keep_sp c /\ size c = extent image /\ (!mem p. aligned p ==> loaded image mem p ==> installed c (fetch mem) p);

theorem never_moves_end: never_moves_sp End
proof
  unfold [never_moves_sp_def]; exists "Nil"; rewrite [all_keep_sp_def, size_def, extent_def]; split { simp } { split { simp } { intro; apply load_nil; assumption } }
qed

theorem never_moves_step: !a b c d rest. keeps_sp (understood (word a b c d)) ==> never_moves_sp rest ==> never_moves_sp (Byte a (Byte b (Byte c (Byte d rest))))
proof
  intro; unfold_at h2 [never_moves_sp_def]
  have more "!mem p. aligned p /\ loaded rest mem p ==> installed c' (fetch mem) p" { intro; apply h4 >> assumption }
  have long "size c' = extent rest" { assumption }
  unfold [never_moves_sp_def]; exists "Cons (understood (word a b c d)) c'"
  split { rewrite [all_keep_sp_def]; split >> assumption }
  split { rewrite [size_def, extent_def, long]; arith }
  have go "!mem p. aligned p /\ loaded (Byte a (Byte b (Byte c (Byte d rest)))) mem p ==> installed (Cons (understood (word a b c d)) c') (fetch mem) p" { apply load_word >> { { simp } | { assumption } } }
  intro; apply go >> assumption
qed

define moves_sp w =
  ((MOD w 32 = 31 /\ (MOD (DIV w 8388608) 64 = 34 /\ MOD (DIV w 536870912) 2 = 0
    \/ MOD (DIV w 8388608) 64 = 36 /\ ~(MOD (DIV w 536870912) 4 = 3)
    \/ MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 536870912) 2 = 0))
  \/ (MOD (DIV w 32) 32 = 31 /\ (MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 0)
    \/ MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ ~(MOD (DIV w 8388608) 8 = 2)
    \/ MOD (DIV w 16777216) 64 = 60 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 1024) 2 = 1
    \/ (MOD (DIV w 8388608) 128 = 89 \/ MOD (DIV w 8388608) 128 = 91)
    \/ MOD (DIV w 16777216) 64 = 12
    \/ DIV w 2147483648 = 0 /\ MOD (DIV w 2097152) 512 = 108 /\ MOD (DIV w 1024) 64 = 33)));

theorem rests_if: !(b:bool) i j. (b ==> keeps_sp i) ==> (~b ==> keeps_sp j) ==> keeps_sp (if b then i else j)
proof intro; cases "b:bool" { simp; apply h1; assumption } { simp; apply h2; assumption } qed

theorem rests_reg: !n i. (~(n = 31) ==> keeps_sp i) ==> keeps_sp (reg n i)
proof intro; unfold [reg_def]; apply rests_if { intro; rewrite [keeps_sp_def] } { assumption } qed

theorem rests_wide: !x. wkeeps_sp x ==> keeps_sp (Wide x)
proof intro; rewrite [keeps_sp_def]; assumption qed

theorem rests_none: keeps_sp Undefined
proof rewrite [keeps_sp_def] qed

theorem rests_moved: !w k l a t i. ~moves_sp w ==> MOD (DIV w 16777216) 64 = 60 ==> MOD (DIV w 2097152) 2 = 0 ==> MOD (DIV w 1024) 2 = 1 ==>
  keeps_sp (Wide (Wmove k l a t (MOD (DIV w 32) 32) i))
proof
  intro; apply rests_wide; rewrite [wkeeps_sp_def]; intro
  have no "moves_sp w" { unfold [moves_sp_def]; right; split { assumption } { right; right; left; conjs >> assumption } }; absurd
qed

theorem rests_twins: !w s l a t u i. ~moves_sp w ==> (MOD (DIV w 8388608) 128 = 89 \/ MOD (DIV w 8388608) 128 = 91) ==>
  keeps_sp (Wide (Wtwins s l a t u (MOD (DIV w 32) 32) i))
proof
  intro; apply rests_wide; rewrite [wkeeps_sp_def]; intro
  have no "moves_sp w" { unfold [moves_sp_def]; right; split { assumption } { right; right; right; left; assumption } }; absurd
qed

theorem rests_more: !w q a l m o e t. ~moves_sp w ==> MOD (DIV w 16777216) 64 = 12 ==>
  keeps_sp (Wide (Wmore q a l m o e t (MOD (DIV w 32) 32)))
proof
  intro; apply rests_wide; rewrite [wkeeps_sp_def]; intro
  have no "moves_sp w" { unfold [moves_sp_def]; right; split { assumption } { right; right; right; right; left; assumption } }; absurd
qed

theorem rests_stlane: !w q m t. ~moves_sp w ==> DIV w 2147483648 = 0 ==> MOD (DIV w 2097152) 512 = 108 ==> MOD (DIV w 1024) 64 = 33 ==>
  keeps_sp (Wide (Wstlane q m t (MOD (DIV w 32) 32)))
proof
  intro; apply rests_wide; rewrite [wkeeps_sp_def]; intro
  have no "moves_sp w" { unfold [moves_sp_def]; right; split { assumption } { right; right; right; right; right; conjs >> assumption } }; absurd
qed

theorem wide_rests: !w. ~moves_sp w ==> keeps_sp (wdecode w)
proof intro; unfold [wdecode_def]; repeat { apply rests_if { intro; { apply rests_wide; rewrite [wkeeps_sp_def] } | { apply rests_moved >> assumption } | { apply rests_twins >> assumption } | { apply rests_more >> assumption } | { apply rests_stlane >> assumption } | { apply rests_reg; intro; apply rests_wide; rewrite [wkeeps_sp_def] } }; intro }; apply rests_none qed

theorem rests_seven: !o l t u n am off. (am = 2 \/ ~(n = 31)) ==> keeps_sp (Ext (Ldp o l t u n (if am = 2 then 0 else if am = 3 then 1 else 2) off))
proof
  intro; rewrite [keeps_sp_def, akeeps_sp_def]; cases h1 { simp [h1] } { right; assumption }
qed

theorem rests_eight: !sz kd t n am off. (am = 0 \/ ~(n = 31)) ==> keeps_sp (Ext (Ldst sz kd t n (if am = 0 then 0 else if am = 1 then 2 else 1) off))
proof
  intro; rewrite [keeps_sp_def, akeeps_sp_def]; cases h1 { simp [h1] } { right; assumption }
qed

theorem low_ones: !w. MOD w 1024 = 1023 ==> MOD w 32 = 31
proof
  intro; have a "0 < 1024" { arith }; note x div_mod "w" "1024"
  have z "DIV w 32 = 32 * DIV w 1024 + 31 /\ MOD w 32 = 31" { apply div_is { arith } { arith } }; cases z; assumption
qed

theorem sub_on_sp: !w. DIV w 4194304 = 836 ==> MOD (DIV w 8388608) 64 = 34 /\ MOD (DIV w 536870912) 2 = 0
proof
  intro; have a "0 < 4194304" { arith }; note x div_mod "w" "4194304"
  have e "DIV w 8388608 = 418 /\ MOD w 8388608 = MOD w 4194304" { apply div_is { arith } { arith } }
  have f "DIV w 536870912 = 6 /\ MOD w 536870912 = 285212672 + MOD w 4194304" { apply div_is { arith } { arith } }
  cases e; cases f; simp [h2, h4]
qed

theorem add_on_sp: !w. DIV w 4194304 = 580 ==> MOD (DIV w 8388608) 64 = 34 /\ MOD (DIV w 536870912) 2 = 0
proof
  intro; have a "0 < 4194304" { arith }; note x div_mod "w" "4194304"
  have e "DIV w 8388608 = 290 /\ MOD w 8388608 = MOD w 4194304" { apply div_is { arith } { arith } }
  have f "DIV w 536870912 = 4 /\ MOD w 536870912 = 285212672 + MOD w 4194304" { apply div_is { arith } { arith } }
  cases e; cases f; simp [h2, h4]
qed

theorem no_sub: !w i. ~moves_sp w ==> DIV w 4194304 = 836 /\ MOD w 1024 = 1023 ==> keeps_sp i
proof
  intro; have no "moves_sp w" { note a low_ones "w"; note b sub_on_sp "w"; unfold [moves_sp_def]; left; simp [a, b] }; absurd
qed

theorem no_add: !w i. ~moves_sp w ==> DIV w 4194304 = 580 /\ MOD w 1024 = 1023 ==> keeps_sp i
proof
  intro; have no "moves_sp w" { note a low_ones "w"; note b add_on_sp "w"; unfold [moves_sp_def]; left; simp [a, b] }; absurd
qed

theorem rests_addi: !w sf op n v. ~moves_sp w ==> MOD (DIV w 8388608) 64 = 34 ==> keeps_sp (Ext (AddI sf op (MOD (DIV w 536870912) 2) (MOD w 32) n v))
proof
  intro; rewrite [keeps_sp_def, akeeps_sp_def]; intro; have no "moves_sp w" { unfold [moves_sp_def]; left; split { assumption } { left; split >> assumption } }; absurd
qed

theorem rests_addx: !w sf op n m e a. ~moves_sp w ==> MOD (DIV w 16777216) 32 = 11 ==> MOD (DIV w 2097152) 8 = 1 ==> keeps_sp (Ext (AddX sf op (MOD (DIV w 536870912) 2) (MOD w 32) n m e a))
proof
  intro; rewrite [keeps_sp_def, akeeps_sp_def]; intro; have no "moves_sp w" { unfold [moves_sp_def]; left; split { assumption } { right; right; conjs >> assumption } }; absurd
qed

theorem rests_logi: !w sf n nb ir is. ~moves_sp w ==> MOD (DIV w 8388608) 64 = 36 ==> keeps_sp (Ext (LogI sf (MOD (DIV w 536870912) 4) (MOD w 32) n nb ir is))
proof
  intro; rewrite [keeps_sp_def, akeeps_sp_def]; cases "MOD (DIV w 536870912) 4 = 3" { left; assumption }
  { right; intro; have no "moves_sp w" { unfold [moves_sp_def]; left; split { assumption } { right; left; split >> assumption } }; absurd }
qed

theorem rests_near: !w sz kd t off. ~moves_sp w ==> MOD (DIV w 16777216) 64 = 56 ==> MOD (DIV w 2097152) 2 = 0 ==>
  keeps_sp (Ext (Ldst sz kd t (MOD (DIV w 32) 32) (if MOD (DIV w 1024) 4 = 0 then 0 else if MOD (DIV w 1024) 4 = 1 then 2 else 1) off))
proof
  intro; apply rests_eight; cases "MOD (DIV w 1024) 4 = 0" { left; assumption }
  { right; intro; have no "moves_sp w" { unfold [moves_sp_def]; right; split { assumption } { left; conjs >> assumption } }; absurd }
qed

theorem rests_pair: !w o l t u off. ~moves_sp w ==> MOD (DIV w 67108864) 16 = 10 ==> 1 <= MOD (DIV w 8388608) 8 ==> MOD (DIV w 8388608) 8 <= 3 ==>
  keeps_sp (Ext (Ldp o l t u (MOD (DIV w 32) 32) (if MOD (DIV w 8388608) 8 = 2 then 0 else if MOD (DIV w 8388608) 8 = 3 then 1 else 2) off))
proof
  intro; apply rests_seven; cases "MOD (DIV w 8388608) 8 = 2" { left; assumption }
  { right; intro; have no "moves_sp w" { unfold [moves_sp_def]; right; split { assumption } { right; left; conjs >> assumption } }; absurd }
qed

theorem decode_rests: !w. ~moves_sp w ==> keeps_sp (decode w)
proof
  intro; rewrite [decode_def]
  repeat { apply rests_if { intro
      { apply wide_rests; assumption }
      | { apply rests_reg; intro; apply rests_reg; intro; apply rests_reg; intro; { rewrite [keeps_sp_def]; assumption } | { rewrite [keeps_sp_def, vkeeps_sp_def] } }
      | { apply rests_reg; intro; apply rests_reg; intro; { rewrite [keeps_sp_def]; assumption } | { rewrite [keeps_sp_def, vkeeps_sp_def] } }
      | { apply rests_reg; intro; { rewrite [keeps_sp_def]; assumption } | { rewrite [keeps_sp_def, vkeeps_sp_def] } | { rewrite [keeps_sp_def, vkeeps_sp_def]; assumption } }
      | { apply no_sub "w" >> assumption } | { apply no_add "w" >> assumption }
      | { apply rests_addi >> assumption } | { apply rests_addx >> assumption } | { apply rests_logi >> assumption }
      | { apply rests_near >> assumption } | { apply rests_pair >> assumption }
      | { rewrite [keeps_sp_def, vkeeps_sp_def] } | { rewrite [keeps_sp_def, akeeps_sp_def] } | { rewrite [keeps_sp_def, akeeps_sp_def]; simp } }
    intro }
  apply rests_none
qed

theorem understood_rests: !w. ~moves_sp w ==> keeps_sp (understood w)
proof intro; unfold [understood_def]; apply rests_if { intro; apply rests_none } { intro; apply decode_rests; assumption } qed

theorem never_moves_word: !a b c d rest. ~moves_sp (word a b c d) ==> never_moves_sp rest ==> never_moves_sp (Byte a (Byte b (Byte c (Byte d rest))))
proof intro; apply never_moves_step { apply understood_rests; assumption } { assumption } qed

theorem disturbed_exists: !R W lo g s. ?k. k 0 = s /\ disturbed R W lo g k
proof
  intro; use num_rec "s:mach" "\(m:mach) (n:num). dstep (stirred m lo (g n)) R W"
  exists "g'"; unfold [disturbed_def]; simp
qed

define under_sp lo top q = lo <= q /\ q < (top:num);

define passes a b lo top k n t =
  (!m. m < n ==> a <= place_of (k m) /\ place_of (k m) < b) /\ (!m. m <= n ==> stack_top (k m) = top) /\ same_on (\x. ~under_sp lo top x) t (k n);

theorem passes_on: !a b lo top (k:num -> mach) n t. a <= place_of (k 0) ==> place_of (k 0) < b ==> stack_top (k 0) = top ==>
  passes a b lo top (\i. k (SUC i)) n t ==> passes a b lo top k (SUC n) t
proof
  intro; unfold_at h4 [passes_def]; cases h4
  have first "!m. m < n ==> a <= place_of (k (SUC m)) /\ place_of (k (SUC m)) < b" { assumption }
  have level "!m. m <= n ==> stack_top (k (SUC m)) = top" { assumption }
  unfold [passes_def]; split
  { intro; note c num_cases "m"; cases c { rewrite [h8]; split >> assumption } { rewrite [h8]; apply first; arith } }
  split
  { intro; note c num_cases "m"; cases c { rewrite [h8]; assumption } { rewrite [h8]; apply level; arith } }
  { assumption }
qed

theorem disturbed_run: !(f:num -> instr) R W s t. reaches f R W s t ==> !k lo top g h0 a b. level_code f ==> stack_top s = top ==>
  (!q. R q ==> ~under_sp lo top q) ==>
  (!p. f p = Undefined \/ a <= p /\ p < b) ==>
  (!p h. (!q. ~(W q \/ under_sp lo top q) ==> h q = h0 q) ==> f p = Undefined \/ fetch h p = f p) ==>
  (!q. ~(W q \/ under_sp lo top q) ==> memory (k 0) q = h0 q) ==>
  same_on (\x. ~under_sp lo top x) s (k 0) ==> disturbed R W lo g k ==>
  ?n. passes a b lo top k n t
proof
  apply reaches_induct
  { intro; exists "0"; unfold [passes_def]; split { intro; arith }
    split { intro; have z "m = 0" { arith }; rewrite [z]; unfold_at h7 [same_on_def]; have me "k 0 = Mach r z c p g' nf vf" { assumption }; have it "s = Mach r z c p h nf vf" { assumption }
      note top h2; unfold_at top [it, stack_top_def]; rewrite [me, stack_top_def]; assumption }
    { assumption } }
  { intro
    have every "!n. k (SUC n) = dstep (stirred (k n) lo (g n)) R W" { unfold_at h9 [disturbed_def]; assumption }
    have level "!s (R:num -> bool) (W:num -> bool). stack_top (step s f R W) = stack_top s" { unfold_at h2 [level_code_def]; assumption }
    note pair h8; unfold_at pair [same_on_def]
    have start "s = Mach r z c p h nf vf" { assumption }
    have other "k 0 = Mach r z c p g' nf vf" { assumption }
    have agree "!q. ~under_sp lo top q ==> g' q = h q" { assumption }
    have sp "r 31 = top" { note m h3; unfold_at m [start, stack_top_def]; assumption }
    by_cases "f p = Undefined"
    { have none "f p = Undefined" { assumption }; have e "step s f R W = s" { rewrite [start, step_def, none, go_def] }
      apply h1 "k" "lo" "top" "g" "h0" "a" "b" >> { { assumption } | { rewrite [e]; assumption } } }
    { have some "~(f p = Undefined)" { assumption }
      have inside "a <= p /\ p < b" { note i h5 "p"; cases i { absurd } { split >> assumption } }
      have low "a <= p" { cases inside; assumption }; have high "p < b" { cases inside; assumption }
      have kept "!q. ~(W q \/ under_sp lo top q) ==> g' q = h0 q" { note m h7; unfold_at m [other, memory_def]; assumption }
      have mixed "stirred (k 0) lo (g 0) = Mach r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf" { rewrite [other, stirred_def] }
      have same "!q. ~under_sp lo top q ==> (if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q"
      { intro; have out "~under_sp lo top q" { assumption }; have clear "~(lo <= q /\ q < r 31)" { rewrite [sp]; unfold_at out [under_sp_def]; assumption }; rewrite [clear, cond_false] }
      have code "f p = Undefined \/ fetch (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) p = f p"
      { apply h6; intro
        have both "~(W q \/ under_sp lo top q)" { assumption }
        have out "~under_sp lo top q" { intro; apply both; right; assumption }
        have se "(if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q" { apply same; assumption }; rewrite [se]; apply kept; assumption }
      have real "fetch (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) p = f p" { cases code { absurd } { assumption } }
      have one "SUC 0 = 1" { arith }
      have first "k 1 = go (f p) R W r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf"
      { note m every "0"; unfold_at m [one, mixed, dstep_def, real]; assumption }
      have mine "step s f R W = go (f p) R W r z c p h nf vf" { rewrite [start, step_def] }
      have next "same_on (\x. ~under_sp lo top x) (step s f R W) (k 1)"
      { rewrite [mine, first]; apply go_alike { assumption } { intro; have se "(if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q" { apply same; assumption }; rewrite [se]; apply agree; assumption } }
      have keep "!q. ~(W q \/ under_sp lo top q) ==> memory (k 1) q = h0 q"
      { intro; have both "~(W q \/ under_sp lo top q)" { assumption }
        have dry "~W q" { intro; apply both; left; assumption }; have out "~under_sp lo top q" { intro; apply both; right; assumption }
        have mem "memory (go (f p) R W r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf) q = (if lo <= q /\ q < r 31 then g 0 q else g' q)" { note a go_memory "f p" "R" "W" "r" "z" "c" "p" "\x. if lo <= x /\ x < r 31 then g 0 x else g' x" "q" "nf" "vf"; apply a; assumption }
        have se "(if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q" { apply same; assumption }; rewrite [first, mem, se]; apply kept; assumption }
      have still "stack_top (step s f R W) = top" { rewrite [level]; assumption }
      have later "disturbed R W lo (\i. g (SUC i)) (\i. k (SUC i))" { unfold [disturbed_def]; intro; apply every }
      note more h1 "\i. (k:num -> mach) (SUC i)" "lo" "top" "\i. (g:num -> num -> num) (SUC i)" "h0" "a" "b"
      have got "?n. passes a b lo top (\i. k (SUC i)) n t" { apply more >> { rewrite [one]; assumption } | { assumption } }
      cases got; exists "SUC n"; apply passes_on { rewrite [other, place_of_def]; assumption } { rewrite [other, place_of_def]; assumption } { rewrite [other, stack_top_def]; assumption } { assumption } } }
qed

theorem same_alike: !lo top s t. same_on (\x. ~under_sp lo top x) s t ==> agrees lo top s t
proof
  intro; unfold_at h1 [same_on_def]; cases h1; unfold [agrees_def]
  exists "r"; exists "z"; exists "c"; exists "p"; exists "h"; exists "g"; exists "nf"; exists "vf"
  split { assumption }; split { assumption }
  { intro; have far "!q. ~under_sp lo top q ==> g q = h q" { assumption }; apply far; unfold [under_sp_def]; assumption }
qed

theorem covered_still: !preserve_from inputs effects laws image.
  certified_data preserve_from inputs effects laws image ==> never_moves_sp image ==> covered preserve_from inputs effects laws 0 image
proof
  intro; unfold_at h1 [certified_data_def]; unfold_at h1 [conforms_data_def]; unfold [covered_def]; intro
  have ends "?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\ runs R W (Mach r z c p h nf vf) t /\ (effects r h t /\ promises preserve_from laws r h t)"
  { apply h1 >> assumption }
  have calm "level_code (within p (p + extent image) (fetch h))"
  { unfold_at h2 [never_moves_sp_def]
    have long "size c' = extent image" { assumption }
    have all "!mem p. aligned p ==> loaded image mem p ==> installed c' (fetch mem) p" { assumption }
    have there "installed c' (fetch h) p" { apply all >> assumption }
    have wide "level_code (within p (p + size c') (fetch h))" { apply never_moves_level >> assumption }
    unfold_at wide [long]; assumption }
  have apart "!q. R q ==> ~under_sp lo (r 31) q"
  { intro; intro; unfold_at h17 [under_sp_def]; have no "~R q /\ ~W q" { apply h12 >> { assumption | arith } }; cases no; absurd }
  have fixed "!q (m:num -> num). (!x. ~(W x \/ under_sp lo (r 31) x) ==> m x = h x) ==> within p (p + extent image) (fetch h) q = Undefined \/ fetch m q = within p (p + extent image) (fetch h) q"
  { intro; apply fetch_fixed "\x. W x \/ under_sp lo (r 31) x"
    { unfold [untouched_def]; intro; intro
      have near "p <= q /\ q < p + extent image" { split >> assumption }
      have dry "~W q" { unfold_at h7 [untouched_def]; apply h7 >> assumption }
      have mine "R q" { unfold_at h8 [readable_image_def, permits_def]; have e "p + DIFF q p = q" { note d diff_spec "q" "p"; arith }; have small "DIFF q p < extent image" { note d diff_spec "q" "p"; arith }; have at "R (p + DIFF q p)" { apply h8; assumption }; unfold_at at [e]; assumption }
      have out "~under_sp lo (r 31) q" { apply apart; assumption }
      have hit "W q \/ under_sp lo (r 31) q" { assumption }
      cases hit >> absurd }
    { assumption } }
  have where "!q. within p (p + extent image) (fetch h) q = Undefined \/ p <= q /\ q < p + extent image"
  { intro; unfold [within_def]; cases "p <= q /\ q + 4 <= p + extent image" { right; split { assumption } { arith } } { left; simp [h16] } }
  cases ends
  have far "!k lo top g h0 a b. level_code (within p (p + extent image) (fetch h)) ==> stack_top (Mach r z c p h nf vf) = top ==> (!q. R q ==> ~under_sp lo top q) ==> (!q. within p (p + extent image) (fetch h) q = Undefined \/ a <= q /\ q < b) ==> (!q m. (!x. ~(W x \/ under_sp lo top x) ==> m x = h0 x) ==> within p (p + extent image) (fetch h) q = Undefined \/ fetch m q = within p (p + extent image) (fetch h) q) ==> (!q. ~(W q \/ under_sp lo top q) ==> memory (k 0) q = h0 q) ==> same_on (\x. ~under_sp lo top x) (Mach r z c p h nf vf) (k 0) ==> disturbed R W lo g k ==> ?n. passes a b lo top k n t"
  { apply disturbed_run; assumption }
  have went "?n. passes p (p + extent image) lo (r 31) k n t"
  { apply far "k" "lo" "r 31" "g" "h" "p" "p + extent image" { assumption } { rewrite [stack_top_def] } { assumption } { assumption } { assumption }
      { intro; rewrite [h14, memory_def] } { rewrite [h14]; apply twin_mach; intro; simp } { assumption } }
  cases went; unfold_at h20 [passes_def]; exists "n"; exists "t"
  have flat "!m. m <= n ==> stack_top (k m) = r 31" { assumption }
  split { assumption }
  split { intro; have at "stack_top (k m) = r 31" { apply flat; assumption }; rewrite [at]; split >> arith }
  split { apply same_alike; assumption }
  split >> assumption
qed

theorem page_covered: !n requested shown claim image. never_moves_sp image ==> complete_data n requested shown claim image ==>
  complete_data n requested shown claim image /\ covered n requested shown claim 0 image
proof
  intro; split { assumption }
  apply covered_still { unfold_at h2 [complete_data_def]; assumption } { assumption }
qed
