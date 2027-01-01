primrec shed: (!r z c p h nf vf. shed (Mach r z c p h nf vf) = Mach r z c p (\q:num. 0) nf vf);

define agree_on (D:num -> bool) (g:num -> num) h = !q. D q ==> g q = h q;

theorem shed_cond: !b x y. shed (if b then x else y) = if b then shed x else shed y
proof intro; cases "b:bool" >> simp qed

theorem agree_load: !k R g h a. agree_on R g h ==> (!j. j < k ==> R (a + j)) ==> load k g a = load k h a
proof
  intro; unfold_at h1 [agree_on_def]; apply load_same; intro
  apply h1
  note d diff_spec "j" "a"
  have e "a + DIFF j a = j" { arith }
  have yes "(R:num -> bool) (a + DIFF j a)" { apply h2; arith }
  unfold_at yes [e]; assumption
qed

theorem vgo_local: !v R r z c p g h nf vf. agree_on R g h ==>
  shed (vgo v R r z c p g nf vf) = shed (vgo v R r z c p h nf vf)
proof
  apply vinstr_induct
  { intro; unfold [vgo_def]
    cases "!i. i < x0 ==> (R:num -> bool) (WADD (WADD (r x2) (r x3)) i)"
    { have same "setv r x1 (\i. if i < x0 then g (WADD (WADD (r x2) (r x3)) i) else 0) = setv r x1 (\i. if i < x0 then h (WADD (WADD (r x2) (r x3)) i) else 0)"
        { apply setv_same; intro; cases "i < x0"
          { simp; unfold_at h1 [agree_on_def]; apply h1; apply h2; assumption }
          { simp } }
      simp [h2, shed_def, same] }
    { simp [h2, shed_def] } }
  repeat { { intro; simp [shed_def] } | { intro; unfold [vgo_def]; cases "(r:num -> num) 32 = 0" >> simp [shed_def] } }
qed

theorem amem_local: !k kd t n a r s R W z c p g h nf vf. agree_on R g h ==>
  shed (amem k kd t n a r s R W z c p g nf vf) = shed (amem k kd t n a r s R W z c p h nf vf)
proof
  intro; unfold [amem_def]
  cases "kd = 0"
  { cases "aok W r n a k" >> simp [shed_def] }
  { cases "aok R r n a k"
    { have room "!j. j < k ==> (R:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have same "load k g a = load k h a" { apply agree_load "k" "R" >> assumption }
      simp [shed_def, same] }
    { simp [shed_def] } }
qed

theorem apair_local: !k kd l t u n a r s R W z c p g h nf vf. agree_on R g h ==>
  shed (apair k kd l t u n a r s R W z c p g nf vf) = shed (apair k kd l t u n a r s R W z c p h nf vf)
proof
  intro; unfold [apair_def]
  cases "l = 0"
  { cases "aok W r n a (2 * k)" >> simp [shed_def] }
  { cases "aok R r n a (2 * k)"
    { have room "!j. j < 2 * k ==> (R:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have one "load k g a = load k h a" { apply agree_load "k" "R" { assumption } { intro; apply room; arith } }
      have two "load k g (a + k) = load k h (a + k)"
        { apply agree_load "k" "R" { assumption }
          { intro; have e "a + k + j = a + (k + j)" { arith }; rewrite [e]; apply room; arith } }
      simp [shed_def, one, two] }
    { simp [shed_def] } }
qed

theorem aadd_local: !sf op s sp d x y ci r z c p g h nf vf.
  shed (aadd sf op s sp d x y ci r z c p g nf vf) = shed (aadd sf op s sp d x y ci r z c p h nf vf)
proof intro; unfold [aadd_def]; simp [shed_cond, shed_def] qed

theorem alogic_local: !sf opc sp d x y r z c p g h nf vf.
  shed (alogic sf opc sp d x y r z c p g nf vf) = shed (alogic sf opc sp d x y r z c p h nf vf)
proof intro; unfold [alogic_def]; simp [shed_cond, shed_def] qed

theorem ago_local: !x R W r z c p g h nf vf. agree_on R g h ==>
  shed (ago x R W r z c p g nf vf) = shed (ago x R W r z c p h nf vf)
proof
  apply ainstr_induct
  repeat { intro; rewrite [ago_def] >> { { apply amem_local; assumption } | { apply apair_local; assumption } | { apply aadd_local } | { apply alogic_local } | { simp [shed_cond, shed_def] } } }
qed

theorem wmem_local: !l k t n a R W r z c p g h nf vf. agree_on R g h ==>
  shed (wmem l k t n a R W r z c p g nf vf) = shed (wmem l k t n a R W r z c p h nf vf)
proof
  intro; unfold [wmem_def]; cases "l = 1"
  { simp; unfold [wload_def]; cases "aok R r n a k"
    { have room "!j. j < k ==> (R:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have same "setv r t (\i. if i < k then (g:num -> num) (a + i) else 0) = setv r t (\i. if i < k then h (a + i) else 0)"
        { apply setv_same; intro; cases "i < k" { simp; unfold_at h1 [agree_on_def]; apply h1; apply room; assumption } { simp } }
      simp [shed_def, same] }
    { simp [shed_def] } }
  { simp; unfold [wstore_def]; cases "aok W r n a k" >> simp [shed_def] }
qed

theorem wpair_local: !l k t u n a R W r z c p g h nf vf. agree_on R g h ==>
  shed (wpair l k t u n a R W r z c p g nf vf) = shed (wpair l k t u n a R W r z c p h nf vf)
proof
  intro; unfold [wpair_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)"
    { have room "!j. j < 2 * k ==> (R:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have one "setv r t (\i. if i < k then (g:num -> num) (a + i) else 0) = setv r t (\i. if i < k then h (a + i) else 0)"
        { apply setv_same; intro; cases "i < k" { simp; unfold_at h1 [agree_on_def]; apply h1; apply room; arith } { simp } }
      have two "!s. setv s u (\i. if i < k then (g:num -> num) (a + (k + i)) else 0) = setv s u (\i. if i < k then h (a + (k + i)) else 0)"
        { intro; apply setv_same; intro; cases "i < k" { simp; unfold_at h1 [agree_on_def]; apply h1; apply room; arith } { simp } }
      simp [shed_def, one, two] }
    { simp [shed_def] } }
  { simp; cases "aok W r n a (2 * k)" >> simp [shed_def] }
qed

theorem wmoved_local: !l k t lane n a v R W r z c p g h nf vf. agree_on R g h ==>
  shed (wmoved l k t lane n a v R W r z c p g nf vf) = shed (wmoved l k t lane n a v R W r z c p h nf vf)
proof
  intro; unfold [wmoved_def]; cases "l = 1"
  { simp; cases "aok R r n a k"
    { have room "!j. j < k ==> (R:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have same "setv r t (\i. if i < k then (g:num -> num) (a + i) else 0) = setv r t (\i. if i < k then h (a + i) else 0)"
        { apply setv_same; intro; cases "i < k" { simp; unfold_at h1 [agree_on_def]; apply h1; apply room; assumption } { simp } }
      simp [shed_def, same] }
    { simp [shed_def] } }
  { simp; cases "aok W r n a k" >> simp [shed_def] }
qed

theorem wmore_local: !l b g k y t n a v R W r z c p m h nf vf. agree_on R m h ==>
  shed (wmore l b g k y t n a v R W r z c p m nf vf) = shed (wmore l b g k y t n a v R W r z c p h nf vf)
proof
  intro; unfold [wmore_def]; cases "l = 1"
  { simp; cases "aok R r n a (y * g)"
    { have room "!j. j < y * g ==> (R:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have same "(\i. if i < y * g then (m:num -> num) (a + i) else 0) = (\i. if i < y * g then h (a + i) else 0)"
        { ext; cases "x < y * g" { simp; unfold_at h1 [agree_on_def]; apply h1; apply room; assumption } { simp } }
      simp [shed_def, same] }
    { simp [shed_def] } }
  { simp; cases "aok W r n a (y * g)" >> simp [shed_def] }
qed

theorem wpaired_local: !l k t u n a v R W r z c p g h nf vf. agree_on R g h ==>
  shed (wpaired l k t u n a v R W r z c p g nf vf) = shed (wpaired l k t u n a v R W r z c p h nf vf)
proof
  intro; unfold [wpaired_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)"
    { have room "!j. j < 2 * k ==> (R:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have one "setv r t (\i. if i < k then (g:num -> num) (a + i) else 0) = setv r t (\i. if i < k then h (a + i) else 0)"
        { apply setv_same; intro; cases "i < k" { simp; unfold_at h1 [agree_on_def]; apply h1; apply room; arith } { simp } }
      have two "!s. setv s u (\i. if i < k then (g:num -> num) (a + (k + i)) else 0) = setv s u (\i. if i < k then h (a + (k + i)) else 0)"
        { intro; apply setv_same; intro; cases "i < k" { simp; unfold_at h1 [agree_on_def]; apply h1; apply room; arith } { simp } }
      simp [shed_def, one, two] }
    { simp [shed_def] } }
  { simp; cases "aok W r n a (2 * k)" >> simp [shed_def] }
qed

theorem pick_low: !g k j i. (g = 2 \/ g = 3 \/ g = 4) ==> (k = 1 \/ k = 2 \/ k = 4 \/ k = 8) ==> j < g ==> i < 16 ==> (DIV i k * g + j) * k + MOD i k < 16 * g
proof
  intro; have pos "0 < k" { cases h2 >> arith }
  have d "i = k * DIV i k + MOD i k /\ MOD i k < k" { apply div_mod; assumption }; cases d
  cases h2 >> { unfold_at h5 [h2]; unfold_at h6 [h2]; cases h1 >> { unfold_at h3 [h1]; rewrite [h1, h2]; arith } }
qed

theorem small_powers: pow2 0 = 1 /\ pow2 1 = 2 /\ pow2 2 = 4 /\ pow2 3 = 8
proof
  have p0 "pow2 0 = 1" { simp [pow2_def] }
  note q1 pow2_suc "0"; note q2 pow2_suc "1"; note q3 pow2_suc "2"
  have e1 "SUC 0 = 1" { arith }; have e2 "SUC 1 = 2" { arith }; have e3 "SUC 2 = 3" { arith }
  unfold_at q1 [e1]; unfold_at q2 [e2]; unfold_at q3 [e3]
  conjs >> arith
qed

theorem wbyte_four: !e. wbyte (MOD e 4) = 1 \/ wbyte (MOD e 4) = 2 \/ wbyte (MOD e 4) = 4 \/ wbyte (MOD e 4) = 8
proof
  intro; have m "MOD e 4 < 4" { have d "e = 4 * DIV e 4 + MOD e 4 /\ MOD e 4 < 4" { apply div_mod; arith }; cases d; assumption }
  have c "MOD e 4 = 0 \/ MOD e 4 = 1 \/ MOD e 4 = 2 \/ MOD e 4 = 3" { arith }
  cases c >> { rewrite [h1, wbyte_def]; note sp small_powers; simp }
qed

theorem wregs_three: !o. wregs o = 2 \/ wregs o = 3 \/ wregs o = 4
proof intro; unfold [wregs_def]; cases "o = 8" { simp } { simp; cases "o = 4" >> simp } qed

theorem wfill_local: !R g k t a x h r. (g = 2 \/ g = 3 \/ g = 4) ==> (k = 1 \/ k = 2 \/ k = 4 \/ k = 8) ==> agree_on R x h ==> (!j. j < 16 * g ==> R (a + j)) ==> wfill g k t a x r = wfill g k t a h r
proof
  intro; have room "!j. j < 16 * g ==> (R:num -> bool) (a + j)" { assumption }; have ag "agree_on R x h" { assumption }; unfold_at ag [agree_on_def]; have eq "!q. (R:num -> bool) q ==> (x:num -> num) q = h q" { assumption }
  have one "!s d j. j < g ==> setv s d (wpick g k x a j) = setv s d (wpick g k h a j)"
  { intro; apply setv_same; intro; unfold [wpick_def]; apply eq; apply room; apply pick_low >> assumption }
  have c "g = 2 \/ g = 3 \/ g = 4" { assumption }; have o0 "!s d. setv s d (wpick g k x a 0) = setv s d (wpick g k h a 0)" { intro; apply one; cases c >> arith }; have o1 "!s d. setv s d (wpick g k x a 1) = setv s d (wpick g k h a 1)" { intro; apply one; cases c >> arith }
  unfold [wfill_def]; by_cases "g = 2" { have e "g = 2" { assumption }; rewrite [o0, o1]; simp [e] }
  { have o2 "!s d. setv s d (wpick g k x a 2) = setv s d (wpick g k h a 2)" { intro; apply one; cases c >> arith }
    by_cases "g = 3" { have n "~(g = 2)" { assumption }; have e "g = 3" { assumption }; rewrite [o0, o1, o2]; simp [n, e] }
    { have o3 "!s d. setv s d (wpick g k x a 3) = setv s d (wpick g k h a 3)" { intro; apply one; cases c >> arith }; have n "~(g = 2)" { assumption }; have e "~(g = 3)" { assumption }; rewrite [o0, o1, o2, o3] } }
qed

theorem wmany_local: !l g k t n a R W r z c p x h nf vf. (g = 2 \/ g = 3 \/ g = 4) ==> (k = 1 \/ k = 2 \/ k = 4 \/ k = 8) ==> agree_on R x h ==>
  shed (wmany l g k t n a R W r z c p x nf vf) = shed (wmany l g k t n a R W r z c p h nf vf)
proof
  intro; unfold [wmany_def]; cases "l = 1"
  { simp; cases "aok R r n a (16 * g)"
    { have ok "aok R r n a (16 * g)" { assumption }; have ok2 "aok R r n a (16 * g)" { assumption }; unfold_at ok2 [aok_def]; have same "wfill g k t a x r = wfill g k t a h r" { apply wfill_local "R" >> assumption }
      simp [shed_def, same, ok] }
    { simp [shed_def] } }
  { simp; cases "aok W r n a (16 * g)" >> simp [shed_def] }
qed

theorem wgo_local: !x R W r z c p g h nf vf. agree_on R g h ==>
  shed (wgo x R W r z c p g nf vf) = shed (wgo x R W r z c p h nf vf)
proof
  apply winstr_induct
  repeat { intro; rewrite [wgo_def] >> { { apply wmem_local; assumption } | { apply wmoved_local; assumption } | { apply wmore_local; assumption } | { apply wpair_local; assumption } | { apply wpaired_local; assumption } | { apply wmany_local { apply wregs_three } { apply wbyte_four } { assumption } } | { simp [wset_def, shed_def] } | { cases "(r:num -> num) 32 = 0" >> simp [wset_def, shed_def] } } }
qed

theorem go_local: !i R W r z c p g h nf vf. agree_on R g h ==>
  shed (go i R W r z c p g nf vf) = shed (go i R W r z c p h nf vf)
proof
  apply instr_induct
  repeat { intro; rewrite [go_def] >> { { apply vgo_local; assumption } | { apply wgo_local; assumption } | { apply ago_local; assumption } | { simp [shed_cond, shed_def] } |
    { cases "(R:num -> bool) (WADD (r x1) (r x2))"
      { have same "(g:num -> num) (WADD (r x1) (r x2)) = h (WADD (r x1) (r x2))" { unfold_at h1 [agree_on_def]; apply h1; assumption }
        simp [h2, shed_def, same] }
      { simp [h2, shed_def] } } |
    { cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 31 + x1 + j))"
      { have same "load 8 g (r 31 + x1) = load 8 h (r 31 + x1)" { apply agree_load "8" "R" >> assumption }
        simp [h2, shed_def, same] }
      { simp [h2, shed_def] } } |
    { cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r x1 + 8 * r x2 + j))"
      { have same "load 8 g (r x1 + 8 * r x2) = load 8 h (r x1 + 8 * r x2)" { apply agree_load "8" "R" >> assumption }
        simp [h2, shed_def, same] }
      { simp [h2, shed_def] } } } }
qed

theorem store_point: !k g h a v q. (g:num -> num) q = h q ==> store k g a v q = store k h a v q
proof
  apply num_induct
  { intro; rewrite [store_def]; assumption }
  { intro; rewrite [store_def]; apply h1; simp [UPDATE_def, h2] }
qed

theorem amem_point: !k kd t n a r s R W z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (amem k kd t n a r s R W z c p g nf vf) q = memory (amem k kd t n a r s R W z c p h nf vf) q
proof
  intro; unfold [amem_def]
  cases "kd = 0"
  { cases "aok W r n a k"
    { note s store_point "k" "g" "h" "a" "aget 1 r t" "q"
      simp [memory_def] }
    { simp [memory_def] } }
  { cases "aok R r n a k" >> simp [memory_def] }
qed

theorem apair_point: !k kd l t u n a r s R W z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (apair k kd l t u n a r s R W z c p g nf vf) q = memory (apair k kd l t u n a r s R W z c p h nf vf) q
proof
  intro; unfold [apair_def]
  cases "l = 0"
  { cases "aok W r n a (2 * k)"
    { have one "store k g a (aget 1 r t) q = store k h a (aget 1 r t) q" { apply store_point; assumption }
      have two "store k (store k g a (aget 1 r t)) (a + k) (aget 1 r u) q = store k (store k h a (aget 1 r t)) (a + k) (aget 1 r u) q"
        { apply store_point; assumption }
      simp [memory_def, two] }
    { simp [memory_def] } }
  { cases "aok R r n a (2 * k)" >> simp [memory_def] }
qed

theorem ago_point: !x R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (ago x R W r z c p g nf vf) q = memory (ago x R W r z c p h nf vf) q
proof
  apply ainstr_induct
  repeat { intro; rewrite [ago_def] >> { { apply amem_point; assumption } | { apply apair_point; assumption } |
    { simp [aadd_memory, h1] } | { simp [alogic_memory, h1] } | { simp [memory_cond, memory_def, h1] } } }
qed

theorem wmem_point: !l k t n a R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (wmem l k t n a R W r z c p g nf vf) q = memory (wmem l k t n a R W r z c p h nf vf) q
proof
  intro; unfold [wmem_def]; cases "l = 1"
  { simp; unfold [wload_def]; cases "aok R r n a k" >> simp [memory_def] }
  { simp; unfold [wstore_def]; cases "aok W r n a k" { have s "store k g a (wlane k (lanes r t) 0) q = store k h a (wlane k (lanes r t) 0) q" { apply store_point; assumption }; simp [memory_def, s] } { simp [memory_def] } }
qed

theorem wpair_point: !l k t u n a R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (wpair l k t u n a R W r z c p g nf vf) q = memory (wpair l k t u n a R W r z c p h nf vf) q
proof
  intro; unfold [wpair_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)" >> simp [memory_def] }
  { simp; cases "aok W r n a (2 * k)"
    { have one "store k g a (wlane k (lanes r t) 0) q = store k h a (wlane k (lanes r t) 0) q" { apply store_point; assumption }
      have two "store k (store k g a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) q = store k (store k h a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) q" { apply store_point; assumption }
      simp [memory_def, two] }
    { simp [memory_def] } }
qed

theorem wmoved_point: !l k t lane n a v R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (wmoved l k t lane n a v R W r z c p g nf vf) q = memory (wmoved l k t lane n a v R W r z c p h nf vf) q
proof
  intro; unfold [wmoved_def]; cases "l = 1"
  { simp; cases "aok R r n a k" >> simp [memory_def] }
  { simp; cases "aok W r n a k" { have s "store k g a (wlane k (lanes r t) lane) q = store k h a (wlane k (lanes r t) lane) q" { apply store_point; assumption }; simp [memory_def, s] } { simp [memory_def] } }
qed

theorem wmore_point: !l b g k y t n a v R W r z c p m h nf vf q. (m:num -> num) q = h q ==>
  memory (wmore l b g k y t n a v R W r z c p m nf vf) q = memory (wmore l b g k y t n a v R W r z c p h nf vf) q
proof
  intro; unfold [wmore_def]; cases "l = 1"
  { simp; cases "aok R r n a (y * g)" >> simp [memory_def] }
  { simp; cases "aok W r n a (y * g)" { have s "store (y * g) m a (load (y * g) (wgather b g k y t r) 0) q = store (y * g) h a (load (y * g) (wgather b g k y t r) 0) q" { apply store_point; assumption }; simp [memory_def, s] } { simp [memory_def] } }
qed

theorem wpaired_point: !l k t u n a v R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (wpaired l k t u n a v R W r z c p g nf vf) q = memory (wpaired l k t u n a v R W r z c p h nf vf) q
proof
  intro; unfold [wpaired_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)" >> simp [memory_def] }
  { simp; cases "aok W r n a (2 * k)"
    { have one "store k g a (wlane k (lanes r t) 0) q = store k h a (wlane k (lanes r t) 0) q" { apply store_point; assumption }
      have two "store k (store k g a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) q = store k (store k h a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) q" { apply store_point; assumption }
      simp [memory_def, two] }
    { simp [memory_def] } }
qed

theorem wmany_point: !l e k t n a R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (wmany l e k t n a R W r z c p g nf vf) q = memory (wmany l e k t n a R W r z c p h nf vf) q
proof
  intro; unfold [wmany_def]; cases "l = 1"
  { simp; cases "aok R r n a (16 * e)" >> simp [memory_def] }
  { simp; cases "aok W r n a (16 * e)" { have s "store (16 * e) g a (load (16 * e) (wblend e k t r) 0) q = store (16 * e) h a (load (16 * e) (wblend e k t r) 0) q" { apply store_point; assumption }; simp [memory_def, s] } { simp [memory_def] } }
qed

theorem wgo_point: !x R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (wgo x R W r z c p g nf vf) q = memory (wgo x R W r z c p h nf vf) q
proof
  apply winstr_induct
  repeat { intro; rewrite [wgo_def] >> { { apply wmem_point; assumption } | { apply wmoved_point; assumption } | { apply wmore_point; assumption } | { apply wpair_point; assumption } | { apply wpaired_point; assumption } | { apply wmany_point; assumption } | { simp [wset_def, memory_def, h1] } | { cases "(r:num -> num) 32 = 0" >> simp [wset_def, memory_def, h1] } } }
qed

theorem go_point: !i R W r z c p g h nf vf q. (g:num -> num) q = h q ==>
  memory (go i R W r z c p g nf vf) q = memory (go i R W r z c p h nf vf) q
proof
  apply instr_induct
  repeat { intro; rewrite [go_def] >> { { rewrite [vgo_memory, h1] } | { apply ago_point; assumption } | { apply wgo_point; assumption } |
    { simp [memory_cond, memory_def, UPDATE_def, h1] } |
    { note s store_point "8" "g" "h" "r 31 + x1" "r x0" "q"; simp [memory_cond, memory_def, h1] } |
    { note s store_point "8" "g" "h" "r x1 + 8 * r x2" "r x0" "q"; simp [memory_cond, memory_def, h1] } } }
qed

define alike D s u = (shed s = shed u /\ (!q. D q ==> memory s q = memory u q));

theorem alike_step: !f R W D s u. alike D s u ==> covers D R ==>
  alike D (step s f R W) (step u f R W)
proof
  intro; use mach_cases "s"; use mach_cases "u"
  unfold_at h1 [alike_def, h3, h4, shed_def, memory_def, mach_Mach_inj]
  have mem "!q. D q ==> (x4:num -> num) q = x4' q" { assumption }
  have near "agree_on R x4 x4'" { unfold [agree_on_def]; intro; apply mem; unfold_at h2 [covers_def]; apply h2; assumption }
  have e0 "x0 = (x0':num -> num)" { assumption }
  have e1 "(x1:bool) = x1'" { assumption }
  have e2 "(x2:bool) = x2'" { assumption }
  have e3 "(x3:num) = x3'" { assumption }
  have e4 "(x5:bool) = x5'" { assumption }
  have e5 "(x6:bool) = x6'" { assumption }
  rewrite [h3, h4, step_def, e0, e1, e2, e3, e4, e5]; unfold [alike_def]; split
  { apply go_local; assumption }
  { intro; apply go_point; apply mem; assumption }
qed

theorem alike_same: !D s. alike D s s
proof intro; unfold [alike_def]; simp qed

theorem alike_next: !D s t u. alike D s t ==> alike D t u ==> alike D s u
proof
  intro; unfold_at h1 [alike_def]; unfold_at h2 [alike_def]; unfold [alike_def]; split
  { rewrite [h1]; assumption }
  { intro; have a "memory s q = memory t q" { apply h3; assumption }
    have b "memory t q = memory u q" { apply h4; assumption }
    rewrite [a, b] }
qed

inductive shaken:
  (!(f:num -> instr) (R:num -> bool) (W:num -> bool) (D:num -> bool) (s:mach) (t:mach). alike D s t ==> shaken f R W D s t) /\
  (!f R W D s m t. alike D s m ==> shaken f R W D (step m f R W) t ==> shaken f R W D s t);

theorem shaken_alone: !f R W D s t. shaken f R W D s t ==> covers D R ==>
  !u. alike D u s ==> ?v. reaches f R W u v /\ alike D v t
proof
  apply shaken_induct
  { intro; exists "u"; split { apply reaches_rule1 } { apply alike_next "D" "u" "s" >> assumption } }
  { intro
    have near "alike D u m" { apply alike_next "D" "u" "s" >> assumption }
    have after "alike D (step u f R W) (step m f R W)" { apply alike_step >> assumption }
    obtain "?v. reaches f R W (step u f R W) v /\ alike D v t" { apply h2 >> assumption }
    exists "v"; split { apply reaches_rule2; assumption } { assumption } }
qed

theorem reaches_shaken: !f R W s t. reaches f R W s t ==> !D. shaken f R W D s t
proof
  apply reaches_induct
  { intro; apply shaken_rule1; apply alike_same }
  { intro; apply shaken_rule2 "f" "R" "W" "D" "s" "s" { apply alike_same } { apply h1 } }
qed

theorem reaches_apart: !f R W s t D u. reaches f R W s t ==> covers D R ==> alike D u s ==>
  ?v. reaches f R W u v /\ alike D v t
proof
  intro; apply shaken_alone "f" "R" "W" "D" "s" >> { assumption | { apply reaches_shaken; assumption } }
qed

primrec placed_on: (!m r z c p h nf vf. placed_on (Mach r z c p h nf vf) m = Mach r z c p m nf vf);

define own (R:num -> bool) (W:num -> bool) = \q. R q \/ W q;

theorem reaches_outside: !f R W s t. reaches f R W s t ==> !q. ~W q ==> memory t q = memory s q
proof
  apply reaches_induct
  { intro; simp }
  { intro; use mach_cases "s"
    have rest "memory t q = memory (step s f R W) q" { apply h1; assumption }
    note a go_memory "f x3" "R" "W" "x0" "x1" "x2" "x3" "x4" "q" "x5" "x6"
    have same "memory (go (f x3) R W x0 x1 x2 x3 x4 x5 x6) q = x4 q" { apply a; assumption }
    rewrite [rest, h3, step_def, same, memory_def] }
qed

theorem in_turn: !f R1 W1 R2 W2 s1 s2 t1 t2.
  reaches f R1 W1 s1 t1 ==> reaches f R2 W2 s2 t2 ==>
  (!q. memory s1 q = memory s2 q) ==>
  (!q. W1 q ==> ~R2 q /\ ~W2 q) ==>
  ?v. reaches f R2 W2 (placed_on s2 (memory t1)) v /\ shed v = shed t2 /\
    (!q. memory v q = if W2 q then memory t2 q else memory t1 q)
proof
  intro
  have start "alike (own R2 W2) (placed_on s2 (memory t1)) s2"
  { use mach_cases "s2"; rewrite [h5]; unfold [alike_def, placed_on_def, shed_def, memory_def]; split { simp }
    { intro; unfold_at h6 [own_def]
      have off "~(W1:num -> bool) q" { intro; have no "~R2 q /\ ~W2 q" { apply h4; assumption }; cases no; cases h6 >> absurd }
      have a "memory t1 q = memory s1 q" { apply reaches_outside "f" "R1" "W1" >> assumption }
      have b "memory s1 q = memory s2 q" { apply h3 }
      unfold_at b [h5, memory_def]; rewrite [a, h7] } }
  have wide "covers (own R2 W2) R2" { unfold [covers_def, own_def]; intro; left; assumption }
  obtain "?v. reaches f R2 W2 (placed_on s2 (memory t1)) v /\ alike (own R2 W2) v t2" { apply reaches_apart "f" "R2" "W2" "s2" >> assumption }
  have near "alike (own R2 W2) v t2" { assumption }
  have same "!q. own R2 W2 q ==> memory v q = memory t2 q" { unfold_at near [alike_def]; assumption }
  have bare "shed v = shed t2" { unfold_at near [alike_def]; assumption }
  exists "v"; conjs >> { assumption |
    { intro; cases "(W2:num -> bool) q"
      { have here "memory v q = memory t2 q" { apply same; unfold [own_def]; right; assumption }; simp [here] }
      { have kept "memory v q = memory (placed_on s2 (memory t1)) q" { apply reaches_outside "f" "R2" "W2" >> assumption }
        have given "!s m. memory (placed_on s m) q = m q" { apply mach_induct; intro; rewrite [placed_on_def, memory_def] }
        unfold_at kept [given]; simp [h7, h8] } } }
qed
