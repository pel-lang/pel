define cup (A:num -> bool) (B:num -> bool) = \p. A p \/ B p;

define nob = \p:num. F;

define seps (D1:num -> bool) (E1:num -> bool) (D2:num -> bool) (E2:num -> bool) =
  (!p. ~(D1 p /\ D2 p)) /\ (!p. ~(D1 p /\ E2 p)) /\ (!p. ~(D2 p /\ E1 p));

define star (A:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) (B:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) D E h =
  ?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ A D1 E1 h /\ B D2 E2 h;

define emp (D:num -> bool) (E:num -> bool) (h:num -> num) = (D = nob /\ E = nob);

define pure b (D:num -> bool) (E:num -> bool) (h:num -> num) = (b /\ D = nob /\ E = nob);

define onlyin (A:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) =
  !D E h g. A D E h /\ (!p. D p \/ E p ==> g p = h p) ==> A D E g;

theorem cup_comm: !A B. cup A B = cup B A
proof intro; unfold [cup_def]; ext; split >> { intro; cases h1 { right; assumption } { left; assumption } } qed

theorem cup_nob: !A. cup A nob = A
proof intro; unfold [cup_def, nob_def]; ext; simp qed

theorem nob_cup: !A. cup nob A = A
proof intro; unfold [cup_def, nob_def]; ext; simp qed

theorem cup_idem: !A. cup A A = A
proof intro; unfold [cup_def]; ext; split { intro; cases h1 >> assumption } { intro; left; assumption } qed

theorem cup_assoc: !A B C. cup (cup A B) C = cup A (cup B C)
proof intro; unfold [cup_def]; ext; split >> { intro; auto } qed

theorem cup_at: !A B p. cup A B p <=> A p \/ B p
proof intro; unfold [cup_def]; simp qed

theorem seps_comm: !D1 E1 D2 E2. seps D1 E1 D2 E2 ==> seps D2 E2 D1 E1
proof
  intro; unfold_at h1 [seps_def]; unfold [seps_def]
  have a "!p. ~((D1:num -> bool) p /\ D2 p)" { assumption }
  have b "!p. ~((D1:num -> bool) p /\ E2 p)" { assumption }
  have c "!p. ~((D2:num -> bool) p /\ E1 p)" { assumption }
  conjs
  { intro1; use a "p"; intro; have x "(D1:num -> bool) p /\ D2 p" { split >> assumption }; absurd }
  { intro1; use c "p"; assumption }
  { intro1; use b "p"; assumption }
qed

theorem seps_cupl: !D1 E1 D2 E2 D3 E3. seps (cup D1 D2) (cup E1 E2) D3 E3 <=> seps D1 E1 D3 E3 /\ seps D2 E2 D3 E3
proof intro; unfold [seps_def, cup_def]; split >> { intro; auto } qed

theorem seps_cupr: !D1 E1 D2 E2 D3 E3. seps D3 E3 (cup D1 D2) (cup E1 E2) <=> seps D3 E3 D1 E1 /\ seps D3 E3 D2 E2
proof intro; unfold [seps_def, cup_def]; split >> { intro; auto } qed

theorem seps_nob: !D E. seps nob nob D E
proof intro; unfold [seps_def, nob_def]; simp qed

theorem nob_seps: !D E. seps D E nob nob
proof intro; unfold [seps_def, nob_def]; simp qed

theorem star_comm: !A B D E h. star A B D E h ==> star B A D E h
proof
  intro; unfold_at h1 [star_def]; unfold [star_def]
  exists "D2" "E2" "D1" "E1"
  have e1 "D = cup D1 D2" { assumption }
  have e2 "E = cup E1 E2" { assumption }
  have c1 "cup D1 D2 = cup D2 D1" { apply cup_comm }
  have c2 "cup E1 E2 = cup E2 E1" { apply cup_comm }
  conjs
  { rewrite [e1, c1] }
  { rewrite [e2, c2] }
  { apply seps_comm; assumption }
  { assumption }
  { assumption }
qed

theorem star_comm_iff: !A B D E h. star A B D E h <=> star B A D E h
proof intro; split >> { intro; apply star_comm; assumption } qed

theorem star_assoc1: !A B C D E h. star (star A B) C D E h ==> star A (star B C) D E h
proof
  intro; unfold_at h1 [star_def]
  have sp "seps D1 E1 D2 E2" { assumption }
  have e1 "D = cup D1 D2" { assumption }
  have e2 "E = cup E1 E2" { assumption }
  have f1 "D1 = cup D1' D2'" { assumption }
  have f2 "E1 = cup E1' E2'" { assumption }
  unfold_at sp [f1, f2, seps_cupl]
  unfold [star_def]
  exists "D1'" "E1'" "cup D2' D2" "cup E2' E2"
  conjs
  { rewrite [e1, f1, cup_assoc] }
  { rewrite [e2, f2, cup_assoc] }
  { rewrite [seps_cupr]; split >> assumption }
  { assumption }
  { exists "D2'" "E2'" "D2" "E2"; conjs >> { assumption | simp } }
qed

theorem star_assoc: !A B C D E h. star (star A B) C D E h <=> star A (star B C) D E h
proof
  intro; split
  { intro; apply star_assoc1; assumption }
  { intro
    have s1 "star (star B C) A D E h" { apply star_comm; assumption }
    have s2 "star B (star C A) D E h" { apply star_assoc1; assumption }
    have s3 "star (star C A) B D E h" { apply star_comm; assumption }
    have s4 "star C (star A B) D E h" { apply star_assoc1; assumption }
    apply star_comm; assumption }
qed

theorem star_mono: !A A2 B D E h. (!D1 E1. A D1 E1 h ==> A2 D1 E1 h) /\ star A B D E h ==> star A2 B D E h
proof
  intro; unfold_at h2 [star_def]; unfold [star_def]
  exists "D1" "E1" "D2" "E2"
  conjs >> { assumption | { apply h1; assumption } }
qed

theorem star_left: !A B D E h. star A B D E h ==> ?D1 E1. A D1 E1 h
proof intro; unfold_at h1 [star_def]; exists "D1" "E1"; assumption qed

theorem star_right: !A B D E h. star A B D E h ==> ?D2 E2. B D2 E2 h
proof intro; unfold_at h1 [star_def]; exists "D2" "E2"; assumption qed

theorem star_emp: !A D E h. star A emp D E h <=> A D E h
proof
  intro; split
  { intro; unfold_at h1 [star_def, emp_def]
    have e1 "D = cup D1 D2" { assumption }
    have e2 "E = cup E1 E2" { assumption }
    have z1 "D2 = nob" { assumption }
    have z2 "E2 = nob" { assumption }
    rewrite [e1, e2, z1, z2, cup_nob]; assumption }
  { intro; unfold [star_def, emp_def]
    exists "D" "E" "nob" "nob"
    conjs >> { rewrite [cup_nob] | apply nob_seps | assumption | simp } }
qed

theorem star_pure: !b A D E h. star (pure b) A D E h <=> b /\ A D E h
proof
  intro; split
  { intro; unfold_at h1 [star_def, pure_def]
    have e1 "D = cup D1 D2" { assumption }
    have e2 "E = cup E1 E2" { assumption }
    have z1 "D1 = nob" { assumption }
    have z2 "E1 = nob" { assumption }
    split { assumption } { rewrite [e1, e2, z1, z2, nob_cup]; assumption } }
  { intro; unfold [star_def, pure_def]
    exists "nob" "nob" "D" "E"
    conjs >> { rewrite [nob_cup] | apply seps_nob | assumption | simp } }
qed

theorem star_local: !A B. onlyin A /\ onlyin B ==> onlyin (star A B)
proof
  intro; unfold [onlyin_def]; intro
  have la "onlyin A" { assumption }
  have lb "onlyin B" { assumption }
  unfold_at la [onlyin_def]; unfold_at lb [onlyin_def]
  have la2 "!D E h g. A D E h /\ (!p. D p \/ E p ==> (g:num -> num) p = h p) ==> A D E g" { assumption }
  have lb2 "!D E h g. B D E h /\ (!p. D p \/ E p ==> (g:num -> num) p = h p) ==> B D E g" { assumption }
  have st "star A B D E h" { assumption }
  have same "!p. D p \/ E p ==> (g:num -> num) p = h p" { assumption }
  unfold_at st [star_def]
  have e1 "D = cup D1 D2" { assumption }
  have e2 "E = cup E1 E2" { assumption }
  unfold [star_def]; exists "D1" "E1" "D2" "E2"
  conjs
  { assumption } { assumption } { assumption }
  { apply la2 "D1" "E1" "h" "g" { assumption }
    { intro1; take "w"; apply same; cases w
      { left; rewrite [e1, cup_at]; left; assumption }
      { right; rewrite [e2, cup_at]; left; assumption } } }
  { apply lb2 "D2" "E2" "h" "g" { assumption }
    { intro1; take "w"; apply same; cases w
      { left; rewrite [e1, cup_at]; right; assumption }
      { right; rewrite [e2, cup_at]; right; assumption } } }
qed

theorem pure_local: !b. onlyin (pure b)
proof intro; unfold [onlyin_def, pure_def]; intro; conjs >> assumption qed

theorem emp_local: onlyin emp
proof unfold [onlyin_def, emp_def]; intro; conjs >> assumption qed

theorem frame_mem: !A A2 G D E h g. onlyin G /\ star A G D E h /\
  (!D1 E1. A D1 E1 h ==> A2 D1 E1 g) /\ (!D1 E1 p. A D1 E1 h ==> ~D1 p ==> g p = h p) ==> star A2 G D E g
proof
  intro
  have lg "onlyin G" { assumption }
  have st "star A G D E h" { assumption }
  have ch "!D1 E1. A D1 E1 h ==> A2 D1 E1 g" { assumption }
  have co "!D1 E1 p. A D1 E1 h ==> ~D1 p ==> (g:num -> num) p = h p" { assumption }
  unfold_at lg [onlyin_def]
  have lg2 "!D E h g. G D E h /\ (!p. D p \/ E p ==> (g:num -> num) p = h p) ==> G D E g" { assumption }
  unfold_at st [star_def]
  have sp "seps D1 E1 D2 E2" { assumption }
  unfold_at sp [seps_def]
  have a1 "!p. ~(D1 p /\ D2 p)" { assumption }
  have a2 "!p. ~(D1 p /\ E2 p)" { assumption }
  have ad "A D1 E1 h" { assumption }
  unfold [star_def]; exists "D1" "E1" "D2" "E2"
  conjs
  { assumption } { assumption } { unfold [seps_def]; conjs >> assumption } { apply ch; assumption }
  { apply lg2 "D2" "E2" "h" "g" { assumption }
    { intro1; take "w"; apply co "D1" "E1" "p" { assumption }
      { cases w
        { use a1 "p"; intro; have x "D1 p /\ D2 p" { split >> assumption }; absurd }
        { use a2 "p"; intro; have x "D1 p /\ E2 p" { split >> assumption }; absurd } } } }
qed
define rng a n = \p:num. a <= p /\ p < a + n;

define rep_ro U a n s (D:num -> bool) (E:num -> bool) (h:num -> num) =
  D = nob /\ E = rng a n /\ sq_len s = n /\ reads U h a n (sq_at s);

define rep_mut U (V:num -> bool) a n s (D:num -> bool) (E:num -> bool) (h:num -> num) =
  D = rng a n /\ E = nob /\ sq_len s = n /\ reads U h a n (sq_at s) /\ (!i. i < n ==> V (a + i));

define rep_wro U a n s (D:num -> bool) (E:num -> bool) (h:num -> num) =
  D = nob /\ E = rng a (8 * n) /\ sq_len s = n /\ readq U h a n (sq_at s);

define rep_wmut U (V:num -> bool) a n s (D:num -> bool) (E:num -> bool) (h:num -> num) =
  D = rng a (8 * n) /\ E = nob /\ sq_len s = n /\ readq U h a n (sq_at s) /\ (!p. a <= p /\ p < a + 8 * n ==> V p);

define rep_num (x:num) (v:num) = pure (x = v);

define holds (A:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) h = ?D E. A D E h;

theorem rng_at: !a n p. rng a n p <=> a <= p /\ p < a + n
proof intro; unfold [rng_def]; simp qed

theorem reads_same: !U h g a n f. reads U h a n f /\ (!p. a <= p /\ p < a + n ==> g p = h p) ==> reads U g a n f
proof
  intro; unfold_at h1 [reads_def]; unfold [reads_def]
  have r "!i. i < n ==> U (a + i) /\ h (a + i) = f i" { assumption }
  have s "!p. a <= p /\ p < a + n ==> (g:num -> num) p = h p" { assumption }
  split { assumption }
  { intro
    have y "(g:num -> num) (a + i) = h (a + i)" { apply s >> arith }
    rewrite [y]; apply r; assumption }
qed

theorem readq_same: !U h g a n f. readq U h a n f /\ (!p. a <= p /\ p < a + 8 * n ==> g p = h p) ==> readq U g a n f
proof
  intro; unfold_at h1 [readq_def]; unfold [readq_def]
  have r "!i. i < n ==> load 8 h (a + 8 * i) = f i" { assumption }
  have s "!p. a <= p /\ p < a + 8 * n ==> (g:num -> num) p = h p" { assumption }
  conjs { assumption } { assumption }
  { intro
    have x "load 8 g (a + 8 * i) = load 8 h (a + 8 * i)" { apply load_same; intro; apply s >> arith }
    rewrite [x]; apply r; assumption }
qed

theorem ro_local: !U a n s. onlyin (rep_ro U a n s)
proof
  intro; unfold [onlyin_def, rep_ro_def]; intro
  have s "!p. D p \/ E p ==> (g:num -> num) p = h p" { assumption }
  have e "E = rng a n" { assumption }
  conjs { assumption } { assumption } { assumption }
  { apply reads_same "U" "h" >> { assumption | { intro; apply s; right; rewrite [e, rng_at]; split >> assumption } } }
qed

theorem mut_local: !U V a n s. onlyin (rep_mut U V a n s)
proof
  intro; unfold [onlyin_def, rep_mut_def]; intro
  have s "!p. D p \/ E p ==> (g:num -> num) p = h p" { assumption }
  have e "D = rng a n" { assumption }
  conjs { assumption } { assumption } { assumption }
  { apply reads_same "U" "h" >> { assumption | { intro; apply s; left; rewrite [e, rng_at]; split >> assumption } } }
  { assumption }
qed

theorem wro_local: !U a n s. onlyin (rep_wro U a n s)
proof
  intro; unfold [onlyin_def, rep_wro_def]; intro
  have s "!p. D p \/ E p ==> (g:num -> num) p = h p" { assumption }
  have e "E = rng a (8 * n)" { assumption }
  conjs { assumption } { assumption } { assumption }
  { apply readq_same "U" "h" >> { assumption | { intro; apply s; right; rewrite [e, rng_at]; split >> assumption } } }
qed

theorem wmut_local: !U V a n s. onlyin (rep_wmut U V a n s)
proof
  intro; unfold [onlyin_def, rep_wmut_def]; intro
  have s "!p. D p \/ E p ==> (g:num -> num) p = h p" { assumption }
  have e "D = rng a (8 * n)" { assumption }
  conjs { assumption } { assumption } { assumption }
  { apply readq_same "U" "h" >> { assumption | { intro; apply s; left; rewrite [e, rng_at]; split >> assumption } } }
  { assumption }
qed

theorem num_local: !x v. onlyin (rep_num x v)
proof intro; unfold [rep_num_def]; apply pure_local qed

theorem ro_dup: !U a n s D E h. rep_ro U a n s D E h ==> star (rep_ro U a n s) (rep_ro U a n s) D E h
proof
  intro; unfold [star_def]; exists "D" "E" "D" "E"
  have r "rep_ro U a n s D E h" { assumption }
  unfold_at r [rep_ro_def]
  have d "D = nob" { assumption }
  conjs
  { rewrite [d, cup_idem] } { rewrite [cup_idem] }
  { rewrite [d]; unfold [seps_def, nob_def]; simp } { assumption } { assumption }
qed

theorem mut_mut_apart: !U V a n s b m t D E h.
  star (rep_mut U V a n s) (rep_mut U V b m t) D E h ==> !i j. i < n ==> j < m ==> ~(a + i = b + j)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  unfold_at h1 [star_def, rep_mut_def, seps_def]
  have a1 "!p. ~(D1 p /\ D2 p)" { assumption }
  have d1 "D1 = rng a n" { assumption }
  have d2 "D2 = rng b m" { assumption }
  intro
  use a1 "a + i"
  have x "D1 (a + i) /\ D2 (a + i)" { rewrite [d1, d2, rng_at]; conjs >> arith }
  absurd
qed

theorem mut_ro_apart: !U V a n s b m t D E h.
  star (rep_mut U V a n s) (rep_ro U b m t) D E h ==> !i j. i < n ==> j < m ==> ~(a + i = b + j)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  unfold_at h1 [star_def, rep_mut_def, rep_ro_def, seps_def]
  have a1 "!p. ~(D1 p /\ E2 p)" { assumption }
  have d1 "D1 = rng a n" { assumption }
  have d2 "E2 = rng b m" { assumption }
  intro
  use a1 "a + i"
  have x "D1 (a + i) /\ E2 (a + i)" { rewrite [d1, d2, rng_at]; conjs >> arith }
  absurd
qed

theorem mut_reads: !U V a n s D E h. rep_mut U V a n s D E h ==> sq_len s = n /\ reads U h a n (sq_at s) /\ (!i. i < n ==> V (a + i))
proof intro; unfold_at h1 [rep_mut_def]; conjs >> assumption qed

theorem ro_reads: !U a n s D E h. rep_ro U a n s D E h ==> sq_len s = n /\ reads U h a n (sq_at s)
proof intro; unfold_at h1 [rep_ro_def]; conjs >> assumption qed

theorem wmut_readq: !U V a n s D E h. rep_wmut U V a n s D E h ==> sq_len s = n /\ readq U h a n (sq_at s)
proof intro; unfold_at h1 [rep_wmut_def]; conjs >> assumption qed

theorem wro_readq: !U a n s D E h. rep_wro U a n s D E h ==> sq_len s = n /\ readq U h a n (sq_at s)
proof intro; unfold_at h1 [rep_wro_def]; conjs >> assumption qed

theorem star_mut_reads: !U V a n s B D E h. star (rep_mut U V a n s) B D E h ==> reads U h a n (sq_at s)
proof intro; unfold_at h1 [star_def, rep_mut_def]; assumption qed

theorem star_ro_reads: !U a n s B D E h. star (rep_ro U a n s) B D E h ==> reads U h a n (sq_at s)
proof intro; unfold_at h1 [star_def, rep_ro_def]; assumption qed

theorem star_wmut_readq: !U V a n s B D E h. star (rep_wmut U V a n s) B D E h ==> readq U h a n (sq_at s)
proof intro; unfold_at h1 [star_def, rep_wmut_def]; assumption qed
define sq_put s i (v:num) = sq_of (sq_len s) (\j. if j = i then v else sq_at s j);

theorem sq_len_put [simp]: !s i v. sq_len (sq_put s i v) = sq_len s
proof intro; simp [sq_put_def] qed

theorem sq_at_put: !s i v j. j < sq_len s ==> sq_at (sq_put s i v) j = (if j = i then v else sq_at s j)
proof intro; unfold [sq_put_def]; simp [h1] qed

theorem mut_store: !U V a n s D E h i v. rep_mut U V a n s D E h /\ i < n ==>
  rep_mut U V a n (sq_put s i v) D E (UPDATE h (a + i) v)
proof
  intro
  have m "rep_mut U V a n s D E h" { assumption }
  unfold_at m [rep_mut_def, reads_def]
  have r "!j. j < n ==> U (a + j) /\ h (a + j) = sq_at s j" { assumption }
  have ln "sq_len s = n" { assumption }
  unfold [rep_mut_def, reads_def]
  conjs
  { assumption } { assumption } { rewrite [sq_len_put]; assumption } { assumption }
  { intro_as "j"; take "jn"
    have pj "sq_at (sq_put s i v) j = (if j = i then v else sq_at s j)" { apply sq_at_put; rewrite [ln]; assumption }
    rewrite [pj]
    cases "j = (i:num)"
    { have e "j = (i:num)" { assumption }
      have u "U (a + j) /\ h (a + j) = sq_at s j" { apply r; assumption }
      rewrite [e, update_at]; simp; apply r; rewrite [e]; assumption }
    { have ne "~(j = (i:num))" { assumption }
      have ne2 "~(a + j = a + i)" { intro; have q "j = (i:num)" { arith }; absurd }
      have o "UPDATE h (a + i) v (a + j) = h (a + j)" { apply update_same; assumption }
      rewrite [o]; simp [ne]; apply r; assumption } }
  { assumption }
qed

theorem star_store: !U V a n s B D E h i v. onlyin B /\ star (rep_mut U V a n s) B D E h /\ i < n ==>
  star (rep_mut U V a n (sq_put s i v)) B D E (UPDATE h (a + i) v)
proof
  intro
  apply frame_mem "rep_mut U V a n s" "rep_mut U V a n (sq_put s i v)" "B" "D" "E" "h" "UPDATE h (a + i) v"
  { assumption } { assumption }
  { intro; apply mut_store >> assumption }
  { intro1; intro1; intro1; take "m"; take "np"
    unfold_at m [rep_mut_def]
    have d "D1 = rng a n" { assumption }
    unfold_at np [d, rng_at]
    have ne "~(p = a + i)" { intro; have x "a <= p /\ p < a + n" { split >> arith }; absurd }
    apply update_same; assumption }
qed

theorem wmut_store: !U V a n s D E h k v. rep_wmut U V a n s D E h /\ k < n ==>
  rep_wmut U V a n (sq_put s k (word_fit v)) D E (store 8 h (a + 8 * k) v)
proof
  intro
  have m "rep_wmut U V a n s D E h" { assumption }
  unfold_at m [rep_wmut_def, readq_def]
  have r "!j. j < n ==> load 8 h (a + 8 * j) = sq_at s j" { assumption }
  have ln "sq_len s = n" { assumption }
  unfold [rep_wmut_def, readq_def]
  conjs
  { assumption } { assumption } { rewrite [sq_len_put]; assumption } { assumption } { assumption }
  { intro_as "j"; take "jn"
    have pj "sq_at (sq_put s k (word_fit v)) j = (if j = k then word_fit v else sq_at s j)" { apply sq_at_put; rewrite [ln]; assumption }
    rewrite [pj, storeq_read]
    cases "j = (k:num)"
    { have e "j = (k:num)" { assumption }; simp [e] }
    { have ne "~(j = (k:num))" { assumption }; simp [ne]; apply r; assumption } }
  { assumption }
qed

theorem star_wstore: !U V a n s B D E h k v. onlyin B /\ star (rep_wmut U V a n s) B D E h /\ k < n ==>
  star (rep_wmut U V a n (sq_put s k (word_fit v))) B D E (store 8 h (a + 8 * k) v)
proof
  intro
  apply frame_mem "rep_wmut U V a n s" "rep_wmut U V a n (sq_put s k (word_fit v))" "B" "D" "E" "h" "store 8 h (a + 8 * k) v"
  { assumption } { assumption }
  { intro; apply wmut_store >> assumption }
  { intro1; intro1; intro1; take "m"; take "np"
    unfold_at m [rep_wmut_def]
    have d "D1 = rng a (8 * n)" { assumption }
    unfold_at np [d, rng_at]
    apply storeq_frame "h" "a" "n" "k" "v" "p" >> assumption }
qed

theorem two_stores: !U V a n s b m t D E h i j x y. star (rep_mut U V a n s) (rep_mut U V b m t) D E h /\ i < n /\ j < m ==>
  star (rep_mut U V a n (sq_put s i x)) (rep_mut U V b m (sq_put t j y)) D E (UPDATE (UPDATE h (a + i) x) (b + j) y)
proof
  intro
  have s1 "star (rep_mut U V a n (sq_put s i x)) (rep_mut U V b m t) D E (UPDATE h (a + i) x)"
    { apply star_store >> { assumption | apply mut_local } }
  have s2 "star (rep_mut U V b m t) (rep_mut U V a n (sq_put s i x)) D E (UPDATE h (a + i) x)"
    { apply star_comm; assumption }
  have s3 "star (rep_mut U V b m (sq_put t j y)) (rep_mut U V a n (sq_put s i x)) D E (UPDATE (UPDATE h (a + i) x) (b + j) y)"
    { apply star_store >> { assumption | apply mut_local } }
  apply star_comm; assumption
qed

theorem wstore_const: !U V a n s B D E h v. onlyin B /\ star (rep_wmut U V a n s) B D E h /\ 1 < n ==>
  star (rep_wmut U V a n (sq_put s 1 (word_fit v))) B D E (store 8 h (a + 8) v)
proof
  intro
  have t "star (rep_wmut U V a n (sq_put s 1 (word_fit v))) B D E (store 8 h (a + 8 * 1) v)" { apply star_wstore >> assumption }
  simp_at t []; assumption
qed

theorem wstore_load: !U V a n s B D E h k v j. onlyin B /\ star (rep_wmut U V a n s) B D E h /\ k < n /\ j < n ==>
  load 8 (store 8 h (a + 8 * k) v) (a + 8 * j) = (if j = k then word_fit v else sq_at s j)
proof
  intro
  have t "star (rep_wmut U V a n (sq_put s k (word_fit v))) B D E (store 8 h (a + 8 * k) v)" { apply star_wstore >> assumption }
  have q "readq U (store 8 h (a + 8 * k) v) a n (sq_at (sq_put s k (word_fit v)))" { apply star_wmut_readq "U" "V" "a" "n" "sq_put s k (word_fit v)" "B" "D" "E"; assumption }
  have l "sq_len s = n" { have st "star (rep_wmut U V a n s) B D E h" { assumption }; unfold_at st [star_def, rep_wmut_def]; assumption }
  unfold_at q [readq_def]
  have r "!i. i < n ==> load 8 (store 8 h (a + 8 * k) v) (a + 8 * i) = sq_at (sq_put s k (word_fit v)) i" { assumption }
  have e "sq_at (sq_put s k (word_fit v)) j = (if j = k then word_fit v else sq_at s j)" { apply sq_at_put; rewrite [l]; assumption }
  have r2 "load 8 (store 8 h (a + 8 * k) v) (a + 8 * j) = sq_at (sq_put s k (word_fit v)) j" { apply r; assumption }
  rewrite [r2, e]
qed

theorem copy_step: !U V a n s b m t D E h i. star (rep_ro U a n s) (rep_mut U V b m t) D E h /\ i < n /\ i < m ==>
  star (rep_ro U a n s) (rep_mut U V b m (sq_put t i (sq_at s i))) D E (UPDATE h (b + i) (h (a + i)))
proof
  intro
  have rd "reads U h a n (sq_at s)" { apply star_ro_reads "U" "a" "n" "s" "rep_mut U V b m t" "D" "E"; assumption }
  unfold_at rd [reads_def]
  have rv "!j. j < n ==> U (a + j) /\ h (a + j) = sq_at s j" { assumption }
  have x "U (a + i) /\ h (a + i) = sq_at s i" { apply rv; assumption }
  unfold_at x []
  have v "h (a + i) = sq_at s i" { assumption }
  have c "star (rep_mut U V b m t) (rep_ro U a n s) D E h" { apply star_comm; assumption }
  have d "star (rep_mut U V b m (sq_put t i (sq_at s i))) (rep_ro U a n s) D E (UPDATE h (b + i) (sq_at s i))"
    { apply star_store >> { assumption | apply ro_local } }
  rewrite [v]; apply star_comm; assumption
qed
theorem ro_mut_holds: !U V a n s b m t h.
  holds (star (rep_ro U a n s) (rep_mut U V b m t)) h <=>
  sq_len s = n /\ reads U h a n (sq_at s) /\ sq_len t = m /\ reads U h b m (sq_at t) /\
  (!i. i < m ==> V (b + i)) /\ (!i j. i < m ==> j < n ==> ~(b + i = a + j))
proof
  intro; split
  { intro; unfold_at h1 [holds_def, star_def, rep_ro_def, rep_mut_def, seps_def]
    have a3 "!p. ~(D2 p /\ E1 p)" { assumption }
    have d2 "D2 = rng b m" { assumption }
    have e1 "E1 = rng a n" { assumption }
    conjs >> { assumption |
      { intro_as "i" "j"; take "im"; take "jn"; intro
        use a3 "b + i"
        have x "D2 (b + i) /\ E1 (b + i)" { rewrite [d2, e1, rng_at]; conjs >> arith }
        absurd } } }
  { intro
    have ap "!i j. i < m ==> j < n ==> ~(b + i = a + j)" { assumption }
    have sp "seps nob (rng a n) (rng b m) nob"
    { unfold [seps_def]; conjs
      { unfold [nob_def]; simp } { unfold [nob_def]; simp }
      { intro1; rewrite [rng_at]; intro
        have d1 "p = b + DIFF p b" { apply diff_spec; arith }
        have d2 "p = a + DIFF p a" { apply diff_spec; arith }
        have c "~(b + DIFF p b = a + DIFF p a)" { apply ap >> arith }
        arith } }
    unfold [holds_def, star_def, rep_ro_def, rep_mut_def]
    exists "rng b m" "rng a n" "nob" "rng a n" "rng b m" "nob"
    conjs >> { assumption | rewrite [nob_cup] | rewrite [cup_nob] | simp } }
qed

theorem mut_holds: !U V b m t h. holds (rep_mut U V b m t) h <=>
  sq_len t = m /\ reads U h b m (sq_at t) /\ (!i. i < m ==> V (b + i))
proof
  intro; split
  { intro; unfold_at h1 [holds_def, rep_mut_def]; conjs >> assumption }
  { intro; unfold [holds_def, rep_mut_def]; exists "rng b m" "nob"; conjs >> { assumption | simp } }
qed
theorem rng_apart: !a n b m. (!i j. i < m ==> j < n ==> ~(b + i = a + j)) ==> !p. ~(rng b m p /\ rng a n p)
proof
  intro1; intro1; intro1; intro1; take "ap"; intro1; rewrite [rng_at]; intro
  have d1 "p = b + DIFF p b" { apply diff_spec; arith }
  have d2 "p = a + DIFF p a" { apply diff_spec; arith }
  have c "~(b + DIFF p b = a + DIFF p a)" { apply ap >> arith }
  arith
qed

theorem ro_mut_mut_holds: !U V a n s b m t c k u h.
  holds (star (rep_ro U a n s) (star (rep_mut U V b m t) (rep_mut U V c k u))) h <=>
  sq_len s = n /\ reads U h a n (sq_at s) /\ sq_len t = m /\ reads U h b m (sq_at t) /\ (!i. i < m ==> V (b + i)) /\
  sq_len u = k /\ reads U h c k (sq_at u) /\ (!i. i < k ==> V (c + i)) /\
  (!i j. i < m ==> j < n ==> ~(b + i = a + j)) /\ (!i j. i < m ==> j < k ==> ~(b + i = c + j)) /\ (!i j. i < k ==> j < n ==> ~(c + i = a + j))
proof
  intro; split
  { intro; unfold_at h1 [holds_def, star_def, rep_ro_def, rep_mut_def, seps_def]
    have s5 "!p. ~(D2 p /\ E1 p)" { assumption }
    have s12 "!p. ~(D1' p /\ D2' p)" { assumption }
    have e2 "D2 = cup D1' D2'" { assumption }
    have e1 "E1 = rng a n" { assumption }
    have f1 "D1' = rng b m" { assumption }
    have f2 "D2' = rng c k" { assumption }
    conjs
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
    { intro_as "i" "j"; take "im"; take "jn"; intro
      use s5 "b + i"
      have y "D2 (b + i) /\ E1 (b + i)" { rewrite [e2, e1, f1, f2, cup_at, rng_at]; split { left; split >> arith } { split >> arith } }
      absurd }
    { intro_as "i" "j"; take "im"; take "jn"; intro
      use s12 "b + i"
      have y "D1' (b + i) /\ D2' (b + i)" { rewrite [f1, f2, rng_at]; split { split >> arith } { split >> arith } }
      absurd }
    { intro_as "i" "j"; take "im"; take "jn"; intro
      use s5 "c + i"
      have y "D2 (c + i) /\ E1 (c + i)" { rewrite [e2, e1, f1, f2, cup_at, rng_at]; split { right; split >> arith } { split >> arith } }
      absurd } }
  { intro
    have ba "!p. ~(rng b m p /\ rng a n p)" { apply rng_apart; assumption }
    have bc "!p. ~(rng b m p /\ rng c k p)" { apply rng_apart; assumption }
    have ca "!p. ~(rng c k p /\ rng a n p)" { apply rng_apart; assumption }
    have so "seps nob (rng a n) (cup (rng b m) (rng c k)) (cup nob nob)"
      { unfold [seps_def]; conjs
        { unfold [nob_def]; simp } { unfold [nob_def]; simp }
        { intro1; rewrite [cup_at]; intro; cases "rng b m p"
          { use ba "p"; have x "rng b m p /\ rng a n p" { split >> assumption }; absurd }
          { have q "rng c k p" { close }; use ca "p"; have x "rng c k p /\ rng a n p" { split >> assumption }; absurd } } }
    have si "seps (rng b m) nob (rng c k) nob"
      { unfold [seps_def]; conjs
        { assumption } { unfold [nob_def]; simp } { unfold [nob_def]; simp } }
    unfold [holds_def, star_def, rep_ro_def, rep_mut_def]
    exists "cup (rng b m) (rng c k)" "rng a n" "nob" "rng a n" "cup (rng b m) (rng c k)" "cup nob nob"
    conjs >> { assumption | rewrite [nob_cup] | rewrite [cup_nob] | { exists "rng b m" "nob" "rng c k" "nob"; conjs >> { assumption | simp } } | simp } }
qed

theorem mut_mut_holds: !U V b m t c k u h.
  holds (star (rep_mut U V b m t) (rep_mut U V c k u)) h <=>
  sq_len t = m /\ reads U h b m (sq_at t) /\ (!i. i < m ==> V (b + i)) /\
  sq_len u = k /\ reads U h c k (sq_at u) /\ (!i. i < k ==> V (c + i)) /\
  (!i j. i < m ==> j < k ==> ~(b + i = c + j))
proof
  intro; split
  { intro; unfold_at h1 [holds_def, star_def, rep_mut_def, seps_def]
    have s1 "!p. ~(D1 p /\ D2 p)" { assumption }
    have f1 "D1 = rng b m" { assumption }
    have f2 "D2 = rng c k" { assumption }
    conjs >> { assumption |
      { intro_as "i" "j"; take "im"; take "jn"; intro
        use s1 "b + i"
        have y "D1 (b + i) /\ D2 (b + i)" { rewrite [f1, f2, rng_at]; split { split >> arith } { split >> arith } }
        absurd } } }
  { intro
    have bc "!p. ~(rng b m p /\ rng c k p)" { apply rng_apart; assumption }
    have si "seps (rng b m) nob (rng c k) nob"
      { unfold [seps_def]; conjs
        { assumption } { unfold [nob_def]; simp } { unfold [nob_def]; simp } }
    unfold [holds_def, star_def, rep_mut_def]
    exists "cup (rng b m) (rng c k)" "cup nob nob" "rng b m" "nob" "rng c k" "nob"
    conjs >> { assumption | simp } }
qed
define withf n (M:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool)
  (G:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (Q:num -> (num -> num) -> bool) =
  ?D E. G D E h /\ (!p. D p \/ E p ==> ~M r p /\ ~(r 31 <= p + n /\ p < r 31)) /\
    Z U V r h (\v h1. G D E h1 ==> Q v h1);

theorem meets_frame: !f q n M Z G. onlyin G /\ meets f q n M Z ==> meets f q n M (withf n M Z G)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro
  have lg "onlyin G" { assumption }
  have mt "meets f q n M Z" { assumption }
  unfold_at lg [onlyin_def]
  have lg2 "!D E h g. G D E h /\ (!p. D p \/ E p ==> (g:num -> num) p = h p) ==> G D E g" { assumption }
  unfold_at mt [meets_def]
  have mt2 "!R W r z c h (Q:num -> (num -> num) -> bool). fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==> ?k z1 c1 h1. reaches f R W (Mach r z c q h) (Mach k z1 c1 (r 30) h1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p)" { assumption }
  unfold [meets_def]; intro
  have wf "withf n M Z G (safe R r n) (safe W r n) r h Q" { assumption }; unfold_at wf [withf_def]
  have gh "G D E h" { assumption }
  have ds "!p. D p \/ E p ==> ~M r p /\ ~(r 31 <= p + n /\ p < r 31)" { assumption }
  have ex "?k z1 c1 h1. reaches f R W (Mach r z c q h) (Mach k z1 c1 (r 30) h1) /\ (G D E h1 ==> Q (k 0) h1) /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p)"
    { apply mt2 "R" "W" "r" "z" "c" "h" "\v h1. G D E h1 ==> Q v h1" >> assumption }
  unfold_at ex []
  have fr "!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p" { assumption }
  have post "G D E h1 ==> Q (k 0) h1" { assumption }
  have gh1 "G D E h1"
    { apply lg2 "D" "E" "h" "h1" { assumption }
      { intro1; take "w"; have x "~M r p /\ ~(r 31 <= p + n /\ p < r 31)" { apply ds; assumption }
        unfold_at x []; apply fr >> assumption } }
  exists "k" "z1" "c1" "h1"
  conjs >> { assumption | { apply post; assumption } }
qed

theorem star_apart: !A G D E h. star A G D E h ==> ?D1 E1 D2 E2. A D1 E1 h /\ G D2 E2 h /\ (!p. D2 p \/ E2 p ==> ~D1 p)
proof
  intro; unfold_at h1 [star_def, seps_def]
  have a1 "!p. ~(D1 p /\ D2 p)" { assumption }
  have a2 "!p. ~(D1 p /\ E2 p)" { assumption }
  exists "D1" "E1" "D2" "E2"
  conjs >> { assumption |
    { intro1; take "w"; intro; cases w
      { use a1 "p"; have x "D1 p /\ D2 p" { split >> assumption }; absurd }
      { use a2 "p"; have x "D1 p /\ E2 p" { split >> assumption }; absurd } } }
qed

theorem meets_weaken: !f q n M Z Z2. meets f q n M Z /\ (!U V r h Q. Z2 U V r h Q ==> Z U V r h Q) ==> meets f q n M Z2
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro
  have mt "meets f q n M Z" { assumption }
  have w "!U V r h (Q:num -> (num -> num) -> bool). Z2 U V r h Q ==> Z U V r h Q" { assumption }
  unfold_at mt [meets_def]
  have mt2 "!R W r z c h (Q:num -> (num -> num) -> bool). fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==> ?k z1 c1 h1. reaches f R W (Mach r z c q h) (Mach k z1 c1 (r 30) h1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p)" { assumption }
  unfold [meets_def]; intro
  apply mt2 >> { assumption | { apply w; assumption } }
qed

theorem star_parts: !A G D E h. star A G D E h ==> ?D1 E1 D2 E2. A D1 E1 h /\ G D2 E2 h /\
  (!p. D2 p \/ E2 p ==> ~D1 p) /\ (!p. D2 p \/ E2 p ==> D p \/ E p)
proof
  intro; unfold_at h1 [star_def, seps_def]
  have a1 "!p. ~(D1 p /\ D2 p)" { assumption }
  have a2 "!p. ~(D1 p /\ E2 p)" { assumption }
  have e1 "D = cup D1 D2" { assumption }
  have e2 "E = cup E1 E2" { assumption }
  exists "D1" "E1" "D2" "E2"
  conjs
  { assumption } { assumption }
  { intro1; take "w"; intro; cases w
      { use a1 "p"; have x "D1 p /\ D2 p" { split >> assumption }; absurd }
      { use a2 "p"; have x "D1 p /\ E2 p" { split >> assumption }; absurd } }
  { intro1; take "w"; rewrite [e1, e2, cup_at]; cases w
      { left; right; assumption } { right; right; assumption } }
qed
