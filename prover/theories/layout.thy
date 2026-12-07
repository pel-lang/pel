datatype piece = Ro num num seq | Mu num num seq | Wro num num seq | Wmu num num seq;

datatype pieces = Pend | Pcons piece pieces;

primrec rep_one:
  (!a n s U V D E h. rep_one (Ro a n s) U V D E h <=> rep_ro U a n s D E h) /\
  (!a n s U V D E h. rep_one (Mu a n s) U V D E h <=> rep_mut U V a n s D E h) /\
  (!a n s U V D E h. rep_one (Wro a n s) U V D E h <=> rep_wro U a n s D E h) /\
  (!a n s U V D E h. rep_one (Wmu a n s) U V D E h <=> rep_wmut U V a n s D E h);

primrec stars:
  (!U V D E h. stars Pend U V D E h <=> emp D E h) /\
  (!x xs U V D E h. stars (Pcons x xs) U V D E h <=> star (rep_one x U V) (stars xs U V) D E h);

primrec mutable:
  (!a n s. mutable (Ro a n s) <=> F) /\ (!a n s. mutable (Mu a n s) <=> T) /\
  (!a n s. mutable (Wro a n s) <=> F) /\ (!a n s. mutable (Wmu a n s) <=> T);

primrec pbase:
  (!a n s. pbase (Ro a n s) = a) /\ (!a n s. pbase (Mu a n s) = a) /\
  (!a n s. pbase (Wro a n s) = a) /\ (!a n s. pbase (Wmu a n s) = a);

primrec plen:
  (!a n s. plen (Ro a n s) = n) /\ (!a n s. plen (Mu a n s) = n) /\
  (!a n s. plen (Wro a n s) = 8 * n) /\ (!a n s. plen (Wmu a n s) = 8 * n);

primrec pok:
  (!a n s U V h. pok (Ro a n s) U V h <=> sq_len s = n /\ reads U h a n (sq_at s)) /\
  (!a n s U V h. pok (Mu a n s) U V h <=> sq_len s = n /\ reads U h a n (sq_at s) /\ (!i. i < n ==> V (a + i))) /\
  (!a n s U V h. pok (Wro a n s) U V h <=> sq_len s = n /\ readq U h a n (sq_at s)) /\
  (!a n s U V h. pok (Wmu a n s) U V h <=> sq_len s = n /\ readq U h a n (sq_at s) /\ (!p. a <= p /\ p < a + 8 * n ==> V p));

define foot_d x = if mutable x then rng (pbase x) (plen x) else nob;

define foot_e x = if mutable x then nob else rng (pbase x) (plen x);

define afar a n b m = !i j. i < n ==> j < m ==> ~(a + i = b + j);

define sunder x y = if mutable x then afar (pbase x) (plen x) (pbase y) (plen y) else (if mutable y then afar (pbase y) (plen y) (pbase x) (plen x) else T);

primrec feet_d: feet_d Pend = nob /\ (!x xs. feet_d (Pcons x xs) = cup (foot_d x) (feet_d xs));

primrec feet_e: feet_e Pend = nob /\ (!x xs. feet_e (Pcons x xs) = cup (foot_e x) (feet_e xs));

primrec all_ok:
  (!U V h. all_ok Pend U V h <=> T) /\
  (!x xs U V h. all_ok (Pcons x xs) U V h <=> pok x U V h /\ all_ok xs U V h);

primrec sunders: (!x. sunders Pend x <=> T) /\ (!x y ys. sunders (Pcons y ys) x <=> sunder x y /\ sunders ys x);

primrec spread: (spread Pend <=> T) /\ (!x xs. spread (Pcons x xs) <=> sunders xs x /\ spread xs);

theorem one_iff: !x U V D E h. rep_one x U V D E h <=> D = foot_d x /\ E = foot_e x /\ pok x U V h
proof
  apply piece_induct
  { intro; unfold [rep_one_def, rep_ro_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, pok_def]; simp }
  { intro; unfold [rep_one_def, rep_mut_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, pok_def]; simp }
  { intro; unfold [rep_one_def, rep_wro_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, pok_def]; simp }
  { intro; unfold [rep_one_def, rep_wmut_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, pok_def]; simp }
qed

theorem rng_far: !a n b m. (!p. ~(rng a n p /\ rng b m p)) <=> afar a n b m
proof
  intro; unfold [afar_def]; split
  { intro; intro; have t "~(rng a n (a + i) /\ rng b m (a + i))" { apply h1 }
    have x "rng a n (a + i) /\ rng b m (a + i)" { rewrite [rng_at]; conjs >> arith }
    absurd }
  { intro; intro; unfold_at h2 [rng_at]; unfold_at h3 [rng_at]
    have d1 "p = a + DIFF p a" { apply diff_spec; arith }
    have d2 "p = b + DIFF p b" { apply diff_spec; arith }
    have c "~(a + DIFF p a = b + DIFF p b)" { apply h1 >> arith }
    arith }
qed

theorem seps_mm: !A B. seps A nob B nob <=> (!p. ~(A p /\ B p))
proof intro; unfold [seps_def, nob_def]; simp qed

theorem seps_mr: !A B. seps A nob nob B <=> (!p. ~(A p /\ B p))
proof intro; unfold [seps_def, nob_def]; simp qed

theorem seps_rm: !A B. seps nob A B nob <=> (!p. ~(B p /\ A p))
proof intro; unfold [seps_def, nob_def]; simp qed

theorem seps_rr: !A B. seps nob A nob B <=> T
proof intro; unfold [seps_def, nob_def]; simp qed

theorem seps_clear: !x y. seps (foot_d x) (foot_e x) (foot_d y) (foot_e y) <=> sunder x y
proof
  intro; unfold [foot_d_def, foot_e_def, sunder_def]
  cases "mutable x"
  { cases "mutable y"
    { simp []; rewrite [seps_mm, rng_far] }
    { simp []; rewrite [seps_mr, rng_far] } }
  { cases "mutable y"
    { simp []; rewrite [seps_rm, rng_far] }
    { simp []; rewrite [seps_rr] } }
qed

theorem seps_list: !ys x. seps (foot_d x) (foot_e x) (feet_d ys) (feet_e ys) <=> sunders ys x
proof
  apply pieces_induct
  { intro; rewrite [feet_d_def, feet_e_def, sunders_def]; simp [nob_seps] }
  { intro; rewrite [feet_d_def, feet_e_def, sunders_def, seps_cupr, seps_clear, h1] }
qed

theorem stars_iff: !xs U V D E h. stars xs U V D E h <=> D = feet_d xs /\ E = feet_e xs /\ all_ok xs U V h /\ spread xs
proof
  apply pieces_induct
  { intro; rewrite [stars_def, emp_def, feet_d_def, feet_e_def, all_ok_def, spread_def]; simp }
  { intro; rewrite [stars_def, feet_d_def, feet_e_def, all_ok_def, spread_def]; split
    { intro; unfold_at h2 [star_def, one_iff, h1]
      have e1 "D = cup D1 D2" { assumption }
      have e2 "E = cup E1 E2" { assumption }
      have f1 "D1 = foot_d x0" { assumption }
      have f2 "E1 = foot_e x0" { assumption }
      have g1 "D2 = feet_d x1" { assumption }
      have g2 "E2 = feet_e x1" { assumption }
      have sp "seps D1 E1 D2 E2" { assumption }
      unfold_at sp [f1, f2, g1, g2, seps_list]
      conjs >> { { rewrite [e1, f1, g1] } | { rewrite [e2, f2, g2] } | assumption } }
    { intro; unfold [star_def, one_iff, h1]
      exists "foot_d x0" "foot_e x0" "feet_d x1" "feet_e x1"
      conjs >> { assumption | { rewrite [seps_list]; assumption } | simp } } }
qed

theorem holds_stars: !xs U V h. holds (stars xs U V) h <=> all_ok xs U V h /\ spread xs
proof
  intro; unfold [holds_def, stars_iff]; split
  { intro; conjs >> assumption }
  { intro; exists "feet_d xs" "feet_e xs"; conjs >> { simp | assumption } }
qed

theorem stars_foot: !xs U V D E h. stars xs U V D E h ==> D = feet_d xs
proof intro; unfold_at h1 [stars_iff]; assumption qed

theorem stars_nil: !U V. stars Pend U V = emp
proof intro; ext; ext; ext; rewrite [stars_def] qed

theorem stars_cons: !x xs U V. stars (Pcons x xs) U V = star (rep_one x U V) (stars xs U V)
proof intro; ext; ext; ext; rewrite [stars_def] qed

theorem one_onlyin: !x U V. onlyin (rep_one x U V)
proof
  apply piece_induct
  { intro; have e "rep_one (Ro x0 x1 x2) U V = rep_ro U x0 x1 x2" { ext; ext; ext; rewrite [rep_one_def] }; rewrite [e]; apply ro_local }
  { intro; have e "rep_one (Mu x0 x1 x2) U V = rep_mut U V x0 x1 x2" { ext; ext; ext; rewrite [rep_one_def] }; rewrite [e]; apply mut_local }
  { intro; have e "rep_one (Wro x0 x1 x2) U V = rep_wro U x0 x1 x2" { ext; ext; ext; rewrite [rep_one_def] }; rewrite [e]; apply wro_local }
  { intro; have e "rep_one (Wmu x0 x1 x2) U V = rep_wmut U V x0 x1 x2" { ext; ext; ext; rewrite [rep_one_def] }; rewrite [e]; apply wmut_local }
qed

theorem stars_onlyin: !xs U V. onlyin (stars xs U V)
proof
  apply pieces_induct
  { intro; rewrite [stars_nil]; apply emp_local }
  { intro; rewrite [stars_cons]; apply star_local; { apply one_onlyin } { apply h1 } }
qed

theorem ex_iff: !(P:'a -> bool) Q. (!x. P x <=> Q x) ==> ((?x. P x) <=> (?x. Q x))
proof
  intro; split
  { intro; exists "x"; have e "(P:'a -> bool) x <=> Q x" { apply h1 }; simp_at e [h2]; assumption }
  { intro; exists "x"; have e "(P:'a -> bool) x <=> Q x" { apply h1 }; rewrite [e]; assumption }
qed

define stars_ok xs U V (h:num -> num) = (all_ok xs U V h /\ spread xs);

define also (P:(num -> num) -> bool) (G:(num -> num) -> bool) x ys (h:num -> num) = (P h /\ G h /\ sunders ys x);

theorem stars_feet: !xs U V D E h. stars xs U V D E h <=> D = feet_d xs /\ E = feet_e xs /\ stars_ok xs U V h
proof intro; unfold [stars_iff, stars_ok_def]; split >> { intro; conjs >> assumption } qed

theorem star_feet: !A x P B ys G. (!D E h. A D E h <=> D = foot_d x /\ E = foot_e x /\ P h) /\ (!D E h. B D E h <=> D = feet_d ys /\ E = feet_e ys /\ G h) ==>
  (!D E h. star A B D E h <=> D = feet_d (Pcons x ys) /\ E = feet_e (Pcons x ys) /\ also P G x ys h)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro
  have fa "!D E h. A D E h <=> D = foot_d x /\ E = foot_e x /\ P h" { assumption }
  have fb "!D E h. B D E h <=> D = feet_d ys /\ E = feet_e ys /\ G h" { assumption }
  intro; unfold [star_def, fa, fb, also_def, feet_d_def, feet_e_def]; split
  { intro
    have e1 "D = cup D1 D2" { assumption }
    have e2 "E = cup E1 E2" { assumption }
    have f1 "D1 = foot_d x" { assumption }
    have f2 "E1 = foot_e x" { assumption }
    have g1 "D2 = feet_d ys" { assumption }
    have g2 "E2 = feet_e ys" { assumption }
    have sp "seps D1 E1 D2 E2" { assumption }
    unfold_at sp [f1, f2, g1, g2, seps_list]
    conjs >> { { rewrite [e1, f1, g1] } | { rewrite [e2, f2, g2] } | assumption } }
  { intro
    exists "foot_d x" "foot_e x" "feet_d ys" "feet_e ys"
    conjs >> { assumption | { rewrite [seps_list]; assumption } | simp } }
qed

theorem holds_feet: !xs A P h. (!D E h. A D E h <=> D = feet_d xs /\ E = feet_e xs /\ P h) ==> (holds A h <=> P h)
proof
  intro1; intro1; intro1; intro1; intro
  have fa "!D E h. A D E h <=> D = feet_d xs /\ E = feet_e xs /\ P h" { assumption }
  unfold [holds_def, fa]; split
  { intro; assumption }
  { intro; exists "feet_d xs" "feet_e xs"; conjs >> { assumption | simp } }
qed

theorem holds_pure: !b A h. holds (star (pure b) A) h <=> b /\ holds A h
proof intro; unfold [holds_def, star_pure]; split { intro; conjs { assumption } { exists "D" "E"; assumption } } { intro; exists "D" "E"; conjs >> assumption } qed

theorem holds_right: !A B h. holds (star A B) h ==> holds B h
proof intro; unfold_at h1 [holds_def]; have r "?D2 E2. B D2 E2 h" { apply star_right "A" "B" "D" "E" "h"; assumption }; unfold [holds_def]; assumption qed

theorem holds_left: !A B h. holds (star A B) h ==> holds A h
proof intro; unfold_at h1 [holds_def]; have r "?D1 E1. A D1 E1 h" { apply star_left "A" "B" "D" "E" "h"; assumption }; unfold [holds_def]; assumption qed
