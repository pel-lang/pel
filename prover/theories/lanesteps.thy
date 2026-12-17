define vbytes s i = \j. sq_at s (i + j);

define vequal (a:num -> num) b = \j. if a j = b j then 255 else 0;

define vlane_one (n:num) = \(j:num). if j = 0 then n else 0;

theorem lane_load: !xs k a n s i U V D E h R W.
  stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==>
  rwperm R W D E ==> i + 16 <= n ==> !j. j < 16 ==>
  WADD (a + i) j = a + (i + j) /\ R (WADD (a + i) j) /\ h (WADD (a + i) j) = sq_at s (i + j)
proof
  intro
  have rd "a + n < WORD /\ (D (a + (i + j)) \/ E (a + (i + j))) /\ h (a + (i + j)) = sq_at s (i + j)" {
    apply stars_rd "xs" "k" "a" "n" "s" "i + j" "U" "V" "D" "E" "h" >> { assumption | arith } }
  cases rd
  have ad "WADD (a + i) j = a + (i + j)" { apply wadd_small >> arith }
  rewrite [ad]; conjs >> { simp | assumption | { apply perm_read "R" "W" "D" "E" >> assumption } }
qed

theorem cs_vload: !k a n s i p1 f p t b x r z c xs U V Q. f p = Vector (Vldr 16 t b x) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 16 <= n ==>
  tri f (cst p1 (setv r t (vbytes s i)) z c (stars xs U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go "f" "p" "Vector (Vldr 16 t b x)" "r" "z" "c" "stars xs U V" "p1" "setv r t (vbytes s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" {
      apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases rd; arith } } }
    have rr "!j. j < 16 ==> WADD (a + i) j = a + (i + j) /\ R (WADD (a + i) j) /\ h (WADD (a + i) j) = sq_at s (i + j)" {
      apply lane_load "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" "R" "W" >> assumption }
    have ok "(!j. j < 16 ==> R (WADD (a + i) j)) <=> T" {
      split >> intro { simp } { note e rr "j"; cases e; assumption } }
    have same "setv r t (\j. if j < 16 then h (WADD (a + i) j) else 0) = setv r t (vbytes s i)" {
      apply setv_same; intro
      have lt "i' < 16" { assumption }
      have tru "i' < 16 <=> T" { simp }; note e rr "i'"; cases e; rewrite [vbytes_def, tru, cond_true]; assumption }
    exists "h" "nf" "vf"
    rewrite [go_def, vgo_def, ad, ok, cond_true, same, h2]
    conjs >> { assumption | { intro; simp } } } }
qed

theorem cs_vceq: !p1 f p d n m r z c A Q. f p = Vector (Vceq d n m) ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (vequal (lanes r n) (lanes r m))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vector (Vceq d n m)" "r" "z" "c" "A" "p1" "setv r d (vequal (lanes r n) (lanes r m))" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | { intro; exists "h" "nf" "vf"; simp [go_def, vgo_def, vequal_def, h2] } }
qed

theorem cs_vminv: !p1 f p d n r z c A Q. f p = Vector (Vminv d n) ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (vlane_one (MINV (lanes r n)))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vector (Vminv d n)" "r" "z" "c" "A" "p1" "setv r d (vlane_one (MINV (lanes r n)))" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | { intro; exists "h" "nf" "vf"; simp [go_def, vgo_def, vlane_one_def, h2] } }
qed

theorem cs_vmov: !p1 f p d n r z c A Q. f p = Vector (Vmov d n) ==> WADD p 4 = p1 ==>
  tri f (cst p1 (UPDATE r d (lanes r n 0)) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vector (Vmov d n)" "r" "z" "c" "A" "p1" "UPDATE r d (lanes r n 0)" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | { intro; exists "h" "nf" "vf"; simp [go_def, vgo_def, h2] } }
qed

theorem abi_lane: !k r d f. d < 8 ==> abi k r ==> abi (setv k d f) r
proof
  intro; unfold_at h2 [abi_def]; unfold [abi_def]; intro
  have other "setv k d f y = k y"
    { apply setv_other; cases h3 { left; arith } { right; arith } }
  rewrite [other]; apply h2; assumption
qed

theorem lane_low [simp]: !r t f y. y < 64 ==> setv r t f y = r y
proof intro; apply setv_low; assumption qed

theorem lane_first [simp]: !r t f. lanes (setv r t f) t 0 = f 0
proof intro; apply setv_lane; simp qed

theorem lane_minimum [simp]: !r t f. MINV (lanes (setv r t f) t) = MINV f
proof intro; simp [MINV_def, setv_lane] qed

theorem lane_zero [simp]: !n. vlane_one n 0 = n
proof intro; simp [vlane_one_def] qed

theorem lane_beside: !r t f i d. i < 16 ==> ~(t = d) ==> lanes (setv r t f) d i = lanes r d i
proof
  intro; unfold [lanes_def, slice_def]
  apply setv_other; cases "t < d" { right; arith } { left; arith }
qed

theorem lane_range: !P i. (!j. j < 16 ==> P (i + j)) <=> (!j. i <= j /\ j < i + 16 ==> P j)
proof
  intro; split
  { intro
    have e "j = i + DIFF j i" { apply diff_spec; assumption }
    have r "i + DIFF j i = j" { arith }; have p "P (i + DIFF j i)" { apply h1; arith }; unfold_at p [r]; assumption }
  { intro; apply h1 >> arith }
qed

theorem lane_eq_zero: !f g j. ~(vequal f g j = 0) <=> f j = g j
proof
  intro
  cases "f (j:num) = g j"
  { have e "f j = g j <=> T" { simp }; rewrite [vequal_def, e, cond_true]; simp }
  { have e "f j = g j <=> F" { simp }; rewrite [vequal_def, e, cond_false]; simp }
qed

theorem lane_valid [simp]: !s i. ~(MINV (vbytes s i) = 0) <=> (!j. i <= j /\ j < i + 16 ==> ~(sq_at s j = 0))
proof
  intro
  note a lane_range "\j. ~(sq_at s j = 0)" "i"
  rewrite [minv_zero, vbytes_def, a]
qed

theorem lane_equal [simp]: !s t i. ~(MINV (vequal (vbytes s i) (vbytes t i)) = 0) <=> (!j. i <= j /\ j < i + 16 ==> sq_at s j = sq_at t j)
proof
  intro
  note a lane_range "\j. sq_at s j = sq_at t j" "i"
  rewrite [minv_zero, lane_eq_zero, vbytes_def, a]
qed

define lane_clip (v:num -> num) = \j. if j < 16 then v j else 0;

define lane_read r d = lane_clip (lanes r d);

define lane_and (x:num -> num) y = \j. MIN (x j) (y j);

theorem cs_vmin: !p1 f p d n m r z c A Q. f p = Vector (Vmin d n m) ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (lane_and (lanes r n) (lanes r m))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Vector (Vmin d n m)" "r" "z" "c" "A" "p1" "setv r d (lane_and (lanes r n) (lanes r m))" "z" "c" "A" >>
    { assumption | { simp [tame_def] } | { intro; exists "h" "nf" "vf"; simp [go_def, vgo_def, lane_and_def, h2] } }
qed

theorem lane_read_written [simp]: !r t f. lane_read (setv r t f) t = lane_clip f
proof
  intro; apply ext_eq; intro
  cases "x < 16"
  { have e "x < 16 <=> T" { simp }; rewrite [lane_read_def, lane_clip_def, e, cond_true]; apply setv_lane; assumption }
  { have e "x < 16 <=> F" { simp }; rewrite [lane_read_def, lane_clip_def, e, cond_false] }
qed

theorem lane_read_other [simp]: !r t f d. ~(t = d) ==> lane_read (setv r t f) d = lane_read r d
proof
  intro; apply ext_eq; intro
  cases "x < 16"
  { have e "x < 16 <=> T" { simp }; rewrite [lane_read_def, lane_clip_def, e, cond_true]; apply lane_beside >> assumption }
  { have e "x < 16 <=> F" { simp }; rewrite [lane_read_def, lane_clip_def, e, cond_false] }
qed

theorem lane_cmp [simp]: !r d n m.
  setv r d (vequal (lanes r n) (lanes r m)) = setv r d (vequal (lane_read r n) (lane_read r m))
proof intro; apply setv_same; intro; simp [vequal_def, lane_read_def, lane_clip_def] qed

theorem lane_and_eq [simp]: !r d n m.
  setv r d (lane_and (lanes r n) (lanes r m)) = setv r d (lane_and (lane_read r n) (lane_read r m))
proof intro; apply setv_same; intro; simp [lane_and_def, lane_read_def, lane_clip_def] qed

theorem lane_cmp_min [simp]: !a b. MINV (vequal (lane_clip a) (lane_clip b)) = MINV (vequal a b)
proof intro; simp [MINV_def, vequal_def, lane_clip_def] qed

theorem lane_and_min [simp]: !a b. ~(MINV (lane_and (lane_clip a) (lane_clip b)) = 0) <=> ~(MINV a = 0) /\ ~(MINV b = 0)
proof
  intro; rewrite [minv_zero, lane_and_def, min_zero, nnf_not_or]
  split
  { intro; split >> intro >> {
    { note p h1 "j"; cases p; have e "j < 16 <=> T" { simp }; unfold_at h4 [lane_clip_def, e, cond_true]; unfold_at h5 [lane_clip_def, e, cond_true]; absurd } } }
  { intro; have e "j < 16 <=> T" { simp }; rewrite [lane_clip_def, e, cond_true]; split { apply h1; assumption } { apply h2; assumption } }
qed
