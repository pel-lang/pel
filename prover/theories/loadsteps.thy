theorem transfer_perm: !D E R W. rperm (cup D E) R W D E <=> rwperm R W D E
proof
  intro1; intro1; intro1; intro1
  split
  { intro
    have a "rperm (cup D E) R W D E" { assumption }
    unfold [rwperm_def]; split
    { intro; split
      { apply rperm_read "cup D E" "R" "W" "D" "E" >> { assumption | { rewrite [cup_at]; left; assumption } | { left; assumption } } }
      { apply rperm_write "cup D E" "R" "W" "D" "E" >> assumption } }
    { intro; apply rperm_read "cup D E" "R" "W" "D" "E" >> { assumption | { rewrite [cup_at]; right; assumption } | { right; assumption } } } }
  { intro
    have a "rwperm R W D E" { assumption }
    unfold [rperm_def]; split
    { unfold_at a [rwperm_def]; unfold [rwperm_def, cup_def]; auto }
    { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { unfold_at h2 [cup_def]; assumption } } } }
qed

theorem transfer_state: !p r z c xs U V s K D E R W.
  cst p r z c (stars xs U V) s K D E ==>
  (rperm (cup (feet_d xs) (feet_e xs)) R W D E <=> rwperm R W D E)
proof
  intro
  unfold_at h1 [cst_def]; cases h1
  have d "D = feet_d xs" { apply stars_foot "xs" "U" "V" "D" "E" "memory s"; assumption }
  have e "E = feet_e xs" { apply stars_feet_e "xs" "U" "V" "D" "E" "memory s"; assumption }
  rewrite [d, e, transfer_perm]
qed

theorem transfer_tri: !f p r z c xs U V Q.
  tri f (cst p r z c (stars xs U V)) Q <=>
  rtri f (cup (feet_d xs) (feet_e xs)) (cst p r z c (stars xs U V)) Q
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  split
  { intro; unfold [rtri_def]; intro
    have same "rperm (cup (feet_d xs) (feet_e xs)) R W D E <=> rwperm R W D E"
      { apply transfer_state "p" "r" "z" "c" "xs" "U" "V" "s" "K"; assumption }
    have allowed "rperm (cup (feet_d xs) (feet_e xs)) R W D E" { assumption }
    unfold_at allowed [same]
    apply tri_at "f" "cst p r z c (stars xs U V)" >> assumption }
  { intro; unfold [tri_def]; intro
    have same "rperm (cup (feet_d xs) (feet_e xs)) R W D E <=> rwperm R W D E"
      { apply transfer_state "p" "r" "z" "c" "xs" "U" "V" "s" "K"; assumption }
    apply tri_at_r "cup (feet_d xs) (feet_e xs)" "f" "cst p r z c (stars xs U V)" >> { assumption | assumption | assumption | { rewrite [same]; assumption } } }
qed

theorem transfer_at: !xs k a n s i.
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> i < n ==>
  cup (feet_d xs) (feet_e xs) (a + i)
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Mu a n s \/ pnth Pend k = Ro a n s" { assumption }; unfold_at e [pnth_def]; simp_at h3 []; arith }
  { intro
    have q "pnth (Pcons x0 x1) k = Mu a n s \/ pnth (Pcons x0 x1) k = Ro a n s" { assumption }
    rewrite [cup_at, feet_d_def, feet_e_def, cup_at]
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Mu a n s \/ x0 = Ro a n s" { simp_at q [pnth_def, k0]; assumption }
      cases pk
      { have m "x0 = Mu a n s" { assumption }; left; left; simp [m, foot_d_def, mutable_def, pbase_def, plen_def, rng_def]; arith }
      { have m "x0 = Ro a n s" { assumption }; right; left; simp [m, foot_e_def, mutable_def, pbase_def, plen_def, rng_def]; arith } }
    { have k0 "~(k = 0)" { assumption }
      have mid "cup (feet_d x1) (feet_e x1) (a + i)"
        { apply h1 "DIFF k 1" "a" "n" "s" "i" >> { { simp_at q [pnth_def, k0]; assumption } | assumption } }
      unfold_at mid [cup_def]; auto } }
qed

theorem transfer_imm: !sz kd t b d a i R W r z c p h nf vf.
  r b + d = a + i ==> a + i < WORD ==>
  go (Ext (Ldst sz kd t b 0 d)) R W r z c p h nf vf = amem (pow2 sz) kd t b (a + i) r r R W z c p h nf vf
proof
  intro
  have ad "WADD (r b) d = a + i" { apply wadd_small >> assumption }
  simp [go_def, ago_def, aaddr_def, awb_def, ad]
qed

theorem transfer_scaled: !sz kd t b x w a i R W r z c p h nf vf.
  pow2 (1 * sz) = w ==> x < 31 ==> r x < WORD ==>
  r b + r x * w = a + i ==> a + i < WORD ==>
  go (Ext (Ldsr sz kd t b x 3 1)) R W r z c p h nf vf = amem (pow2 sz) kd t b (a + i) r r R W z c p h nf vf
proof
  intro
  have width "pow2 (1 * sz) = w" { assumption }
  have xx "~(x = 31)" { arith }
  have po "pow2 (8 * pow2 3) = WORD" { simp [WORD_def, pow2_num] }
  have little "MOD (r x) WORD = r x" { apply arith_mod "r x" "WORD" "0" "r x" >> { arith | assumption } }
  have val "aext 3 (aget 1 r x) = r x" { simp [aext_def, aget_def, alim_def, xx, po, little] }
  have ad "WADD (r b) (r x * w) = a + i" { apply wadd_small >> assumption }
  rewrite [go_def, ago_def, width, val, packed_add, ad]
qed

theorem cs_read2_via: !k a n s i p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> tame op ==> i + 2 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 1) 1 t b (a + i) r r R W z c p h nf vf) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==> tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q" { assumption }
  unfold_at nx [transfer_tri]
  rewrite [transfer_tri]
  apply cs_read2_via_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply transfer_at "xs" "k" "a" "n" "s" "i + j" >> { assumption | arith } } | assumption }
qed

theorem cs_read2: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 1 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read2_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 1 1 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro
      have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] } | assumption }
qed

theorem cs_read2_scaled: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 1 1 t b x 3 1) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x * 2 = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read2_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 1 1 t b x 3 1)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_scaled "1" "1" "t" "b" "x" "2" >> { { simp [pow2_num] } | assumption | arith | assumption | assumption } } | assumption }
qed

theorem cs_read2_imm: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldst 1 1 t b 0 x) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + x = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read2_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldst 1 1 t b 0 x)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_imm >> assumption } | assumption }
qed

theorem cs_read4_via: !k a n s i p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> tame op ==> i + 4 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 2) 1 t b (a + i) r r R W z c p h nf vf) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==> tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q" { assumption }
  unfold_at nx [transfer_tri]
  rewrite [transfer_tri]
  apply cs_read4_via_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply transfer_at "xs" "k" "a" "n" "s" "i + j" >> { assumption | arith } } | assumption }
qed

theorem cs_read4: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 2 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read4_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 2 1 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro
      have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] } | assumption }
qed

theorem cs_read4_scaled: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 2 1 t b x 3 1) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x * 4 = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read4_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 2 1 t b x 3 1)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_scaled "2" "1" "t" "b" "x" "4" >> { { simp [pow2_num] } | assumption | arith | assumption | assumption } } | assumption }
qed

theorem cs_read4_imm: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldst 2 1 t b 0 x) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + x = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read4_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldst 2 1 t b 0 x)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_imm >> assumption } | assumption }
qed

theorem cs_read8_via: !k a n s i p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> tame op ==> i + 8 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 3) 1 t b (a + i) r r R W z c p h nf vf) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==> tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q" { assumption }
  unfold_at nx [transfer_tri]
  rewrite [transfer_tri]
  apply cs_read8_via_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply transfer_at "xs" "k" "a" "n" "s" "i + j" >> { assumption | arith } } | assumption }
qed

theorem cs_read8: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 3 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read8_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 3 1 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro
      have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] } | assumption }
qed

theorem cs_read8_scaled: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 3 1 t b x 3 1) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x * 8 = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read8_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 3 1 t b x 3 1)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_scaled "3" "1" "t" "b" "x" "8" >> { { simp [pow2_num] } | assumption | arith | assumption | assumption } } | assumption }
qed

theorem cs_read8_imm: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldst 3 1 t b 0 x) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read8_via "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldst 3 1 t b 0 x)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_imm >> assumption } | assumption }
qed
