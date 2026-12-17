theorem transfer_foot: !xs k a n s u. pnth xs k = Mu a n s ==>
  feet_d (pset xs k (Mu a n u)) = feet_d xs /\ feet_e (pset xs k (Mu a n u)) = feet_e xs
proof
  apply pieces_induct
  { intro; simp [pset_def] }
  { intro; cases "k = 0"
    { have k0 "k = 0" { assumption }
      have e "x0 = Mu a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      simp [pset_def, k0, e, feet_d_def, feet_e_def, foot_d_def, foot_e_def, pbase_def, plen_def, mutable_def] }
    { have k0 "~(k = 0)" { assumption }
      have q "pnth (Pcons x0 x1) k = Mu a n s" { assumption }
      have child "feet_d (pset x1 (DIFF k 1) (Mu a n u)) = feet_d x1 /\ feet_e (pset x1 (DIFF k 1) (Mu a n u)) = feet_e x1"
        { apply h1 "DIFF k 1" "a" "n" "s" "u"; simp_at q [pnth_def, k0]; assumption }
      simp [pset_def, k0, feet_d_def, feet_e_def, child] } }
qed

theorem transfer_next: !xs k a n s u ys f p r z c U V Q.
  pnth xs k = Mu a n s ==> pset xs k (Mu a n u) = ys ==>
  tri f (cst p r z c (stars ys U V)) Q ==>
  rtri f (cup (feet_d xs) (feet_e xs)) (cst p r z c (stars ys U V)) Q
proof
  intro
  have ft "feet_d (pset xs k (Mu a n u)) = feet_d xs /\ feet_e (pset xs k (Mu a n u)) = feet_e xs"
    { apply transfer_foot "xs" "k" "a" "n" "s" "u"; assumption }
  have before "tri f (cst p r z c (stars ys U V)) Q" { assumption }
  have written "pset xs k (Mu a n u) = ys" { assumption }
  unfold_at ft [written]
  unfold_at before [transfer_tri, h4, h5]; assumption
qed

theorem transfer_high16 [simp]: !v x. v < 256 ==> DIV (v + 256 * x) 65536 = DIV x 256
proof
  intro
  have small "DIV (v + 256 * x) 256 = x" { apply written_high; assumption }
  have eq "DIV (v + 256 * x) 65536 = DIV (DIV (v + 256 * x) 256) 256" { rewrite [written_div_2] }
  rewrite [eq, small]
qed

theorem transfer_high24 [simp]: !v x. v < 256 ==> DIV (v + 256 * x) 16777216 = DIV x 65536
proof
  intro
  have high "DIV (v + 256 * x) 65536 = DIV x 256" { apply transfer_high16; assumption }
  have eq "DIV (v + 256 * x) 16777216 = DIV (DIV (v + 256 * x) 65536) 256" { rewrite [written_div_3] }
  rewrite [eq, high, written_div_2]
qed

theorem transfer_high32 [simp]: !v x. v < 256 ==> DIV (v + 256 * x) 4294967296 = DIV x 16777216
proof
  intro
  have high "DIV (v + 256 * x) 16777216 = DIV x 65536" { apply transfer_high24; assumption }
  have eq "DIV (v + 256 * x) 4294967296 = DIV (DIV (v + 256 * x) 16777216) 256" { rewrite [written_div_4] }
  rewrite [eq, high, written_div_3]
qed

theorem transfer_high40 [simp]: !v x. v < 256 ==> DIV (v + 256 * x) 1099511627776 = DIV x 4294967296
proof
  intro
  have high "DIV (v + 256 * x) 4294967296 = DIV x 16777216" { apply transfer_high32; assumption }
  have eq "DIV (v + 256 * x) 1099511627776 = DIV (DIV (v + 256 * x) 4294967296) 256" { rewrite [written_div_5] }
  rewrite [eq, high, written_div_4]
qed

theorem transfer_high48 [simp]: !v x. v < 256 ==> DIV (v + 256 * x) 281474976710656 = DIV x 1099511627776
proof
  intro
  have high "DIV (v + 256 * x) 1099511627776 = DIV x 4294967296" { apply transfer_high40; assumption }
  have eq "DIV (v + 256 * x) 281474976710656 = DIV (DIV (v + 256 * x) 1099511627776) 256" { rewrite [written_div_6] }
  rewrite [eq, high, written_div_5]
qed

theorem transfer_high56 [simp]: !v x. v < 256 ==> DIV (v + 256 * x) 72057594037927936 = DIV x 281474976710656
proof
  intro
  have high "DIV (v + 256 * x) 281474976710656 = DIV x 1099511627776" { apply transfer_high48; assumption }
  have eq "DIV (v + 256 * x) 72057594037927936 = DIV (DIV (v + 256 * x) 281474976710656) 256" { rewrite [written_div_7] }
  rewrite [eq, high, written_div_6]
qed

theorem cs_write2_address: !k a n s i ys p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 2 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 1) 0 t b (a + i) r r R W z c p h nf vf) ==>
  pset xs k (Mu a n (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  rewrite [transfer_tri]
  apply cs_write2_via_r "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { apply transfer_next "xs" "k" "a" "n" "s" "(sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256))" "ys" >> assumption } }
qed

theorem cs_write2_via: !k a n s i v0 v1 ys p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 2 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 1) 0 t b (a + i) r r R W z c p h nf vf) ==>
  r t = v0 + 256 * (v1) ==>
  v0 < 256 ==> v1 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have val "r t = v0 + 256 * (v1)" { assumption }
  have low "MOD v1 256 = v1" { apply arith_mod "v1" "256" "0" "v1" >> { arith | assumption } }
  apply cs_write2_address "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { simp [val, low]; assumption } | assumption }
qed

theorem cs_write2: !k a n s i v0 v1 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 1 0 t b x 3 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  r t = v0 + 256 * (v1) ==>
  v0 < 256 ==> v1 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write2_via "k" "a" "n" "s" "i" "v0" "v1" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 1 0 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro
      have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write2_scaled: !k a n s i v0 v1 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 1 0 t b x 3 1) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x * 2 = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  r t = v0 + 256 * (v1) ==>
  v0 < 256 ==> v1 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write2_via "k" "a" "n" "s" "i" "v0" "v1" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 1 0 t b x 3 1)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_scaled "1" "0" "t" "b" "x" "2" >> { { simp [pow2_num] } | assumption | arith | assumption | assumption } } | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write2_imm: !k a n s i v0 v1 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldst 1 0 t b 0 x) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + x = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==>
  r t = v0 + 256 * (v1) ==>
  v0 < 256 ==> v1 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write2_via "k" "a" "n" "s" "i" "v0" "v1" "ys" "p1" "f" "p" "t" "b" "Ext (Ldst 1 0 t b 0 x)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_imm >> assumption } | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write4_address: !k a n s i ys p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 4 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 2) 0 t b (a + i) r r R W z c p h nf vf) ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  rewrite [transfer_tri]
  apply cs_write4_via_r "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { apply transfer_next "xs" "k" "a" "n" "s" "(sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256))" "ys" >> assumption } }
qed

theorem cs_write4_via: !k a n s i v0 v1 v2 v3 ys p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 4 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 2) 0 t b (a + i) r r R W z c p h nf vf) ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have val "r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3)))" { assumption }
  have low "MOD v3 256 = v3" { apply arith_mod "v3" "256" "0" "v3" >> { arith | assumption } }
  apply cs_write4_address "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { simp [val, low]; assumption } | assumption }
qed

theorem cs_write4: !k a n s i v0 v1 v2 v3 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 2 0 t b x 3 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write4_via "k" "a" "n" "s" "i" "v0" "v1" "v2" "v3" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 2 0 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro
      have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write4_scaled: !k a n s i v0 v1 v2 v3 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 2 0 t b x 3 1) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x * 4 = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write4_via "k" "a" "n" "s" "i" "v0" "v1" "v2" "v3" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 2 0 t b x 3 1)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_scaled "2" "0" "t" "b" "x" "4" >> { { simp [pow2_num] } | assumption | arith | assumption | assumption } } | assumption | assumption | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write4_imm: !k a n s i v0 v1 v2 v3 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldst 2 0 t b 0 x) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + x = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write4_via "k" "a" "n" "s" "i" "v0" "v1" "v2" "v3" "ys" "p1" "f" "p" "t" "b" "Ext (Ldst 2 0 t b 0 x)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_imm >> assumption } | assumption | assumption | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write8_address: !k a n s i ys p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 8 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf) ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256)) (i + 4) (MOD (DIV (r t) 4294967296) 256)) (i + 5) (MOD (DIV (r t) 1099511627776) 256)) (i + 6) (MOD (DIV (r t) 281474976710656) 256)) (i + 7) (MOD (DIV (r t) 72057594037927936) 256))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  rewrite [transfer_tri]
  apply cs_write8_via_r "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { apply transfer_next "xs" "k" "a" "n" "s" "(sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256)) (i + 4) (MOD (DIV (r t) 4294967296) 256)) (i + 5) (MOD (DIV (r t) 1099511627776) 256)) (i + 6) (MOD (DIV (r t) 281474976710656) 256)) (i + 7) (MOD (DIV (r t) 72057594037927936) 256))" "ys" >> assumption } }
qed

theorem cs_write8_via: !k a n s i v0 v1 v2 v3 v4 v5 v6 v7 ys p1 f p t b op r z c xs U V Q. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 8 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf) ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7))))))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==> v4 < 256 ==> v5 < 256 ==> v6 < 256 ==> v7 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have val "r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7)))))))" { assumption }
  have low "MOD v7 256 = v7" { apply arith_mod "v7" "256" "0" "v7" >> { arith | assumption } }
  apply cs_write8_address "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "op" >> { assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption |
    { simp [val, low]; assumption } | assumption }
qed

theorem cs_write8: !k a n s i v0 v1 v2 v3 v4 v5 v6 v7 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 3 0 t b x 3 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7))))))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==> v4 < 256 ==> v5 < 256 ==> v6 < 256 ==> v7 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write8_via "k" "a" "n" "s" "i" "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 3 0 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro
      have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write8_scaled: !k a n s i v0 v1 v2 v3 v4 v5 v6 v7 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 3 0 t b x 3 1) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x * 8 = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7))))))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==> v4 < 256 ==> v5 < 256 ==> v6 < 256 ==> v7 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write8_via "k" "a" "n" "s" "i" "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 3 0 t b x 3 1)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_scaled "3" "0" "t" "b" "x" "8" >> { { simp [pow2_num] } | assumption | arith | assumption | assumption } } | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption }
qed

theorem cs_write8_imm: !k a n s i v0 v1 v2 v3 v4 v5 v6 v7 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldst 3 0 t b 0 x) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7))))))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==> v4 < 256 ==> v5 < 256 ==> v6 < 256 ==> v7 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write8_via "k" "a" "n" "s" "i" "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "ys" "p1" "f" "p" "t" "b" "Ext (Ldst 3 0 t b 0 x)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption |
    { intro; apply transfer_imm >> assumption } | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption }
qed

theorem transfer_point: !(j:num) k (c:bool) a b (z:num). c ==> j <= k ==>
  (j = k ==> a = z) ==> (j < k ==> b = z) ==> (if j = k /\ c then a else b) = z
proof
  intro
  apply if_eq_cases
  { intro; apply h3; assumption }
  { intro; have neq "~(j = k)" { auto }; apply h4; arith }
qed

theorem transfer_gap: !(j:num) k (c:bool) a b (z:num). ~(j = k) ==> b = z ==> (if j = k /\ c then a else b) = z
proof
  intro
  apply if_eq_cases >> { intro; auto }
qed

theorem transfer_equal: !(j:num) k a b (z:num). j <= k ==>
  (j = k ==> a = z) ==> (j < k ==> b = z) ==> (if j = k then a else b) = z
proof
  intro
  apply if_eq_cases
  { intro; apply h2; assumption }
  { intro; apply h3; arith }
qed

theorem transfer_other: !(j:num) k a b (z:num). ~(j = k) ==> b = z ==> (if j = k then a else b) = z
proof
  intro
  apply if_eq_cases >> { intro; auto }
qed

theorem transfer_byte: !v w. v < 256 ==> v = w ==> MOD v 256 = w
proof
  intro
  have small "MOD v 256 = v" { apply arith_mod "v" "256" "0" "v" >> { arith | assumption } }
  rewrite [small]; assumption
qed
