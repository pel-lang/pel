theorem fits_word: !v. v < WORD ==> MOD v WORD = v
proof intro; apply table_small; assumption qed

theorem do_movz: !t v q f R W r z c p h nf vf P. f p = Movz t v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Movz t v" { assumption } { rewrite [go_def, h2]; assumption } qed

theorem do_mov: !t n v q f R W r z c p h nf vf P. f p = Mov t n ==> WADD p 4 = q ==> r n = v ==>
  returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Mov t n" { assumption } { rewrite [go_def, h2, h3]; assumption } qed

theorem do_addi: !t n i v q f R W r z c p h nf vf P. f p = Addi t n i ==> WADD p 4 = q ==> WADD (r n) i = v ==>
  returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Addi t n i" { assumption } { rewrite [go_def, h2, h3]; assumption } qed

theorem do_sub: !t n m v q f R W r z c p h nf vf P. f p = Sub t n m ==> WADD p 4 = q ==> WSUB (r n) (r m) = v ==>
  returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Sub t n m" { assumption } { rewrite [go_def, h2, h3]; assumption } qed

theorem do_adr: !t off v q f R W r z c p h nf vf P. f p = Adr t off ==> WADD p 4 = q ==> WADD p off = v ==>
  returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Adr t off" { assumption } { rewrite [go_def, h2, h3]; assumption } qed

theorem do_subsp: !i v q f R W r z c p h nf vf P. f p = Subsp i ==> WADD p 4 = q ==> WSUB (r 31) i = v ==>
  returns f R W (Mach (UPDATE r 31 v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Subsp i" { assumption } { rewrite [go_def, h2, h3]; assumption } qed

theorem do_addsp: !i v q f R W r z c p h nf vf P. f p = Addsp i ==> WADD p 4 = q ==> WADD (r 31) i = v ==>
  returns f R W (Mach (UPDATE r 31 v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Addsp i" { assumption } { rewrite [go_def, h2, h3]; assumption } qed

theorem do_jump: !off q f R W r z c p h nf vf P. f p = Branch off ==> WADD p off = q ==>
  returns f R W (Mach r z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Branch off" { assumption } { rewrite [go_def, h2]; assumption } qed

theorem do_ret: !q f R W r z c p h nf vf P. f p = Ret ==> r 30 = q ==>
  returns f R W (Mach r z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Ret" { assumption } { rewrite [go_def, h2]; assumption } qed

theorem do_call: !off b q f R W r z c p h nf vf P. f p = Ext (Bl off) ==> WADD p 4 = b ==> WADD p off = q ==>
  returns f R W (Mach (UPDATE r 30 b) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Ext (Bl off)" { assumption } { rewrite [go_def, ago_def, h2, h3]; assumption } qed

theorem do_cbz: !n off q b f R W r z c p h nf vf P. f p = Cbz n off ==> WADD p 4 = q ==> WADD p off = b ==>
  (~(r n = 0) ==> returns f R W (Mach r z c q h nf vf) P) ==> (r n = 0 ==> returns f R W (Mach r z c b h nf vf) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Cbz n off" { assumption } { by_cases "r n = 0" { rewrite [go_def, h3]; simp [h6]; apply h5; assumption } { rewrite [go_def, h2]; simp [h6]; apply h4; assumption } }
qed

theorem do_cbnz: !n off q b f R W r z c p h nf vf P. f p = Ext (Cbr 1 1 n off) ==> ~(n = 31) ==> r n < WORD ==> WADD p 4 = q ==> WADD p off = b ==>
  (r n = 0 ==> returns f R W (Mach r z c q h nf vf) P) ==> (~(r n = 0) ==> returns f R W (Mach r z c b h nf vf) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m "MOD (r n) WORD = r n" { apply fits_word; assumption }
  have mz "MOD 0 WORD = 0" { apply fits_word; simp [WORD_def] }
  apply enter "Ext (Cbr 1 1 n off)" { assumption }
  { by_cases "r n = 0" { rewrite [go_def, ago_def, aget_def, alim_def, h4]; simp [h2, h8, mz]; apply h6; assumption }
    { rewrite [go_def, ago_def, aget_def, alim_def, h5]; simp [h2, m, h8]; apply h7; assumption } }
qed

theorem do_compare: !n m off a b f R W r z c p h nf vf P. f p = Cmp n m ==> f (p + 4) = Bhs off ==> WADD p 4 = p + 4 ==> WADD (p + 4) 4 = a ==> WADD (p + 4) off = b ==>
  (!z c nf vf. r n < r m ==> returns f R W (Mach r z c a h nf vf) P) ==> (!z c nf vf. r m <= r n ==> returns f R W (Mach r z c b h nf vf) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Cmp n m" { assumption }
  { rewrite [go_def, h3]; apply enter "Bhs off" { assumption } { rewrite [go_def, h4, h5]; by_cases "r m <= r n" { simp [h8]; apply h7; assumption } { simp [h8]; apply h6; arith } } }
qed

theorem do_load: !t n off a v q f R W r z c p h nf vf P. f p = Ext (Ldst 3 1 t n 0 off) ==> ~(t = 31) ==> ~(n = 31) ==> WADD p 4 = q ==> r n + off = a ==> a + 8 <= WORD ==>
  (!j. j < 8 ==> R (a + j)) ==> load 8 h a = v ==> v < WORD ==>
  returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have wa "WADD (r n) off = a" { apply wadd_small { assumption } { arith } }; have m "MOD v WORD = v" { apply fits_word; assumption }
  have k "pow2 3 = 8" { simp [pow2_num] }
  have ok "aok R r n a 8 = T" { rewrite [aok_def]; simp [h3, h6]; assumption }
  apply enter "Ext (Ldst 3 1 t n 0 off)" { assumption }
  { rewrite [go_def, ago_def, amem_def, aaddr_def, awb_def, k]; simp [wa, ok, aldv_def, aput_def, alim_def, h2, h8, m, h4]; assumption }
qed

theorem do_store: !t n off a v q f R W r z c p h nf vf P. f p = Ext (Ldst 3 0 t n 0 off) ==> ~(t = 31) ==> ~(n = 31) ==> WADD p 4 = q ==> r n + off = a ==> a + 8 <= WORD ==>
  (!j. j < 8 ==> W (a + j)) ==> r t = v ==> v < WORD ==>
  returns f R W (Mach r z c q (store 8 h a v) nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have wa "WADD (r n) off = a" { apply wadd_small { assumption } { arith } }; have m "MOD v WORD = v" { apply fits_word; assumption }
  have k "pow2 3 = 8" { simp [pow2_num] }
  have ok "aok W r n a 8 = T" { rewrite [aok_def]; simp [h3, h6]; assumption }
  apply enter "Ext (Ldst 3 0 t n 0 off)" { assumption }
  { rewrite [go_def, ago_def, amem_def, aaddr_def, awb_def, k]; simp [wa, ok, aget_def, alim_def, h2, h8, m, h4]; assumption }
qed

theorem do_shift: !t n m v q f R W r z c p h nf vf P. f p = Ext (AddR 1 0 0 0 t n m 17) ==> ~(t = 31) ==> ~(n = 31) ==> ~(m = 31) ==> WADD p 4 = q ==>
  r n + r m * 131072 = v ==> v < WORD ==>
  returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m1 "MOD (r n) WORD = r n" { apply fits_word; arith }; have m2 "MOD (r m) WORD = r m" { apply fits_word; arith }; have m3 "MOD (r m * 131072) WORD = r m * 131072" { apply fits_word; arith }
  have m4 "MOD v WORD = v" { apply fits_word; assumption }
  have k "pow2 17 = 131072" { simp [pow2_num] }
  apply enter "Ext (AddR 1 0 0 0 t n m 17)" { assumption }
  { rewrite [go_def, ago_def, aadd_def, ashift_def, asum_def, k]; simp [aget_def, aput_def, alim_def, h2, h3, h4, h5, m1, m2, m3, h6, m4]; assumption }
qed

theorem do_limit: !t n q f R W r z c p h nf vf P. f p = Ext (Bfm 1 2 t n 14 63) ==> ~(t = 31) ==> ~(n = 31) ==> r n < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r t (DIV (r n) 16384)) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m1 "MOD (r n) WORD = r n" { apply fits_word; assumption }
  have dl "DIV (r n) 16384 <= r n" { apply div_le; arith }
  have m2 "MOD (DIV (r n) 16384) WORD = DIV (r n) 16384" { apply fits_word; arith }
  have k "pow2 14 = 16384" { simp [pow2_num] }; have k2 "pow2 50 = 1125899906842624" { simp [pow2_num] }
  have m3 "MOD (DIV (r n) 16384) 1125899906842624 = DIV (r n) 16384" { apply table_small; have w "WORD = 18446744073709551616" { simp [WORD_def] }; have d "DIV (r n) 16384 * 16384 <= r n" { apply div_mul_le; arith }; arith }
  have m5 "DIV (r n) 16384 * 1 = DIV (r n) 16384" { arith }
  apply enter "Ext (Bfm 1 2 t n 14 63)" { assumption }
  { rewrite [go_def, ago_def, abfm_def]; simp [aget_def, aput_def, alim_def, afield_def, abfk_def, abfpos_def, abfsrc_def, h2, h3, h5, m1, k, k2, m3, m5, m2]; assumption }
qed

theorem do_pair_store: !t u off a v w q f R W r z c p h nf vf P. f p = Ext (Ldp 2 0 t u 31 0 off) ==> ~(t = 31) ==> ~(u = 31) ==> WADD p 4 = q ==> r 31 + off = a ==> MOD (r 31) 16 = 0 ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> W (a + j)) ==> r t = v ==> r u = w ==> v < WORD ==> w < WORD ==>
  returns f R W (Mach (r) z c q (store 8 (store 8 h a v) (a + 8) w) nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m1 "MOD v WORD = v" { apply fits_word; assumption }; have m2 "MOD w WORD = w" { apply fits_word; assumption }
  have wa "WADD (r 31) off = a" { apply wadd_small { assumption } { arith } }
  have ok "aok W r 31 a 16 = T" { rewrite [aok_def]; simp [h6, h7]; assumption }
  have tw "2 * 8 = 16" { arith }
  apply enter "Ext (Ldp 2 0 t u 31 0 off)" { assumption }
  { rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def]; simp [wa, tw, ok, aldv_def, aget_def, aput_def, alim_def, h2, h3, h4, h9, h10, m1, m2]; assumption }
qed

theorem do_pair_push: !t u off a v w q f R W r z c p h nf vf P. f p = Ext (Ldp 2 0 t u 31 1 off) ==> ~(t = 31) ==> ~(u = 31) ==> WADD p 4 = q ==> WADD (r 31) off = a ==> MOD (r 31) 16 = 0 ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> W (a + j)) ==> r t = v ==> r u = w ==> v < WORD ==> w < WORD ==>
  returns f R W (Mach (UPDATE r 31 a) z c q (store 8 (store 8 h a v) (a + 8) w) nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m1 "MOD v WORD = v" { apply fits_word; assumption }; have m2 "MOD w WORD = w" { apply fits_word; assumption }
  have ok "aok W r 31 a 16 = T" { rewrite [aok_def]; simp [h6, h7]; assumption }
  have tw "2 * 8 = 16" { arith }
  apply enter "Ext (Ldp 2 0 t u 31 1 off)" { assumption }
  { rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def]; simp [h5, tw, ok, aldv_def, aget_def, aput_def, alim_def, h2, h3, h4, h9, h10, m1, m2]; assumption }
qed

theorem do_pair_load: !t u off a v w q f R W r z c p h nf vf P. f p = Ext (Ldp 2 1 t u 31 0 off) ==> ~(t = 31) ==> ~(u = 31) ==> WADD p 4 = q ==> r 31 + off = a ==> MOD (r 31) 16 = 0 ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> R (a + j)) ==> load 8 h a = v ==> load 8 h (a + 8) = w ==> v < WORD ==> w < WORD ==>
  returns f R W (Mach (UPDATE (UPDATE r t v) u w) z c q (h) nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m1 "MOD v WORD = v" { apply fits_word; assumption }; have m2 "MOD w WORD = w" { apply fits_word; assumption }
  have wa "WADD (r 31) off = a" { apply wadd_small { assumption } { arith } }
  have ok "aok R r 31 a 16 = T" { rewrite [aok_def]; simp [h6, h7]; assumption }
  have tw "2 * 8 = 16" { arith }
  apply enter "Ext (Ldp 2 1 t u 31 0 off)" { assumption }
  { rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def]; simp [wa, tw, ok, aldv_def, aget_def, aput_def, alim_def, h2, h3, h4, h9, h10, m1, m2]; assumption }
qed

theorem do_pair_pop: !t u off a b v w q f R W r z c p h nf vf P. f p = Ext (Ldp 2 1 t u 31 2 off) ==> ~(t = 31) ==> ~(u = 31) ==> WADD p 4 = q ==> r 31 = a ==> WADD a off = b ==> MOD a 16 = 0 ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> R (a + j)) ==> load 8 h a = v ==> load 8 h (a + 8) = w ==> v < WORD ==> w < WORD ==>
  returns f R W (Mach (UPDATE (UPDATE (UPDATE r 31 b) t v) u w) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m1 "MOD v WORD = v" { apply fits_word; assumption }; have m2 "MOD w WORD = w" { apply fits_word; assumption }
  have ok "aok R r 31 a 16 = T" { rewrite [aok_def, h5]; simp [h7, h8]; assumption }
  have tw "2 * 8 = 16" { arith }
  apply enter "Ext (Ldp 2 1 t u 31 2 off)" { assumption }
  { rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def, h5, h6]; simp [tw, ok, aldv_def, aput_def, alim_def, h2, h3, h4, h10, h11, m1, m2]; assumption }
qed

theorem do_keep: !t i a v q f R W r z c p h nf vf P. f p = Strx t i ==> WADD p 4 = q ==> MOD (r 31) 16 = 0 ==> r 31 + i = a ==> a + 8 < WORD ==>
  (!j. j < 8 ==> W (a + j)) ==> r t = v ==> returns f R W (Mach r z c q (store 8 h a v) nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Strx t i" { assumption } { rewrite [go_def, h2, h4, h7]; simp [h3, h5, h6]; assumption } qed

theorem do_fetch: !t i a v q f R W r z c p h nf vf P. f p = Ldrx t i ==> WADD p 4 = q ==> MOD (r 31) 16 = 0 ==> r 31 + i = a ==> a + 8 < WORD ==>
  (!j. j < 8 ==> R (a + j)) ==> load 8 h a = v ==> returns f R W (Mach (UPDATE r t v) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Ldrx t i" { assumption } { rewrite [go_def, h2, h4, h7]; simp [h3, h5, h6]; assumption } qed

theorem do_cbnz_any: !n off q b f R W r z c p h nf vf P. f p = Ext (Cbr 1 1 n off) ==> ~(n = 31) ==> WADD p 4 = q ==> WADD p off = b ==>
  returns f R W (Mach r z c q h nf vf) P ==> returns f R W (Mach r z c b h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Ext (Cbr 1 1 n off)" { assumption }
  { rewrite [go_def, ago_def, aget_def, alim_def, h3, h4]; by_cases "MOD (r n) WORD = 0" { simp [h2, h7]; assumption } { simp [h2, h7]; assumption } }
qed

theorem zero_gap: !x v. x < WORD ==> v < WORD ==> (WSUB x v = 0 <=> x = v) /\ WSUB x v < WORD
proof
  intro; unfold_at h1 [WORD_def]; unfold_at h2 [WORD_def]; unfold [WSUB_def, WORD_def]; diffs; split
  { split { intro; arith } { intro; arith } } { arith }
qed
