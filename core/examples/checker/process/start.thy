theorem wsub_small: !a b s. a = s + b ==> a < WORD ==> WSUB a b = s
proof
  intro; unfold [WSUB_def]
  have le "b <= WORD" { arith [arith_zero_le] }
  note d diff_spec "WORD" "b"
  apply arith_mod "a + DIFF WORD b" "WORD" "1" "s" { arith } { arith }
qed

theorem pick_yes: !c (x:mach) y. c ==> (if c then x else y) = x
proof intro; simp [h1] qed

theorem none_word: MOD 0 18446744073709551616 = 0
proof arith qed
theorem none_half: MOD 0 4294967296 = 0
proof arith qed
theorem none_two: MOD 0 2 = 0
proof arith qed

theorem one: !i s f R W r z c q h nf vf P ask reply answer K. f q = i ==> go i R W r z c q h nf vf = s ==>
  acts ask reply answer K f R W s P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; apply acts_lift; apply enter "i" { assumption }; rewrite [h2]; apply leave; assumption qed

theorem on: !q t. q + 4 = t ==> t < WORD ==> WADD q 4 = t
proof intro; apply wadd_small >> assumption qed

theorem s_movz: !t d n f R W r z c q h nf vf P ask reply answer K. f q = Movz d n ==> q + 4 = t ==> t < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r d n) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; apply one "Movz d n" "Mach (UPDATE r d n) z c t h nf vf" { assumption } { rewrite [go_def, o, reflexive] } { assumption } qed

theorem s_mov: !t d n f R W r z c q h nf vf P ask reply answer K. f q = Mov d n ==> q + 4 = t ==> t < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r d (r n)) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; apply one "Mov d n" "Mach (UPDATE r d (r n)) z c t h nf vf" { assumption } { rewrite [go_def, o, reflexive] } { assumption } qed

theorem s_adr: !t d k g f R W r z c q h nf vf P ask reply answer K. f q = Adr d k ==> q + 4 = t ==> t < WORD ==> q + k = g ==> g < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r d g) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; have a "WADD q k = g" { apply wadd_small >> assumption }; apply one "Adr d k" "Mach (UPDATE r d g) z c t h nf vf" { assumption } { rewrite [go_def, o, a, reflexive] } { assumption } qed

theorem s_adr2: !t d k g f R W r z c q h nf vf P ask reply answer K. f q = Ext (Pcrel 0 d k) ==> ~(d = 31) ==> q + 4 = t ==> t < WORD ==> q + k = g ==> g < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r d g) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; have a "WADD q k = g" { apply wadd_small >> assumption }
  have m "MOD g WORD = g" { apply within_word; assumption }
  apply one "Ext (Pcrel 0 d k)" "Mach (UPDATE r d g) z c t h nf vf" { assumption } { rewrite [go_def, ago_def, o, a]; simp [aput_def, alim_def, h2, m] } { assumption } qed

theorem s_neg: !t f R W r z c q h nf vf P ask reply answer K. f q = Ext (Movw 1 0 4 0 0) ==> q + 4 = t ==> t < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r 4 18446744073709551615) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }
  have v "MOD (anot 1 0) (alim 1) = 18446744073709551615" { have big "WORD = 18446744073709551616" { simp [WORD_def] }; have a "anot 1 0 = 18446744073709551615" { simp [anot_def, alim_def, big, none_word, none_half, none_two] }; simp [pow2_num, pow2_zero, a, alim_def, big] }
  apply one "Ext (Movw 1 0 4 0 0)" "Mach (UPDATE r 4 18446744073709551615) z c t h nf vf" { assumption } { rewrite [go_def, ago_def, o]; simp [aput_def, v] } { assumption } qed

theorem s_movk: !t v d w n f R W r z c q h nf vf P ask reply answer K. f q = Ext (Movw 1 3 d w n) ==> ~(d = 31) ==> q + 4 = t ==> t < WORD ==>
  MOD (ains (MOD (r d) WORD) (16 * w) 16 n) WORD = v ==>
  acts ask reply answer K f R W (Mach (UPDATE r d v) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }
  apply one "Ext (Movw 1 3 d w n)" "Mach (UPDATE r d v) z c t h nf vf" { assumption } { rewrite [go_def, ago_def, o]; simp [aput_def, aget_def, alim_def, h2, h5] } { assumption } qed

theorem s_go: !t k f R W r z c q h nf vf P ask reply answer K. f q = Branch k ==> WADD q k = t ==>
  acts ask reply answer K f R W (Mach r z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; apply one "Branch k" "Mach r z c t h nf vf" { assumption } { rewrite [go_def, h2, reflexive] } { assumption } qed

theorem s_call: !t g k f R W r z c q h nf vf P ask reply answer K. f q = Ext (Bl k) ==> q + 4 = t ==> t < WORD ==> q + k = g ==> g < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r 30 t) z c g h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; have a "WADD q k = g" { apply wadd_small >> assumption }
  apply one "Ext (Bl k)" "Mach (UPDATE r 30 t) z c g h nf vf" { assumption } { rewrite [go_def, ago_def, o, a, reflexive] } { assumption } qed

theorem s_cbz: !t g d k f R W r z c q h nf vf P ask reply answer K. f q = Cbz d k ==> q + 4 = t ==> t < WORD ==> q + k = g ==> g < WORD ==>
  (r d = 0 ==> acts ask reply answer K f R W (Mach r z c g h nf vf) P) ==>
  (~(r d = 0) ==> acts ask reply answer K f R W (Mach r z c t h nf vf) P) ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; have a "WADD q k = g" { apply wadd_small >> assumption }
  by_cases "r d = 0"
  { apply one "Cbz d k" "Mach r z c g h nf vf" { assumption } { rewrite [go_def, o, a]; simp [h8] } { apply h6; assumption } }
  { apply one "Cbz d k" "Mach r z c t h nf vf" { assumption } { rewrite [go_def, o, a]; simp [h8] } { apply h7; assumption } } qed

theorem s_cbnz: !t g d k f R W r z c q h nf vf P ask reply answer K. f q = Ext (Cbr 0 1 d k) ==> ~(d = 31) ==> q + 4 = t ==> t < WORD ==> WADD q k = g ==> r d < 4294967296 ==>
  (r d = 0 ==> acts ask reply answer K f R W (Mach r z c t h nf vf) P) ==>
  (~(r d = 0) ==> acts ask reply answer K f R W (Mach r z c g h nf vf) P) ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }
  have m "MOD (r d) 4294967296 = r d" { apply arith_mod "r d" "4294967296" "0" "r d" { arith } { assumption } }
  by_cases "r d = 0"
  { apply one "Ext (Cbr 0 1 d k)" "Mach r z c t h nf vf" { assumption } { rewrite [go_def, ago_def, o, h5]; simp [aget_def, alim_def, h2, h9, none_word, none_half, none_two] } { apply h7; assumption } }
  { apply one "Ext (Cbr 0 1 d k)" "Mach r z c g h nf vf" { assumption } { rewrite [go_def, ago_def, o, h5]; simp [aget_def, alim_def, h2, m, h9] } { apply h8; assumption } } qed

theorem s_ldrsp: !t d k f R W r z c q h nf vf P ask reply answer K. f q = Ldrx d k ==> q + 4 = t ==> t < WORD ==>
  MOD (r 31) 16 = 0 ==> r 31 + k + 8 < WORD ==> (!j. j < 8 ==> R (r 31 + k + j)) ==>
  acts ask reply answer K f R W (Mach (UPDATE r d (load 8 h (r 31 + k))) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }
  have ok "MOD (r 31) 16 = 0 /\ r 31 + k + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + k + j))" { conjs >> assumption }
  apply one "Ldrx d k" "Mach (UPDATE r d (load 8 h (r 31 + k))) z c t h nf vf" { assumption } { rewrite [go_def, o]; apply pick_yes; assumption } { assumption } qed

theorem s_spadd: !t g d k f R W r z c q h nf vf P ask reply answer K. f q = Spadd d k ==> q + 4 = t ==> t < WORD ==> r 31 + k = g ==> g < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r d g) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; have a "WADD (r 31) k = g" { apply wadd_small >> assumption }; apply one "Spadd d k" "Mach (UPDATE r d g) z c t h nf vf" { assumption } { rewrite [go_def, o, a, reflexive] } { assumption } qed

theorem s_subi: !t g d n k f R W r z c q h nf vf P ask reply answer K. f q = Subi d n k ==> q + 4 = t ==> t < WORD ==> r n = g + k ==> r n < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r d g) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; have a "WSUB (r n) k = g" { apply wsub_small >> assumption }; apply one "Subi d n k" "Mach (UPDATE r d g) z c t h nf vf" { assumption } { rewrite [go_def, o, a, reflexive] } { assumption } qed

theorem s_sub: !t d n m f R W r z c q h nf vf P ask reply answer K. f q = Sub d n m ==> q + 4 = t ==> t < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r d (WSUB (r n) (r m))) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; apply one "Sub d n m" "Mach (UPDATE r d (WSUB (r n) (r m))) z c t h nf vf" { assumption } { rewrite [go_def, o, reflexive] } { assumption } qed

theorem s_ldrq: !t d n m f R W r z c q h nf vf P ask reply answer K. f q = Ldrq d n m ==> q + 4 = t ==> t < WORD ==>
  r n + 8 * r m + 8 < WORD ==> (!j. j < 8 ==> R (r n + 8 * r m + j)) ==>
  acts ask reply answer K f R W (Mach (UPDATE r d (load 8 h (r n + 8 * r m))) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }
  have ok "r n + 8 * r m + 8 < WORD /\ (!j. j < 8 ==> R (r n + 8 * r m + j))" { conjs >> assumption }
  apply one "Ldrq d n m" "Mach (UPDATE r d (load 8 h (r n + 8 * r m))) z c t h nf vf" { assumption } { rewrite [go_def, o]; apply pick_yes; assumption } { assumption } qed

theorem s_first: !t f R W r z c q h nf vf P ask reply answer K. f q = Ext (Ldst 3 1 0 20 0 0) ==> q + 4 = t ==> t < WORD ==>
  r 20 + 8 < WORD ==> (!j. j < 8 ==> R (r 20 + j)) ==> load 8 h (r 20) < WORD ==>
  acts ask reply answer K f R W (Mach (UPDATE r 0 (load 8 h (r 20))) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }
  have a "WADD (r 20) 0 = r 20" { apply wadd_small >> arith }
  have e "pow2 3 = 8" { simp [pow2_num, pow2_zero] }
  have m "MOD (load 8 h (r 20)) WORD = load 8 h (r 20)" { apply within_word; assumption }
  have k "aok R r 20 (r 20) 8" { unfold [aok_def]; conjs { left; intro; absurd } { arith } { assumption } }
  apply one "Ext (Ldst 3 1 0 20 0 0)" "Mach (UPDATE r 0 (load 8 h (r 20))) z c t h nf vf" { assumption } { rewrite [go_def, ago_def, aaddr_def, awb_def, amem_def, o, a, e]; simp [a, k, aldv_def, aput_def, alim_def, m] } { assumption } qed

theorem s_byte: !t f R W r z c q h nf vf P ask reply answer K. f q = Ext (Ldst 0 1 9 8 2 1) ==> q + 4 = t ==> t < WORD ==>
  r 8 + 1 < WORD ==> R (r 8) ==> h (r 8) < 256 ==>
  acts ask reply answer K f R W (Mach (UPDATE (UPDATE r 8 (r 8 + 1)) 9 (h (r 8))) z c t h nf vf) P ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }
  have a "WADD (r 8) 1 = r 8 + 1" { apply wadd_small >> arith }
  have e "pow2 0 = 1" { simp [pow2_num, pow2_zero] }
  have l "load 1 h (r 8) = h (r 8)" { have s "load 1 h (r 8) = h (r 8) + 256 * 0" { apply load_more "0" "1" "h" "r 8" "r 8 + 1" "0" >> { simp [load_def] | arith | assumption } }; arith }
  have m "MOD (h (r 8)) WORD = h (r 8)" { have big "WORD = 18446744073709551616" { simp [WORD_def] }; apply within_word; arith }
  have k "aok R r 8 (r 8) 1" { unfold [aok_def]; conjs { left; intro; absurd } { arith } { intro; have j0 "r 8 + j = r 8" { arith }; rewrite [j0]; assumption } }
  apply one "Ext (Ldst 0 1 9 8 2 1)" "Mach (UPDATE (UPDATE r 8 (r 8 + 1)) 9 (h (r 8))) z c t h nf vf" { assumption } { rewrite [go_def, ago_def, aaddr_def, awb_def, amem_def, o, a, e]; simp [a, k, l, aldv_def, aput_def, alim_def, m] } { assumption } qed

theorem s_top: !t f R W r z c q h nf vf P ask reply answer K. f q = Ext (Tbr 1 1 63 112) ==> q + 4 = t ==> t < WORD ==> q + 112 < WORD ==> r 1 < WORD ==>
  (r 1 < 9223372036854775808 ==> acts ask reply answer K f R W (Mach r z c t h nf vf) P) ==>
  (9223372036854775808 <= r 1 ==> acts ask reply answer K f R W (Mach r z c (q + 112) h nf vf) P) ==> acts ask reply answer K f R W (Mach r z c q h nf vf) P
proof intro; have o "WADD q 4 = t" { apply on >> assumption }; have a "WADD q 112 = q + 112" { apply wadd_small >> { assumption | arith } }
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have m0 "MOD (r 1) WORD = r 1" { apply within_word; assumption }
  have m "MOD (r 1) 18446744073709551616 = r 1" { arith }
  have p1 "pow2 63 = 9223372036854775808" { simp [pow2_num, pow2_zero] }
  have p2 "pow2 1 = 2" { simp [pow2_num, pow2_zero] }
  by_cases "r 1 < 9223372036854775808"
  { have d "DIV (r 1) 9223372036854775808 = 0" { arith }
    apply one "Ext (Tbr 1 1 63 112)" "Mach r z c t h nf vf" { assumption } { rewrite [go_def, ago_def, o, a]; simp [aget_def, alim_def, afield_def, m, p1, p2, d, none_word, none_half, none_two] } { apply h6; assumption } }
  { have d "DIV (r 1) 9223372036854775808 = 1" { arith }
    have d1 "MOD 1 2 = 1" { arith }
    apply one "Ext (Tbr 1 1 63 112)" "Mach r z c (q + 112) h nf vf" { assumption } { rewrite [go_def, ago_def, o, a]; simp [aget_def, alim_def, afield_def, m, p1, p2, d, d1] } { apply h7; arith } } qed

theorem s_failed: !t g v e d k r f R W w z c q h nf vf P ask reply answer K. f q = Ext (AddI 1 0 1 31 0 4095) ==> f (q + 4) = Bhs k ==>
  linux_answer r v e w d ==> q + 8 = t ==> q + 4 + k = g ==> t < WORD ==> g < WORD ==>
  (!z c nf vf. e = 0 ==> w 0 = v ==> acts ask reply answer K f R W (Mach w z c t h nf vf) P) ==>
  (!z c nf vf. ~(e = 0) ==> acts ask reply answer K f R W (Mach w z c g h nf vf) P) ==>
  acts ask reply answer K f R W (Mach w z c q h nf vf) P
proof
  intro; unfold_at h3 [linux_answer_def]
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have pa "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have pb "WADD (q + 4) 4 = t" { apply wadd_small >> arith }
  have pc "WADD (q + 4) k = g" { apply wadd_small >> { assumption | arith } }
  have low "MOD (w 0) WORD = w 0" { apply within_word; cases h3 >> arith }
  have carry "(alim 1 <= asum 1 0 (agetsp 1 w 0) 4095 F) = (0 < e)"
  { rewrite [agetsp_def, asum_def, alim_def]; simp [low]; cases h3 >> { simp >> arith } }
  apply acts_lift
  apply enter "Ext (AddI 1 0 1 31 0 4095)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, carry, pa]
  simp
  apply enter "Bhs k" { assumption }
  rewrite [go_def, pb, pc]
  apply leave
  by_cases "e = 0" { have ne "~(0 < e)" { arith }; simp [ne]; apply h8 { assumption } { cases h3 >> arith } }
  have ps "0 < e" { arith }; simp [ps]; apply h9; assumption
qed

theorem up_other: !(u:num -> num) d v i. ~(i = d) ==> UPDATE u d v i = u i
proof intro; simp [UPDATE_def, h1] qed
theorem up_same: !(u:num -> num) d v. UPDATE u d v d = v
proof intro; simp [UPDATE_def] qed

define taken (r:num -> num) h a k =
  (a = load 8 h (r 31 + 8) /\ ?z. a + k = z + 1 /\ h z = 0 /\ load 8 h (r 31 + 8 * load 8 h (r 31)) <= z /\
    (!x. load 8 h (r 31 + 8 * load 8 h (r 31)) <= x ==> x < z ==> ~(h x = 0)));
define spanned n (r:num -> num) h a k =
  ((a = 0 /\ k = 0 \/ r 31 <= a /\ a + k <= r 31 + n) /\ (0 < load 8 h (r 31) ==> taken r h a k));

define sized i = (if i = 0 then 6425678848 else if i = 1 then 67108864 else if i = 2 then 16777216 else 23072768);

define stage (room:num -> num) (room_size:num -> num) k (r:num -> num) (h:num -> num) (w:num -> num) (m:num -> num) =
  (w 19 = load 8 h (r 31) /\ w 20 = r 31 + 8 /\ w 31 = r 31 /\ w 49 = k /\
    (!i. 41 <= i ==> i <= 48 ==> w i = r i) /\ (!i. 50 <= i ==> i <= 55 ==> w i = r i) /\
    (!i. i < k ==> w (21 + i) = room i /\ room_size i = sized i) /\
    (!x. m x = h x \/ (m x = 0 /\ ?i. i < k /\ byte_in (room i) (room_size i) x)));

theorem stage_put: !d v room room_size k r h w m. d < 19 ==> stage room room_size k r h w m ==> stage room room_size k r h (UPDATE w d v) m
proof
  intro; unfold_at h2 [stage_def]; unfold [stage_def]
  have off "!i. 19 <= i ==> UPDATE w d v i = w i" { intro; have n "~(i = d)" { arith }; simp [UPDATE_def, n] }
  have o19 "UPDATE w d v 19 = w 19" { apply off; arith }
  have o20 "UPDATE w d v 20 = w 20" { apply off; arith }
  have o31 "UPDATE w d v 31 = w 31" { apply off; arith }
  have o49 "UPDATE w d v 49 = w 49" { apply off; arith }
  rewrite [o19, o20, o31, o49]
  conjs >> { assumption | { intro; have o "UPDATE w d v i = w i" { apply off; arith }; rewrite [o]; apply h6 >> assumption } | { intro; have o "UPDATE w d v i = w i" { apply off; arith }; rewrite [o]; apply h7 >> assumption } |
    { intro; have o "UPDATE w d v (21 + i) = w (21 + i)" { apply off; arith }; rewrite [o]; apply h8; assumption } }
qed

theorem quiet_ghost: !i. ~(40 < i /\ i < 50) ==> ~(i = 1000) ==> ~ghost i
proof intro; intro; unfold_at h3 [ghost_def]; cases h3 { absurd } { have y "40 < i /\ i < 50" { split >> assumption }; absurd } qed

theorem stage_kept: !room room_size k r h w m u. stage room room_size k r h w m ==> (!i. ~(i = 0) ==> ~ghost i ==> u i = w i) ==>
  (!i. 41 <= i ==> i <= 49 ==> u i = w i) ==> k < 9 ==> stage room room_size k r h u m
proof
  intro; unfold_at h1 [stage_def]; unfold [stage_def]
  have off "!i. 19 <= i ==> i <= 40 ==> u i = w i" { intro; apply h2 { arith } { apply quiet_ghost >> { intro; arith } } }
  have far "!i. 50 <= i ==> i <= 55 ==> u i = w i" { intro; apply h2 { arith } { apply quiet_ghost >> { intro; arith } } }
  have o19 "u 19 = w 19" { apply off >> arith }
  have o20 "u 20 = w 20" { apply off >> arith }
  have o31 "u 31 = w 31" { apply off >> arith }
  have o49 "u 49 = w 49" { apply h3 >> arith }
  rewrite [o19, o20, o31, o49]
  conjs >> { assumption | { intro; have o "u i = w i" { apply h3 >> arith }; rewrite [o]; apply h8 >> assumption } | { intro; have o "u i = w i" { apply far >> arith }; rewrite [o]; apply h9 >> assumption } |
    { intro; have o "u (21 + i) = w (21 + i)" { apply off >> arith }; rewrite [o]; apply h10; assumption } }
qed

theorem stage_next: !d v room room_size k r h a m u m1. stage room room_size k r h a m ==> k < 4 ==> (!i. ~(i = 0) ==> ~ghost i ==> u i = a i) ==>
  (!i. 41 <= i ==> i <= 48 ==> u i = a i) ==> u 49 = k + 1 ==> v = room k ==> room_size k = sized k ==> (!i. i < sized k ==> m1 (v + i) = 0) ==>
  framed (byte_in v (sized k)) m m1 ==> d = 21 + k ==> stage room room_size (k + 1) r h (UPDATE u d v) m1
proof
  intro
  have k4 "k < 4" { assumption }
  have dk "d = 21 + k" { assumption }
  have keep "!i. ~(i = 0) ==> ~ghost i ==> u i = a i" { assumption }
  have keep2 "!i. 41 <= i ==> i <= 48 ==> u i = a i" { assumption }
  have u49 "u 49 = k + 1" { assumption }
  have vr "v = room k" { assumption }
  have rs "room_size k = sized k" { assumption }
  have clear "!i. i < sized k ==> m1 (v + i) = 0" { assumption }
  have frame "framed (byte_in v (sized k)) m m1" { assumption }
  unfold_at frame [framed_def, byte_in_def]
  have st "stage room room_size k r h a m" { assumption }
  unfold_at st [stage_def]; unfold [stage_def]
  have b41 "!i. 41 <= i ==> i <= 48 ==> a i = r i" { assumption }
  have b50 "!i. 50 <= i ==> i <= 55 ==> a i = r i" { assumption }
  have br "!i. i < k ==> a (21 + i) = room i /\ room_size i = sized i" { assumption }
  have bm "!x. m x = h x \/ (m x = 0 /\ ?i. i < k /\ byte_in (room i) (room_size i) x)" { assumption }
  have off "!i. 19 <= i ==> i <= 40 ==> ~(i = 21 + k) ==> UPDATE u d v i = a i" { intro; have n "~(i = d)" { arith }; have o "UPDATE u d v i = u i" { apply up_other; assumption }; rewrite [o]; apply keep { arith } { apply quiet_ghost >> { intro; arith } } }
  have far "!i. 41 <= i ==> UPDATE u d v i = u i" { intro; have n "~(i = d)" { arith }; apply up_other; assumption }
  have o19 "UPDATE u d v 19 = a 19" { apply off >> arith }
  have o20 "UPDATE u d v 20 = a 20" { apply off >> arith }
  have o31 "UPDATE u d v 31 = a 31" { apply off >> arith }
  have o49 "UPDATE u d v 49 = u 49" { apply far >> arith }
  rewrite [o19, o20, o31, o49]
  conjs
  { assumption } { assumption } { assumption } { assumption }
  { intro; have o "UPDATE u d v i = u i" { apply far; assumption }; have o1 "u i = a i" { apply keep2 >> assumption }; rewrite [o, o1]; apply b41 >> assumption }
  { intro; have o "UPDATE u d v i = u i" { apply far; arith }; have o1 "u i = a i" { apply keep { arith } { apply quiet_ghost >> { intro; arith } } }; rewrite [o, o1]; apply b50 >> assumption }
  { intro; by_cases "i = k"
    { have ik "i = k" { assumption }; have ed "21 + k = d" { arith }; rewrite [ik, ed]; conjs { have us "UPDATE u d v d = v" { apply up_same }; rewrite [us]; assumption } { assumption } }
    have o "UPDATE u d v (21 + i) = a (21 + i)" { apply off >> arith }; rewrite [o]; apply br; arith }
  intro; by_cases "v <= x /\ x < v + sized k"
  { right; split { have cl "m1 (v + DIFF x v) = 0" { apply clear; diffs; arith }; have xe "v + DIFF x v = x" { diffs; arith }; unfold_at cl [xe]; assumption }
    exists "k"; unfold [byte_in_def]; rewrite [rs]; conjs >> arith }
  have fr "m1 x = m x" { apply h11; assumption }
  rewrite [fr]; note b bm "x"; cases b { left; assumption }
  right; split { assumption }; exists "i"; split { arith } { assumption }
qed

theorem some_size: !i. 0 < sized i
proof
  intro; unfold [sized_def]; by_cases "i = 0" { simp [h1] } by_cases "i = 1" { simp [h2] } by_cases "i = 2" { simp [h3] } simp [h1, h2, h3]
qed

theorem room_asked: !room room_size k q g off d f R W r h w z c m nf vf P K.
  f q = Movz 2 3 ==> f (q + 4) = Ext (Movw 1 0 4 0 0) ==> f (q + 8) = Movz 5 0 ==> f (q + 12) = Movz 3 16418 ==> f (q + 16) = Movz 8 222 ==>
  K (q + 20) ==> f (q + 24) = Ext (AddI 1 0 1 31 0 4095) ==> f (q + 28) = Bhs off ==> f (q + 32) = Mov d 0 ==>
  q + 36 < WORD ==> q + 28 + off = g ==> g < WORD ==> d = 21 + k ==> k < 4 ==> w 0 = 0 ==> w 1 = sized k ==> stage room room_size k r h w m ==>
  (!w z c m nf vf. stage room room_size (k + 1) r h w m ==> acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (q + 36) m nf vf) P) ==>
  (!w z c m nf vf. stage room room_size k r h w m ==> acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c g m nf vf) P) ==>
  acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c q m nf vf) P
proof
  intro
  apply s_movz "q + 4" "2" "3" { assumption } { arith } { arith }
  apply s_neg "q + 8" { assumption } { arith } { arith }
  apply s_movz "q + 12" "5" "0" { assumption } { arith } { arith }
  apply s_movz "q + 16" "3" "16418" { assumption } { arith } { arith }
  apply s_movz "q + 20" "8" "222" { assumption } { arith } { arith }
  obtain "?a:num -> num. a = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE w 2 3) 4 18446744073709551615) 5 0) 3 16418) 8 222" { exists "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE w 2 3) 4 18446744073709551615) 5 0) 3 16418) 8 222"; rewrite [reflexive] }
  have a0 "a 0 = 0" { simp [h20, UPDATE_def, h15] }
  have a1 "a 1 = sized k" { simp [h20, UPDATE_def, h16] }
  have a2 "a 2 = 3" { simp [h20, UPDATE_def] }
  have a3 "a 3 = 16418" { simp [h20, UPDATE_def] }
  have a4 "a 4 = 18446744073709551615" { simp [h20, UPDATE_def] }
  have a5 "a 5 = 0" { simp [h20, UPDATE_def] }
  have a8 "a 8 = 222" { simp [h20, UPDATE_def] }
  have sa "stage room room_size k r h a m" { rewrite [h20]; repeat { apply stage_put { arith } }; assumption }
  have same "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE w 2 3) 4 18446744073709551615) 5 0) 3 16418) 8 222 = a" { rewrite [h20, reflexive] }
  rewrite [same]
  have pos "0 < sized k" { apply some_size }
  have am "map_asked a" { unfold [map_asked_def, call_number_def]; rewrite [a0, a1, a2, a3, a4, a5, a8]; conjs >> { assumption | arith } }
  apply acts_ring { assumption } { unfold [calls_allowed_def]; right; right; right; right; assumption }
  intro
  have copy "!i. k' i = a i" { assumption }
  have given "system_answers room room_size R W k' m w' v e m'" { assumption }
  have told "linux_answer k' v e w' d'" { assumption }
  have km "map_asked k'" { unfold [map_asked_def, call_number_def]; simp [copy, a0, a1, a2, a3, a4, a5, a8, pos] }
  have mapped "map_answer room room_size k' m w' v e m'" { unfold_at given [system_answers_def]; have g5 "map_asked k' ==> map_answer room room_size k' m w' v e m'" { assumption }; apply g5; assumption }
  unfold_at mapped [map_answer_def, others_kept_def, rooms_made_def, bytes_read_def, failures_def]
  have others "!i. 41 <= i ==> i <= 49 ==> ~(i = 49) ==> ~(i = 49) ==> ~(i = 49) ==> ~(i = 44) ==> w' i = k' i" { assumption }
  have fails "w' 44 = k' 44" { assumption }
  have outcome "if e = 0 then v = room (k' 49) /\ k' 1 = room_size (k' 49) /\ w' 49 = k' 49 + 1 /\ (!i. i < k' 1 ==> m' (v + i) = 0) /\ framed (byte_in v (k' 1)) m m' else w' 49 = k' 49 /\ m' = m" { assumption }
  have a49 "a 49 = k" { unfold_at sa [stage_def]; assumption }
  have k49 "k' 49 = k" { rewrite [copy, a49, reflexive] }
  have k1 "k' 1 = sized k" { rewrite [copy, a1, reflexive] }
  have plain "!i. ~(i = 0) ==> ~ghost i ==> w' i = a i" { intro; unfold_at told [linux_answer_def]; have l "!i. ~(i = 0) ==> ~ghost i ==> w' i = k' i" { assumption }; have l1 "w' i = k' i" { apply l >> assumption }; rewrite [l1, copy, reflexive] }
  have ghosts "!i. 41 <= i ==> i <= 48 ==> w' i = a i" { intro; by_cases "i = 44" { have i4 "i = 44" { assumption }; rewrite [i4, fails, copy, reflexive] }; have l1 "w' i = k' i" { apply others >> { assumption | arith } }; rewrite [l1, copy, reflexive] }
  have here "q + 20 + 4 = q + 24" { arith }
  have cmp2 "f (q + 24 + 4) = Bhs off" { have e2 "q + 24 + 4 = q + 28" { arith }; rewrite [e2]; assumption }
  rewrite [here]
  apply s_failed "q + 32" "g" "v" "e" "d'" "off" "k'" { assumption } { assumption } { assumption } { arith } { arith } { arith } { assumption }
  { intro; have e0 "e = 0" { assumption }
    simp_at outcome [e0, k49, k1]
    apply s_mov "q + 36" "d" "0" { assumption } { arith } { arith }
    apply h18
    have w0 "w' 0 = v" { assumption }; rewrite [w0]; have rs "room_size k = sized k" { rewrite [h31, reflexive] }
    apply stage_next "d" "v" "room" "room_size" "k" "r" "h" "a" "m" "w'" "m'" >> { assumption } }
  intro; have e1 "~(e = 0)" { assumption }
  simp_at outcome [e1, k49]
  apply h19; have mm "m' = m" { assumption }; rewrite [mm]
  apply stage_kept "room" "room_size" "k" "r" "h" "a" "m" "w'" { assumption } { assumption } { intro; by_cases "i = 49" { have i7 "i = 49" { assumption }; rewrite [i7, a49]; assumption } apply ghosts >> arith } { arith }
qed

theorem permits_at: !W b n x. permits W b n ==> b <= x ==> x < b + n ==> W x
proof
  intro; unfold_at h1 [permits_def]
  have pw "!i. i < n ==> W (b + i)" { assumption }
  have wx "W (b + DIFF x b)" { apply pw; diffs; arith }
  have xe "b + DIFF x b = x" { diffs; arith }
  unfold_at wx [xe]; assumption
qed

theorem untouched_at: !W lo hi x. untouched W lo hi ==> lo <= x ==> x < hi ==> ~W x
proof
  intro; unfold_at h1 [untouched_def]
  have un "!q. lo <= q /\ q < hi ==> ~W q" { assumption }
  apply un "x" >> assumption
qed

theorem byte_at: !b n x. byte_in b n x ==> b <= x /\ x < b + n
proof intro; unfold_at h1 [byte_in_def]; split >> assumption qed

theorem byte_kept: !room room_size k r h w m x. stage room room_size k r h w m ==> h x < 256 ==> m x < 256
proof
  intro; unfold_at h1 [stage_def]
  have bm "!x. m x = h x \/ (m x = 0 /\ ?i. i < k /\ byte_in (room i) (room_size i) x)" { assumption }
  note b bm "x"; cases b >> arith
qed

theorem image_same: !room room_size k r h w m W lo hi x. stage room room_size k r h w m ==> k <= 4 ==> (!i. i < 4 ==> permits W (room i) (room_size i)) ==>
  untouched W lo hi ==> lo <= x ==> x < hi ==> m x = h x
proof
  intro; unfold_at h1 [stage_def]
  have bm "!x. m x = h x \/ (m x = 0 /\ ?i. i < k /\ byte_in (room i) (room_size i) x)" { assumption }
  note b bm "x"; cases b { assumption }
  have own "!i. i < 4 ==> permits W (room i) (room_size i)" { assumption }
  have pw "permits W (room i) (room_size i)" { apply own; arith }
  have at "byte_in (room i) (room_size i) x" { assumption }
  note atb byte_at "room i" "room_size i" "x"; cases atb
  have wx "W x" { apply permits_at "W" "room i" "room_size i" >> assumption }
  have nw "~W x" { apply untouched_at "W" "lo" "hi" >> assumption }
  absurd
qed

theorem ring_same: !a h m q. rings a h q ==> (!x. q <= x ==> x < q + 4 ==> m x = h x) ==> rings a m q
proof
  intro; unfold_at h1 [rings_def]; unfold [rings_def]
  have e0 "m q = h q" { apply h2 >> arith }
  have e1 "m (q + 1) = h (q + 1)" { apply h2 >> arith }
  have e2 "m (q + 2) = h (q + 2)" { apply h2 >> arith }
  have e3 "m (q + 3) = h (q + 3)" { apply h2 >> arith }
  rewrite [e0, e1, e2, e3]; conjs >> assumption
qed

theorem buffer_kept: !room room_size k r h w m b n. stage room room_size k r h w m ==> buffer b n h ==> buffer b n m
proof
  intro; unfold_at h2 [buffer_def, ordinary_def]; unfold [buffer_def, ordinary_def]; have by "!i. i < n ==> h (b + i) < 256" { assumption }
  conjs { assumption } { intro; apply byte_kept "room" "room_size" "k" "r" "h" "w" { assumption } { apply by; assumption } } { assumption }
qed

theorem refused: !p a n hi k room room_size f R W r h w z c m nf vf P K.
  f (p + 364) = Movz 0 2 ==> f (p + 368) = Movz 8 64 ==> K (p + 372) ==> f (p + 376) = Movz 0 125 ==> f (p + 380) = Branch 18446744073709551532 ==> f (p + 296) = Movz 8 94 ==>
  rings 0 h (p + 300) ==> p + 880 <= hi ==> hi < WORD ==> untouched W p hi ==> (!x. p <= x ==> x < hi ==> R x) ==> (!x. p <= x ==> x < p + 880 ==> h x < 256) ==>
  (!i. i < 4 ==> permits W (room i) (room_size i)) ==> files r h ==> w 1 = p + a ==> w 2 = n ==> a + n <= 880 ==> k <= 4 ==> stage room room_size k r h w m ==>
  (!u z c m nf vf. rings 0 m (p + 300) ==> u 8 = 94 ==> u 0 = 125 ==> P (Mach u z c (p + 300) m nf vf)) ==>
  acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (p + 364) m nf vf) P
proof
  intro
  have st "stage room room_size k r h w m" { assumption }
  have ends "!u z c m nf vf. rings 0 m (p + 300) ==> u 8 = 94 ==> u 0 = 125 ==> P (Mach u z c (p + 300) m nf vf)" { assumption }
  have bell "rings 0 h (p + 300)" { assumption }
  have i1 "w 1 = p + a" { assumption }
  have i2 "w 2 = n" { assumption }
  have fl "files r h" { assumption }
  have codes "!x. p <= x ==> x < p + 880 ==> h x < 256" { assumption }
  have reads "!x. p <= x ==> x < hi ==> R x" { assumption }
  apply s_movz "p + 368" "0" "2" { assumption } { arith } { arith }
  apply s_movz "p + 372" "8" "64" { assumption } { arith } { arith }
  obtain "?u:num -> num. u = UPDATE (UPDATE w 0 2) 8 64" { exists "UPDATE (UPDATE w 0 2) 8 64"; rewrite [reflexive] }
  have same "UPDATE (UPDATE w 0 2) 8 64 = u" { rewrite [h21, reflexive] }
  have u0 "u 0 = 2" { simp [h21, UPDATE_def] }
  have u1 "u 1 = p + a" { simp [h21, UPDATE_def]; assumption }
  have u2 "u 2 = n" { simp [h21, UPDATE_def]; assumption }
  have u8 "u 8 = 64" { simp [h21, UPDATE_def] }
  have su "stage room room_size k r h u m" { rewrite [h21]; repeat { apply stage_put { arith } }; assumption }
  rewrite [same]
  unfold_at fl [files_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]
  have fu "files u m"
  { have su2 "stage room room_size k r h u m" { assumption }; unfold_at su2 [stage_def]
    have far "!i. 50 <= i ==> i <= 55 ==> u i = r i" { assumption }
    have e0 "u 50 = r 50" { apply far >> arith }
    have e1 "u 51 = r 51" { apply far >> arith }
    have e2 "u 52 = r 52" { apply far >> arith }
    have e3 "u 53 = r 53" { apply far >> arith }
    have e4 "u 54 = r 54" { apply far >> arith }
    have e5 "u 55 = r 55" { apply far >> arith }
    unfold [files_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; rewrite [e0, e1, e2, e3, e4, e5]
    conjs >> { apply buffer_kept "room" "room_size" "k" "r" "h" "u" >> assumption } }
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have asked "write_asked R u m"
  { unfold [write_asked_def, call_number_def]; rewrite [u0, u1, u2, u8]; conjs
    { arith } { arith }
    { unfold [buffer_def, ordinary_def]; conjs { arith } { intro; apply byte_kept "room" "room_size" "k" "r" "h" "u" { assumption } { apply codes >> arith } } { arith } }
    { unfold [permits_def]; intro; apply reads >> arith } { assumption } }
  apply acts_ring { assumption } { unfold [calls_allowed_def]; right; left; assumption }
  intro
  have copy "!i. k' i = u i" { assumption }
  have given "system_answers room room_size R W k' m w' v e m'" { assumption }
  have asked2 "write_asked R k' m" { unfold_at asked [write_asked_def, call_number_def, files_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; unfold [write_asked_def, call_number_def, files_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; simp [copy]; conjs >> assumption }
  have answered "write_answer k' m w' v e m'" { unfold_at given [system_answers_def]; have g2 "write_asked R k' m ==> write_answer k' m w' v e m'" { assumption }; apply g2; assumption }
  unfold_at answered [write_answer_def]
  have mm "m' = m" { assumption }
  rewrite [mm]
  have here "p + 372 + 4 = p + 376" { arith }
  rewrite [here]
  apply s_movz "p + 380" "0" "125" { assumption } { arith } { arith }
  apply s_go "p + 296" "18446744073709551532" { assumption } { unfold [WADD_def]; apply arith_mod "p + 380 + 18446744073709551532" "WORD" "1" "p + 296" >> arith }
  apply s_movz "p + 300" "8" "94" { assumption } { arith } { arith }
  apply acts_leave; apply ends
  { apply ring_same "0" "h" { assumption } { intro; apply image_same "room" "room_size" "k" "r" "h" "u" "m" "W" "p" "hi" >> { assumption | arith } } }
  { simp [UPDATE_def] } { simp [UPDATE_def] }
qed

define stops (h:num -> num) a e = (?z. e = z + 1 /\ h z = 0 /\ a <= z /\ (!x. a <= x ==> x < z ==> ~(h x = 0)));

theorem stops_here: !h a. h a = 0 ==> stops h a (a + 1)
proof intro; unfold [stops_def]; exists "a"; conjs >> { assumption | arith | { rewrite [reflexive] } | { intro; have no "F" { arith }; absurd } } qed

theorem stops_later: !h a e. stops h (a + 1) e ==> ~(h a = 0) ==> stops h a e
proof
  intro; unfold_at h1 [stops_def]; cases h1; unfold [stops_def]; exists "z"; conjs >> { assumption | arith | { intro; by_cases "x = a" { have xa "x = a" { assumption }; have hx "h x = 0" { assumption }; unfold_at hx [xa]; absurd }
    have on "!x. a + 1 <= x ==> x < z ==> ~(h x = 0)" { assumption }; have nx "~(h x = 0)" { apply on >> arith }; absurd } }
qed

theorem to_end: !D f R W q last P asking replying answer K (h:num -> num). f q = Ext (Ldst 0 1 9 8 2 1) ==> f (q + 4) = Ext (Cbr 0 1 9 18446744073709551612) ==> q + 8 < WORD ==> last + 1 < WORD ==> h last = 0 ==>
  !w z c nf vf. last = w 8 + D ==> (!x. w 8 <= x ==> x <= last ==> R x /\ h x < 256) ==>
  (!u z c. (!i. ~(i = 8) ==> ~(i = 9) ==> u i = w i) ==> w 8 < u 8 ==> u 8 <= last + 1 ==> stops h (w 8) (u 8) ==> acts asking replying answer K f R W (Mach u z c (q + 8) h nf vf) P) ==>
  acts asking replying answer K f R W (Mach w z c q h nf vf) P
proof
  apply num_induct
  { intro
    have big "WORD = 18446744073709551616" { simp [WORD_def] }
    have range "!x. w 8 <= x ==> x <= last ==> R x /\ h x < 256" { assumption }
    have first "R (w 8) /\ h (w 8) < 256" { apply range >> arith }
    cases first
    have out "!u z c. (!i. ~(i = 8) ==> ~(i = 9) ==> u i = w i) ==> w 8 < u 8 ==> u 8 <= last + 1 ==> stops h (w 8) (u 8) ==> acts asking replying answer K f R W (Mach u z c (q + 8) h nf vf) P" { assumption }
    apply s_byte "q + 4" { assumption } { arith } { arith } { arith } { assumption } { assumption }
    obtain "?u:num -> num. u = UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8))" { exists "UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8))"; rewrite [reflexive] }
    have made "u = UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8))" { assumption }
    have same "UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8)) = u" { rewrite [made, reflexive] }
    have u8 "u 8 = w 8 + 1" { simp [made, UPDATE_def] }
    have u9 "u 9 = h (w 8)" { simp [made, UPDATE_def] }
    have rest "!i. ~(i = 8) ==> ~(i = 9) ==> u i = w i" { intro; simp [made, UPDATE_def]; ifs >> { absurd | rewrite [reflexive] } }
    rewrite [same]
    apply s_cbnz "q + 8" "q" "9" "18446744073709551612" { assumption } { arith } { arith } { arith } { unfold [WADD_def]; apply arith_mod "q + 4 + 18446744073709551612" "WORD" "1" "q" >> arith } { rewrite [u9]; arith }
    { intro; have z9 "h (w 8) = 0" { have g "u 9 = 0" { assumption }; unfold_at g [u9]; assumption }; apply out >> { assumption | arith | { rewrite [u8]; apply stops_here; assumption } } }
    intro; have z0 "h last = 0" { assumption }; have le "last = w 8" { arith }; unfold_at z0 [le]; have z9 "u 9 = 0" { rewrite [u9]; assumption }; absurd }
  intro
    have big "WORD = 18446744073709551616" { simp [WORD_def] }
    have range "!x. w 8 <= x ==> x <= last ==> R x /\ h x < 256" { assumption }
    have first "R (w 8) /\ h (w 8) < 256" { apply range >> arith }
    cases first
    have out "!u z c. (!i. ~(i = 8) ==> ~(i = 9) ==> u i = w i) ==> w 8 < u 8 ==> u 8 <= last + 1 ==> stops h (w 8) (u 8) ==> acts asking replying answer K f R W (Mach u z c (q + 8) h nf vf) P" { assumption }
    apply s_byte "q + 4" { assumption } { arith } { arith } { arith } { assumption } { assumption }
    obtain "?u:num -> num. u = UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8))" { exists "UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8))"; rewrite [reflexive] }
    have made "u = UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8))" { assumption }
    have same "UPDATE (UPDATE w 8 (w 8 + 1)) 9 (h (w 8)) = u" { rewrite [made, reflexive] }
    have u8 "u 8 = w 8 + 1" { simp [made, UPDATE_def] }
    have u9 "u 9 = h (w 8)" { simp [made, UPDATE_def] }
    have rest "!i. ~(i = 8) ==> ~(i = 9) ==> u i = w i" { intro; simp [made, UPDATE_def]; ifs >> { absurd | rewrite [reflexive] } }
    rewrite [same]
    apply s_cbnz "q + 8" "q" "9" "18446744073709551612" { assumption } { arith } { arith } { arith } { unfold [WADD_def]; apply arith_mod "q + 4 + 18446744073709551612" "WORD" "1" "q" >> arith } { rewrite [u9]; arith }
    { intro; have z9 "h (w 8) = 0" { have g "u 9 = 0" { assumption }; unfold_at g [u9]; assumption }; apply out >> { assumption | arith | { rewrite [u8]; apply stops_here; assumption } } }
  intro
  have nz "~(h (w 8) = 0)" { have g "~(u 9 = 0)" { assumption }; unfold_at g [u9]; assumption }
  apply h1 "f" "R" "W" "q" "last" { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { intro; apply range >> arith }
  intro; apply out
  { intro; have a1 "u' i = u i" { apply h14 >> assumption }; rewrite [a1]; apply rest >> assumption } { arith } { arith } { apply stops_later { have g "stops h (u 8) (u' 8)" { assumption }; unfold_at g [u8]; assumption } { assumption } }
qed

theorem stage_link: !d v room room_size k r h w m. d = 30 ==> k <= 4 ==> stage room room_size k r h w m ==> stage room room_size k r h (UPDATE w d v) m
proof
  intro; unfold_at h3 [stage_def]; unfold [stage_def]
  have off "!i. ~(i = 30) ==> UPDATE w d v i = w i" { intro; have n "~(i = d)" { arith }; apply up_other; assumption }
  have o19 "UPDATE w d v 19 = w 19" { apply off; arith }
  have o20 "UPDATE w d v 20 = w 20" { apply off; arith }
  have o31 "UPDATE w d v 31 = w 31" { apply off; arith }
  have o49 "UPDATE w d v 49 = w 49" { apply off; arith }
  rewrite [o19, o20, o31, o49]
  conjs >> { assumption | { intro; have o "UPDATE w d v i = w i" { apply off; arith }; rewrite [o]; apply h7 >> assumption } | { intro; have o "UPDATE w d v i = w i" { apply off; arith }; rewrite [o]; apply h8 >> assumption } |
    { intro; have o "UPDATE w d v (21 + i) = w (21 + i)" { apply off; arith }; rewrite [o]; apply h9; assumption } }
qed

theorem room_here: !room_size k r h w m i d room. stage room room_size k r h w m ==> i < k ==> 21 + i = d ==> w d = room i
proof
  intro; unfold_at h1 [stage_def]
  have at "!i. i < k ==> w (21 + i) = room i /\ room_size i = sized i" { assumption }
  note g at "i"; cases g; have e "d = 21 + i" { arith }; rewrite [e]; assumption
qed

theorem room_sized: !room k r h w m i room_size. stage room room_size k r h w m ==> i < k ==> room_size i = sized i
proof
  intro; unfold_at h1 [stage_def]
  have at "!i. i < k ==> w (21 + i) = room i /\ room_size i = sized i" { assumption }
  note g at "i"; cases g; assumption
qed

define seated (room:num -> num) room_size n p (r:num -> num) (h:num -> num) (u:num -> num) (m:num -> num) =
  (u 30 = p + 296 /\ u 2 = room 0 /\ u 3 = 1606419712 /\ u 4 = room 1 /\ u 5 = 67108864 /\ u 6 = room 2 /\ u 7 = 16777216 /\ u 8 = room 3 /\ u 9 = 5768192 /\
    spanned n r h (u 0) (u 1) /\ stage room room_size 4 r h u m);

theorem inserted_1: !l n v. l < 65536 ==> n < 65536 ==> l + 65536 * n = v ==> MOD (ains (MOD l WORD) 16 16 n) WORD = v
proof
  intro; have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have p1 "pow2 16 = 65536" { simp [pow2_num, pow2_zero] }
  have none "DIV l 65536 = 0" { arith }
  have low "MOD n 65536 = n" { apply arith_mod "n" "65536" "0" "n" >> arith }
  have in "MOD l WORD = l" { apply within_word; arith }
  have out "MOD v WORD = v" { apply within_word; arith }
  have zero "MOD 0 65536 = 0" { arith }
  have sum "l + n * 65536 = v" { arith }
  have d0 "DIFF l 0 = l" { diffs; arith }
  have fit "MOD v 18446744073709551616 = v" { apply arith_mod "v" "18446744073709551616" "0" "v" >> arith }
  rewrite [in]; simp [d0, fit, ains_def, afield_def, p1, none, low, zero, sum, out]
qed

theorem inserted_2: !l n v. l < 4294967296 ==> n < 65536 ==> l + 4294967296 * n = v ==> MOD (ains (MOD l WORD) 32 16 n) WORD = v
proof
  intro; have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have p1 "pow2 16 = 65536" { simp [pow2_num, pow2_zero] }
  have p2 "pow2 32 = 4294967296" { simp [pow2_num, pow2_zero] }
  have none "DIV l 4294967296 = 0" { arith }
  have low "MOD n 65536 = n" { apply arith_mod "n" "65536" "0" "n" >> arith }
  have in "MOD l WORD = l" { apply within_word; arith }
  have out "MOD v WORD = v" { apply within_word; arith }
  have zero "MOD 0 65536 = 0" { arith }
  have sum "l + n * 4294967296 = v" { arith }
  have d0 "DIFF l 0 = l" { diffs; arith }
  have fit "MOD v 18446744073709551616 = v" { apply arith_mod "v" "18446744073709551616" "0" "v" >> arith }
  rewrite [in]; simp [d0, fit, ains_def, afield_def, p1, p2, none, low, zero, sum, out]
qed

theorem loads: !p room room_size n r h f R W K P w z c m nf vf. f (p + 244) = Mov 2 21 ==> f (p + 248) = Movz 3 1280 ==> f (p + 252) = Ext (Movw 1 3 3 1 24512) ==> f (p + 256) = Mov 4 22 ==> f (p + 260) = Movz 5 0 ==> f (p + 264) = Ext (Movw 1 3 5 1 1024) ==> f (p + 268) = Mov 6 23 ==> f (p + 272) = Movz 7 0 ==> f (p + 276) = Ext (Movw 1 3 7 1 256) ==> f (p + 280) = Mov 8 24 ==> f (p + 284) = Movz 9 1024 ==> f (p + 288) = Ext (Movw 1 3 9 1 88) ==> f (p + 292) = Ext (Bl 588) ==> p + 880 < WORD ==>
  spanned n r h (w 0) (w 1) ==> stage room room_size 4 r h w m ==>
  (!u z c m nf vf. seated room room_size n p r h u m ==> P (Mach u z c (p + 880) m nf vf)) ==>
  acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (p + 244) m nf vf) P
proof
  intro
  apply s_mov "p + 248" "2" "21" { assumption } { arith } { arith }
  apply s_movz "p + 252" "3" "1280" { assumption } { arith } { arith }
  apply s_movk "p + 256" "1606419712" "3" "1" "24512" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply s_mov "p + 260" "4" "22" { assumption } { arith } { arith }
  apply s_movz "p + 264" "5" "0" { assumption } { arith } { arith }
  apply s_movk "p + 268" "67108864" "5" "1" "1024" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply s_mov "p + 272" "6" "23" { assumption } { arith } { arith }
  apply s_movz "p + 276" "7" "0" { assumption } { arith } { arith }
  apply s_movk "p + 280" "16777216" "7" "1" "256" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply s_mov "p + 284" "8" "24" { assumption } { arith } { arith }
  apply s_movz "p + 288" "9" "1024" { assumption } { arith } { arith }
  apply s_movk "p + 292" "5768192" "9" "1" "88" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply s_call "p + 296" "p + 880" "588" { assumption } { arith } { arith } { arith } { arith }
  apply acts_leave; apply h17
  have w0 "w 21 = room 0" { apply room_here "room_size" "4" "r" "h" "w" "m" "0" "21" >> { assumption | arith } }
  have w1 "w 22 = room 1" { apply room_here "room_size" "4" "r" "h" "w" "m" "1" "22" >> { assumption | arith } }
  have w2 "w 23 = room 2" { apply room_here "room_size" "4" "r" "h" "w" "m" "2" "23" >> { assumption | arith } }
  have w3 "w 24 = room 3" { apply room_here "room_size" "4" "r" "h" "w" "m" "3" "24" >> { assumption | arith } }
  unfold [seated_def]; conjs >> { { simp [UPDATE_def, w0, w1, w2, w3] } | { simp [UPDATE_def]; assumption } | { apply stage_link { arith } { arith }; repeat { apply stage_put { arith } }; assumption } }
qed

theorem arg_same: !room room_size k r h w m n x. stage room room_size k r h w m ==> k <= 4 ==> (!i. i < 4 ==> separate (room i) (room_size i) (r 31) n) ==>
  r 31 <= x ==> x < r 31 + n ==> m x = h x
proof
  intro; unfold_at h1 [stage_def]
  have bm "!x. m x = h x \/ (m x = 0 /\ ?i. i < k /\ byte_in (room i) (room_size i) x)" { assumption }
  note b bm "x"; cases b { assumption }
  have at "byte_in (room i) (room_size i) x" { assumption }
  note atb byte_at "room i" "room_size i" "x"; cases atb
  have sp "separate (room i) (room_size i) (r 31) n" { have all "!i. i < 4 ==> separate (room i) (room_size i) (r 31) n" { assumption }; apply all; arith }
  unfold_at sp [separate_def]; have no "F" { have four "room_size i = 0 \/ n = 0 \/ room i + room_size i <= r 31 \/ r 31 + n <= room i" { assumption }; cases four >> arith }; absurd
qed

theorem stage_off: !room room_size k r h w m u. stage room room_size k r h w m ==> (!i. 19 <= i ==> u i = w i) ==> stage room room_size k r h u m
proof
  intro; unfold_at h1 [stage_def]; unfold [stage_def]
  have off "!i. 19 <= i ==> u i = w i" { assumption }
  have b41 "!i. 41 <= i ==> i <= 48 ==> w i = r i" { assumption }
  have b50 "!i. 50 <= i ==> i <= 55 ==> w i = r i" { assumption }
  have br "!i. i < k ==> w (21 + i) = room i /\ room_size i = sized i" { assumption }
  have o19 "u 19 = w 19" { apply off; arith }
  have o20 "u 20 = w 20" { apply off; arith }
  have o31 "u 31 = w 31" { apply off; arith }
  have o49 "u 49 = w 49" { apply off; arith }
  rewrite [o19, o20, o31, o49]
  conjs { assumption } { assumption } { assumption } { assumption }
  { intro; have o "u i = w i" { apply off; arith }; rewrite [o]; apply b41 >> assumption }
  { intro; have o "u i = w i" { apply off; arith }; rewrite [o]; apply b50 >> assumption }
  { intro; have o "u (21 + i) = w (21 + i)" { apply off; arith }; rewrite [o]; apply br; assumption }
  assumption
qed

theorem stage_word: !room room_size k r h w m. stage room room_size k r h w m ==> w 19 = load 8 h (r 31) /\ w 20 = r 31 + 8
proof intro; unfold_at h1 [stage_def]; split >> assumption qed

theorem wrapped: !a b s. b < a ==> a <= WORD ==> b + DIFF WORD a = s ==> WSUB b a = s
proof
  intro; unfold [WSUB_def]; note d diff_spec "WORD" "a"
  apply arith_mod "b + DIFF WORD a" "WORD" "0" "s" { arith } { arith }
qed

theorem eight_bytes: !h a. (!j. j < 8 ==> h (a + j) < 256) ==> load 8 h a < WORD
proof
  intro; have k "load 8 h a < octet_limit 8" { apply packed_bound; assumption }; have w "octet_limit 8 = WORD" { apply octet_limit_word }; unfold_at k [w]; assumption
qed

theorem args: !p room room_size n r h f R W K P w z c m nf vf. f (p + 204) = Movz 0 0 ==> f (p + 208) = Movz 1 0 ==> f (p + 212) = Cbz 19 32 ==> f (p + 216) = Ext (Ldst 3 1 0 20 0 0) ==> f (p + 220) = Subi 8 19 1 ==> f (p + 224) = Ldrq 8 20 8 ==> f (p + 228) = Ext (Ldst 0 1 9 8 2 1) ==> f (p + 232) = Ext (Cbr 0 1 9 18446744073709551612) ==> f (p + 236) = Sub 1 8 0 ==> f (p + 240) = Ext (Tbr 1 1 63 112) ==> p + 880 < WORD ==>
  arguments_right r h n ==> buffer (r 31) n h ==> permits R (r 31) n ==> (!i. i < 4 ==> separate (room i) (room_size i) (r 31) n) ==>
  stage room room_size 4 r h w m ==>
  (!w z c nf vf. spanned n r h (w 0) (w 1) ==> stage room room_size 4 r h w m ==> acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (p + 244) m nf vf) P) ==>
  (!w z c nf vf. stage room room_size 4 r h w m ==> acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (p + 352) m nf vf) P) ==>
  acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (p + 204) m nf vf) P
proof
  intro
  have st "stage room room_size 4 r h w m" { assumption }
  have good "!w z c nf vf. spanned n r h (w 0) (w 1) ==> stage room room_size 4 r h w m ==> acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (p + 244) m nf vf) P" { assumption }
  have bad "!w z c nf vf. stage room room_size 4 r h w m ==> acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach w z c (p + 352) m nf vf) P" { assumption }
  have apart "!i. i < 4 ==> separate (room i) (room_size i) (r 31) n" { assumption }
  have may "permits R (r 31) n" { assumption }
  have right "arguments_right r h n" { assumption }
  unfold_at right [arguments_right_def, stack_end_def]
  have fits "8 * (load 8 h (r 31) + 1) <= n" { assumption }
  have last0 "h (r 31 + DIFF n 1) = 0" { assumption }
  have inside "!i. i < load 8 h (r 31) ==> r 31 <= load 8 h (r 31 + 8 * (i + 1)) /\ load 8 h (r 31 + 8 * (i + 1)) < r 31 + n" { assumption }
  have buf "buffer (r 31) n h" { assumption }
  unfold_at buf [buffer_def, ordinary_def]
  have small "!i. i < n ==> h (r 31 + i) < 256" { assumption }
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have seen "!x. r 31 <= x ==> x < r 31 + n ==> m x = h x" { intro; apply arg_same "room" "room_size" "4" "r" "h" "w" "m" "n" >> { assumption | arith } }
  have mild "!x. r 31 <= x ==> x < r 31 + n ==> h x < 256" { intro; have g "h (r 31 + DIFF x (r 31)) < 256" { apply small; diffs; arith }; have xe "r 31 + DIFF x (r 31) = x" { diffs; arith }; unfold_at g [xe]; assumption }
  have whole "!a. r 31 <= a ==> a + 8 <= r 31 + n ==> load 8 m a = load 8 h a /\ load 8 h a < WORD /\ (!j. j < 8 ==> R (a + j))"
  { intro; conjs { apply load_same; intro; apply seen >> arith } { apply eight_bytes; intro; apply mild >> arith } { intro; apply permits_at "R" "r 31" "n" >> { assumption | arith } } }
  note sw stage_word "room" "room_size" "4" "r" "h" "w" "m"; cases sw
  apply s_movz "p + 208" "0" "0" { assumption } { arith } { arith }
  apply s_movz "p + 212" "1" "0" { assumption } { arith } { arith }
  obtain "?u:num -> num. u = UPDATE (UPDATE w 0 0) 1 0" { exists "UPDATE (UPDATE w 0 0) 1 0"; rewrite [reflexive] }
  have made "u = UPDATE (UPDATE w 0 0) 1 0" { assumption }
  have same "UPDATE (UPDATE w 0 0) 1 0 = u" { rewrite [made, reflexive] }
  have u0 "u 0 = 0" { simp [made, UPDATE_def] }
  have u1 "u 1 = 0" { simp [made, UPDATE_def] }
  have w19 "w 19 = load 8 h (r 31)" { assumption }
  have w20 "w 20 = r 31 + 8" { assumption }
  have u19 "u 19 = load 8 h (r 31)" { simp [made, UPDATE_def]; assumption }
  have u20 "u 20 = r 31 + 8" { simp [made, UPDATE_def]; assumption }
  have su "stage room room_size 4 r h u m" { rewrite [made]; repeat { apply stage_put { arith } }; assumption }
  rewrite [same]
  apply s_cbz "p + 216" "p + 244" "19" "32" { assumption } { arith } { arith } { arith } { arith }
  { intro; apply good { unfold [spanned_def]; split { left; split >> assumption } { intro; have no "F" { arith }; absurd } } { assumption } }
  intro
  have some "~(load 8 h (r 31) = 0)" { arith }
  obtain "?g. g = DIFF (load 8 h (r 31)) 1" { exists "DIFF (load 8 h (r 31)) 1"; rewrite [reflexive] }
  have gl "load 8 h (r 31) = g + 1" { diffs; arith }
  have e1 "r 31 + 8 * (0 + 1) = r 31 + 8" { arith }
  have ix "r 31 <= load 8 h (r 31 + 8 * (0 + 1)) /\ load 8 h (r 31 + 8 * (0 + 1)) < r 31 + n" { apply inside; arith }
  unfold_at ix [e1]
  have first "r 31 <= load 8 h (r 31 + 8) /\ load 8 h (r 31 + 8) < r 31 + n" { split >> assumption }
  have e2 "r 31 + 8 * (g + 1) = r 31 + 8 + 8 * g" { arith }
  have iy "r 31 <= load 8 h (r 31 + 8 * (g + 1)) /\ load 8 h (r 31 + 8 * (g + 1)) < r 31 + n" { apply inside; arith }
  unfold_at iy [e2]
  have second "r 31 <= load 8 h (r 31 + 8 + 8 * g) /\ load 8 h (r 31 + 8 + 8 * g) < r 31 + n" { split >> assumption }
  have wf "load 8 m (r 31 + 8) = load 8 h (r 31 + 8) /\ load 8 h (r 31 + 8) < WORD /\ (!j. j < 8 ==> R (r 31 + 8 + j))" { apply whole >> arith }
  have wg "load 8 m (r 31 + 8 + 8 * g) = load 8 h (r 31 + 8 + 8 * g) /\ load 8 h (r 31 + 8 + 8 * g) < WORD /\ (!j. j < 8 ==> R (r 31 + 8 + 8 * g + j))" { apply whole >> arith }
  obtain "?a. a = load 8 h (r 31 + 8)" { exists "load 8 h (r 31 + 8)"; rewrite [reflexive] }
  have an "load 8 h (r 31 + 8) = a" { arith }
  obtain "?b. b = load 8 h (r 31 + 8 + 8 * g)" { exists "load 8 h (r 31 + 8 + 8 * g)"; rewrite [reflexive] }
  have bn "load 8 h (r 31 + 8 + 8 * g) = b" { arith }
  unfold_at wf [an]; unfold_at wg [bn]; unfold_at first [an]; unfold_at second [bn]
  have la "load 8 m (r 31 + 8) = a" { assumption }
  have lb "load 8 m (r 31 + 8 + 8 * g) = b" { assumption }
  apply s_first "p + 220" { assumption } { arith } { arith } { rewrite [u20]; arith } { rewrite [u20]; assumption } { rewrite [u20, la]; assumption }
  rewrite [u20, la]
  apply s_subi "p + 224" "g" "8" "19" "1" { assumption } { arith } { arith } { simp [UPDATE_def]; arith } { simp [UPDATE_def]; arith }
  have at8 "UPDATE (UPDATE u 0 a) 8 g 8 = g" { apply up_same }
  have at20 "UPDATE (UPDATE u 0 a) 8 g 20 = r 31 + 8" { simp [UPDATE_def]; assumption }
  apply s_ldrq "p + 228" "8" "20" "8" { assumption } { arith } { arith } { rewrite [at8, at20]; arith } { rewrite [at8, at20]; assumption }
  rewrite [at8, at20, lb]
  obtain "?v:num -> num. v = UPDATE (UPDATE (UPDATE u 0 a) 8 g) 8 b" { exists "UPDATE (UPDATE (UPDATE u 0 a) 8 g) 8 b"; rewrite [reflexive] }
  have vmade "v = UPDATE (UPDATE (UPDATE u 0 a) 8 g) 8 b" { assumption }
  have vsame "UPDATE (UPDATE (UPDATE u 0 a) 8 g) 8 b = v" { rewrite [vmade, reflexive] }
  have v0 "v 0 = a" { simp [vmade, UPDATE_def] }
  have v8 "v 8 = b" { simp [vmade, UPDATE_def] }
  have sv "stage room room_size 4 r h v m" { rewrite [vmade]; repeat { apply stage_put { arith } }; assumption }
  rewrite [vsame]
  have here "p + 228 + 4 = p + 232" { arith }
  apply to_end "DIFF (r 31 + DIFF n 1) b" "f" "R" "W" "p + 228" "r 31 + DIFF n 1" { assumption } { rewrite [here]; assumption } { arith } { diffs; arith }
  { have se "m (r 31 + DIFF n 1) = h (r 31 + DIFF n 1)" { apply seen >> { diffs; arith } }; rewrite [se]; assumption }
  { rewrite [v8]; diffs; arith }
  { rewrite [v8]; intro; split { apply permits_at "R" "r 31" "n" >> { assumption | { diffs; arith } } } { have se "m x = h x" { apply seen >> { diffs; arith } }; rewrite [se]; apply mild >> { diffs; arith } } }
  intro
  have keeps "!i. ~(i = 8) ==> ~(i = 9) ==> u' i = v i" { assumption }
  have next "p + 228 + 8 = p + 236" { arith }
  rewrite [next]
  have x0 "u' 0 = a" { have k "u' 0 = v 0" { apply keeps >> arith }; rewrite [k]; assumption }
  have lim "u' 8 <= r 31 + n" { diffs; arith }
  have low "b < u' 8" { arith }
  have sx "stage room room_size 4 r h u' m" { apply stage_off "room" "room_size" "4" "r" "h" "v" { assumption } { intro; apply keeps >> arith } }
  apply s_sub "p + 240" "1" "8" "0" { assumption } { arith } { arith }
  rewrite [x0]
  obtain "?y:num -> num. y = UPDATE u' 1 (WSUB (u' 8) a)" { exists "UPDATE u' 1 (WSUB (u' 8) a)"; rewrite [reflexive] }
  have ymade "y = UPDATE u' 1 (WSUB (u' 8) a)" { assumption }
  have ysame "UPDATE u' 1 (WSUB (u' 8) a) = y" { rewrite [ymade, reflexive] }
  have y1 "y 1 = WSUB (u' 8) a" { simp [ymade, UPDATE_def] }
  have y0 "y 0 = a" { simp [ymade, UPDATE_def]; assumption }
  have sy "stage room room_size 4 r h y m" { rewrite [ymade]; apply stage_put { arith }; assumption }
  rewrite [ysame]
  have further "p + 240 + 112 = p + 352" { arith }
  by_cases "a <= u' 8"
  { have dv "WSUB (u' 8) a = DIFF (u' 8) a" { apply wsub_small { diffs; arith } { arith } }
    have y2 "y 1 = DIFF (u' 8) a" { rewrite [y1, dv, reflexive] }
    apply s_top "p + 244" { assumption } { arith } { arith } { arith } { rewrite [y2]; diffs; arith }
    { intro; apply good
      { rewrite [y0, y2]; unfold [spanned_def]; split { right; split { assumption } { diffs; arith } }
        intro; unfold [taken_def]; split { arith }
        have ends "stops m (v 8) (u' 8)" { assumption }; unfold_at ends [v8, stops_def]
        have place "r 31 + 8 * load 8 h (r 31) = r 31 + 8 + 8 * g" { rewrite [gl]; arith }
        have z8 "u' 8 = z + 1" { assumption }
        have hz "h z = 0" { have mz "m z = 0" { assumption }; have se "m z = h z" { apply seen >> arith }; unfold_at mz [se]; assumption }
        rewrite [place, bn]; exists "z"; conjs >> { assumption | { diffs; arith } | { intro; have full "!x. b <= x ==> x < z ==> ~(m x = 0)" { assumption }; have nx "~(m x = 0)" { apply full >> assumption }; have se "m x = h x" { apply seen >> arith }; unfold_at nx [se]; absurd } } }
      { assumption } }
    intro; have no "F" { have y3 "9223372036854775808 <= y 1" { assumption }; unfold_at y3 [y2]; diffs; arith }; absurd }
  have dw "WSUB (u' 8) a = u' 8 + DIFF WORD a" { apply wrapped { arith } { arith } { rewrite [reflexive] } }
  have y2 "y 1 = u' 8 + DIFF WORD a" { rewrite [y1, dw, reflexive] }
  apply s_top "p + 244" { assumption } { arith } { arith } { arith } { rewrite [y2]; diffs; arith }
  { intro; have no "F" { have y3 "y 1 < 9223372036854775808" { assumption }; unfold_at y3 [y2]; diffs; arith }; absurd }
  intro; rewrite [further]; apply bad; assumption
qed

theorem begins: !p hi room room_size n r h f R W K P z c nf vf.
  f p = Ldrx 19 0 ==> f (p + 4) = Spadd 20 8 ==> f (p + 8) = Movz 0 0 ==> f (p + 12) = Movz 1 5120 ==> f (p + 16) = Ext (Movw 1 3 1 1 32512) ==> f (p + 20) = Ext (Movw 1 3 1 2 1) ==> f (p + 24) = Movz 2 3 ==> f (p + 28) = Ext (Movw 1 0 4 0 0) ==> f (p + 32) = Movz 5 0 ==> f (p + 36) = Movz 3 16418 ==> f (p + 40) = Movz 8 222 ==> f (p + 48) = Ext (AddI 1 0 1 31 0 4095) ==> f (p + 52) = Bhs 252 ==> f (p + 56) = Mov 21 0 ==> f (p + 60) = Movz 0 0 ==> f (p + 64) = Movz 1 0 ==> f (p + 68) = Ext (Movw 1 3 1 1 1024) ==> f (p + 72) = Movz 2 3 ==> f (p + 76) = Ext (Movw 1 0 4 0 0) ==> f (p + 80) = Movz 5 0 ==> f (p + 84) = Movz 3 16418 ==> f (p + 88) = Movz 8 222 ==> f (p + 96) = Ext (AddI 1 0 1 31 0 4095) ==> f (p + 100) = Bhs 216 ==> f (p + 104) = Mov 22 0 ==> f (p + 108) = Movz 0 0 ==> f (p + 112) = Movz 1 0 ==> f (p + 116) = Ext (Movw 1 3 1 1 256) ==> f (p + 120) = Movz 2 3 ==> f (p + 124) = Ext (Movw 1 0 4 0 0) ==> f (p + 128) = Movz 5 0 ==> f (p + 132) = Movz 3 16418 ==> f (p + 136) = Movz 8 222 ==> f (p + 144) = Ext (AddI 1 0 1 31 0 4095) ==> f (p + 148) = Bhs 180 ==> f (p + 152) = Mov 23 0 ==> f (p + 156) = Movz 0 0 ==> f (p + 160) = Movz 1 4096 ==> f (p + 164) = Ext (Movw 1 3 1 1 352) ==> f (p + 168) = Movz 2 3 ==> f (p + 172) = Ext (Movw 1 0 4 0 0) ==> f (p + 176) = Movz 5 0 ==> f (p + 180) = Movz 3 16418 ==> f (p + 184) = Movz 8 222 ==> f (p + 192) = Ext (AddI 1 0 1 31 0 4095) ==> f (p + 196) = Bhs 144 ==> f (p + 200) = Mov 24 0 ==> f (p + 204) = Movz 0 0 ==> f (p + 208) = Movz 1 0 ==> f (p + 212) = Cbz 19 32 ==> f (p + 216) = Ext (Ldst 3 1 0 20 0 0) ==> f (p + 220) = Subi 8 19 1 ==> f (p + 224) = Ldrq 8 20 8 ==> f (p + 228) = Ext (Ldst 0 1 9 8 2 1) ==> f (p + 232) = Ext (Cbr 0 1 9 18446744073709551612) ==> f (p + 236) = Sub 1 8 0 ==> f (p + 240) = Ext (Tbr 1 1 63 112) ==> f (p + 244) = Mov 2 21 ==> f (p + 248) = Movz 3 1280 ==> f (p + 252) = Ext (Movw 1 3 3 1 24512) ==> f (p + 256) = Mov 4 22 ==> f (p + 260) = Movz 5 0 ==> f (p + 264) = Ext (Movw 1 3 5 1 1024) ==> f (p + 268) = Mov 6 23 ==> f (p + 272) = Movz 7 0 ==> f (p + 276) = Ext (Movw 1 3 7 1 256) ==> f (p + 280) = Mov 8 24 ==> f (p + 284) = Movz 9 1024 ==> f (p + 288) = Ext (Movw 1 3 9 1 88) ==> f (p + 292) = Ext (Bl 588) ==> f (p + 296) = Movz 8 94 ==> f (p + 304) = Adr 1 80 ==> f (p + 308) = Movz 2 112 ==> f (p + 312) = Branch 52 ==> f (p + 316) = Adr 1 180 ==> f (p + 320) = Movz 2 116 ==> f (p + 324) = Branch 40 ==> f (p + 328) = Adr 1 284 ==> f (p + 332) = Movz 2 114 ==> f (p + 336) = Branch 28 ==> f (p + 340) = Ext (Pcrel 0 1 386) ==> f (p + 344) = Movz 2 116 ==> f (p + 348) = Branch 16 ==> f (p + 352) = Ext (Pcrel 0 1 490) ==> f (p + 356) = Movz 2 34 ==> f (p + 360) = Branch 4 ==> f (p + 364) = Movz 0 2 ==> f (p + 368) = Movz 8 64 ==> f (p + 376) = Movz 0 125 ==> f (p + 380) = Branch 18446744073709551532 ==> K (p + 44) ==> K (p + 92) ==> K (p + 140) ==> K (p + 188) ==> K (p + 372) ==>
  rings 0 h (p + 300) ==> p + 880 <= hi ==> hi < WORD ==> untouched W p hi ==> (!x. p <= x ==> x < hi ==> R x) ==> (!x. p <= x ==> x < p + 880 ==> h x < 256) ==>
  (!i. i < 4 ==> permits W (room i) (room_size i)) ==> files r h ==> r 49 = 0 ==> MOD (r 31) 16 = 0 ==>
  arguments_right r h n ==> buffer (r 31) n h ==> permits R (r 31) n ==> (!i. i < 4 ==> separate (room i) (room_size i) (r 31) n) ==>
  (!u z c m nf vf. seated room room_size n p r h u m ==> P (Mach u z c (p + 880) m nf vf)) ==>
  (!u z c m nf vf. rings 0 m (p + 300) ==> u 8 = 94 ==> u 0 = 125 ==> P (Mach u z c (p + 300) m nf vf)) ==>
  acts calls_allowed (system_answers room room_size) linux_answer K f R W (Mach r z c p h nf vf) P
proof
  intro
  have ends "!u z c m nf vf. rings 0 m (p + 300) ==> u 8 = 94 ==> u 0 = 125 ==> P (Mach u z c (p + 300) m nf vf)" { assumption }
  have enters "!u z c m nf vf. seated room room_size n p r h u m ==> P (Mach u z c (p + 880) m nf vf)" { assumption }
  have right "arguments_right r h n" { assumption }
  unfold_at right [arguments_right_def, stack_end_def]
  have fits "8 * (load 8 h (r 31) + 1) <= n" { assumption }
  have buf "buffer (r 31) n h" { assumption }
  unfold_at buf [buffer_def, ordinary_def]
  have may "permits R (r 31) n" { assumption }
  have z31 "r 31 + 0 = r 31" { arith }
  apply s_ldrsp "p + 4" "19" "0" { assumption } { arith } { arith } { assumption } { arith } { intro; apply permits_at "R" "r 31" "n" >> { assumption | arith } }
  rewrite [z31]
  apply s_spadd "p + 8" "r 31 + 8" "20" "8" { assumption } { arith } { arith } { simp [UPDATE_def] } { arith }
  have s0 "stage room room_size 0 r h (UPDATE (UPDATE r 19 (load 8 h (r 31))) 20 (r 31 + 8)) h"
  { unfold [stage_def]; conjs >> { { simp [UPDATE_def] } | { simp [UPDATE_def]; assumption } | { intro; have n1 "~(i = 19)" { arith }; have n2 "~(i = 20)" { arith }; simp [UPDATE_def, n1, n2] } | { intro; have no "F" { arith }; absurd } | { intro; left; rewrite [reflexive] } } }
  obtain "?w0:num -> num. w0 = UPDATE (UPDATE r 19 (load 8 h (r 31))) 20 (r 31 + 8)" { exists "UPDATE (UPDATE r 19 (load 8 h (r 31))) 20 (r 31 + 8)"; rewrite [reflexive] }
  have made "w0 = UPDATE (UPDATE r 19 (load 8 h (r 31))) 20 (r 31 + 8)" { assumption }
  have same "UPDATE (UPDATE r 19 (load 8 h (r 31))) 20 (r 31 + 8) = w0" { rewrite [made, reflexive] }
  unfold_at s0 [same]; rewrite [same]
  apply s_movz "p + 12" "0" "0" { assumption } { arith } { arith }
  apply s_movz "p + 16" "1" "5120" { assumption } { arith } { arith }
  apply s_movk "p + 20" "2130711552" "1" "1" "32512" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply s_movk "p + 24" "6425678848" "1" "2" "1" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_2 >> arith }
  apply room_asked "room" "room_size" "0" "p + 24" "p + 304" "252" "21" "f" "R" "W" "r" "h"
  { assumption }
  { have e "p + 24 + 4 = p + 28" { arith }; rewrite [e]; assumption }
  { have e "p + 24 + 8 = p + 32" { arith }; rewrite [e]; assumption }
  { have e "p + 24 + 12 = p + 36" { arith }; rewrite [e]; assumption }
  { have e "p + 24 + 16 = p + 40" { arith }; rewrite [e]; assumption }
  { have e "p + 24 + 20 = p + 44" { arith }; rewrite [e]; assumption }
  { have e "p + 24 + 24 = p + 48" { arith }; rewrite [e]; assumption }
  { have e "p + 24 + 28 = p + 52" { arith }; rewrite [e]; assumption }
  { have e "p + 24 + 32 = p + 56" { arith }; rewrite [e]; assumption }
  { arith } { arith } { arith } { arith } { arith } { simp [UPDATE_def] } { simp [UPDATE_def, sized_def] } { repeat { apply stage_put { arith } }; assumption }
  { intro_as "w1"; intro_as "z1"; intro_as "c1"; intro_as "m1"; intro
  have kk0 "0 + 1 = 1" { arith }; have s1 "stage room room_size (0 + 1) r h w1 m1" { assumption }; unfold_at s1 [kk0]
  have go0 "p + 24 + 36 = p + 60" { arith }; rewrite [go0]
  apply s_movz "p + 64" "0" "0" { assumption } { arith } { arith }
  apply s_movz "p + 68" "1" "0" { assumption } { arith } { arith }
  apply s_movk "p + 72" "67108864" "1" "1" "1024" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply room_asked "room" "room_size" "1" "p + 72" "p + 316" "216" "22" "f" "R" "W" "r" "h"
  { assumption }
  { have e "p + 72 + 4 = p + 76" { arith }; rewrite [e]; assumption }
  { have e "p + 72 + 8 = p + 80" { arith }; rewrite [e]; assumption }
  { have e "p + 72 + 12 = p + 84" { arith }; rewrite [e]; assumption }
  { have e "p + 72 + 16 = p + 88" { arith }; rewrite [e]; assumption }
  { have e "p + 72 + 20 = p + 92" { arith }; rewrite [e]; assumption }
  { have e "p + 72 + 24 = p + 96" { arith }; rewrite [e]; assumption }
  { have e "p + 72 + 28 = p + 100" { arith }; rewrite [e]; assumption }
  { have e "p + 72 + 32 = p + 104" { arith }; rewrite [e]; assumption }
  { arith } { arith } { arith } { arith } { arith } { simp [UPDATE_def] } { simp [UPDATE_def, sized_def] } { repeat { apply stage_put { arith } }; assumption }
  { intro_as "w2"; intro_as "z2"; intro_as "c2"; intro_as "m2"; intro
  have kk1 "1 + 1 = 2" { arith }; have s2 "stage room room_size (1 + 1) r h w2 m2" { assumption }; unfold_at s2 [kk1]
  have go1 "p + 72 + 36 = p + 108" { arith }; rewrite [go1]
  apply s_movz "p + 112" "0" "0" { assumption } { arith } { arith }
  apply s_movz "p + 116" "1" "0" { assumption } { arith } { arith }
  apply s_movk "p + 120" "16777216" "1" "1" "256" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply room_asked "room" "room_size" "2" "p + 120" "p + 328" "180" "23" "f" "R" "W" "r" "h"
  { assumption }
  { have e "p + 120 + 4 = p + 124" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 8 = p + 128" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 12 = p + 132" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 16 = p + 136" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 20 = p + 140" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 24 = p + 144" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 28 = p + 148" { arith }; rewrite [e]; assumption }
  { have e "p + 120 + 32 = p + 152" { arith }; rewrite [e]; assumption }
  { arith } { arith } { arith } { arith } { arith } { simp [UPDATE_def] } { simp [UPDATE_def, sized_def] } { repeat { apply stage_put { arith } }; assumption }
  { intro_as "w3"; intro_as "z3"; intro_as "c3"; intro_as "m3"; intro
  have kk2 "2 + 1 = 3" { arith }; have s3 "stage room room_size (2 + 1) r h w3 m3" { assumption }; unfold_at s3 [kk2]
  have go2 "p + 120 + 36 = p + 156" { arith }; rewrite [go2]
  apply s_movz "p + 160" "0" "0" { assumption } { arith } { arith }
  apply s_movz "p + 164" "1" "4096" { assumption } { arith } { arith }
  apply s_movk "p + 168" "23072768" "1" "1" "352" { assumption } { arith } { arith } { arith } { simp [UPDATE_def]; apply inserted_1 >> arith }
  apply room_asked "room" "room_size" "3" "p + 168" "p + 340" "144" "24" "f" "R" "W" "r" "h"
  { assumption }
  { have e "p + 168 + 4 = p + 172" { arith }; rewrite [e]; assumption }
  { have e "p + 168 + 8 = p + 176" { arith }; rewrite [e]; assumption }
  { have e "p + 168 + 12 = p + 180" { arith }; rewrite [e]; assumption }
  { have e "p + 168 + 16 = p + 184" { arith }; rewrite [e]; assumption }
  { have e "p + 168 + 20 = p + 188" { arith }; rewrite [e]; assumption }
  { have e "p + 168 + 24 = p + 192" { arith }; rewrite [e]; assumption }
  { have e "p + 168 + 28 = p + 196" { arith }; rewrite [e]; assumption }
  { have e "p + 168 + 32 = p + 200" { arith }; rewrite [e]; assumption }
  { arith } { arith } { arith } { arith } { arith } { simp [UPDATE_def] } { simp [UPDATE_def, sized_def] } { repeat { apply stage_put { arith } }; assumption }
  { intro_as "w4"; intro_as "z4"; intro_as "c4"; intro_as "m4"; intro
  have kk3 "3 + 1 = 4" { arith }; have s4 "stage room room_size (3 + 1) r h w4 m4" { assumption }; unfold_at s4 [kk3]
  have go3 "p + 168 + 36 = p + 204" { arith }; rewrite [go3]
  apply args "p" "room" "room_size" "n" "r" "h" "f" "R" "W" "K" "P" "w4" >> { assumption | arith | { intro; apply loads "p" "room" "room_size" "n" "r" "h" "f" "R" "W" "K" "P" >> { assumption | arith } } | { intro; apply s_adr2 "p + 356" "1" "490" "p + 842" { assumption } { arith } { arith } { arith } { arith } { arith }
    apply s_movz "p + 360" "2" "34" { assumption } { arith } { arith }
    apply s_go "p + 364" "4" { assumption } { apply wadd_small >> arith }
    apply refused "p" "842" "34" "hi" "4" "room" "room_size" "f" "R" "W" "r" "h" >> { assumption | { simp [UPDATE_def] } | arith | { repeat { apply stage_put { arith } }; assumption } | { intro; apply ends >> assumption } } } }
  }
  { intro; apply s_adr2 "p + 344" "1" "386" "p + 726" { assumption } { arith } { arith } { arith } { arith } { arith }
    apply s_movz "p + 348" "2" "116" { assumption } { arith } { arith }
    apply s_go "p + 364" "16" { assumption } { apply wadd_small >> arith }
    apply refused "p" "726" "116" "hi" "3" "room" "room_size" "f" "R" "W" "r" "h" >> { assumption | { simp [UPDATE_def] } | arith | { repeat { apply stage_put { arith } }; assumption } | { intro; apply ends >> assumption } } }
  }
  { intro; apply s_adr "p + 332" "1" "284" "p + 612" { assumption } { arith } { arith } { arith } { arith }
    apply s_movz "p + 336" "2" "114" { assumption } { arith } { arith }
    apply s_go "p + 364" "28" { assumption } { apply wadd_small >> arith }
    apply refused "p" "612" "114" "hi" "2" "room" "room_size" "f" "R" "W" "r" "h" >> { assumption | { simp [UPDATE_def] } | arith | { repeat { apply stage_put { arith } }; assumption } | { intro; apply ends >> assumption } } }
  }
  { intro; apply s_adr "p + 320" "1" "180" "p + 496" { assumption } { arith } { arith } { arith } { arith }
    apply s_movz "p + 324" "2" "116" { assumption } { arith } { arith }
    apply s_go "p + 364" "40" { assumption } { apply wadd_small >> arith }
    apply refused "p" "496" "116" "hi" "1" "room" "room_size" "f" "R" "W" "r" "h" >> { assumption | { simp [UPDATE_def] } | arith | { repeat { apply stage_put { arith } }; assumption } | { intro; apply ends >> assumption } } }
  }
  { intro; apply s_adr "p + 308" "1" "80" "p + 384" { assumption } { arith } { arith } { arith } { arith }
    apply s_movz "p + 312" "2" "112" { assumption } { arith } { arith }
    apply s_go "p + 364" "52" { assumption } { apply wadd_small >> arith }
    apply refused "p" "384" "112" "hi" "0" "room" "room_size" "f" "R" "W" "r" "h" >> { assumption | { simp [UPDATE_def] } | arith | { repeat { apply stage_put { arith } }; assumption } | { intro; apply ends >> assumption } } }
qed

define start_code = (Cons (Ldrx 19 0) (Cons (Spadd 20 8) (Cons (Movz 0 0) (Cons (Movz 1 5120) (Cons (Ext (Movw 1 3 1 1 32512)) (Cons (Ext (Movw 1 3 1 2 1)) (Cons (Movz 2 3) (Cons (Ext (Movw 1 0 4 0 0)) (Cons (Movz 5 0) (Cons (Movz 3 16418) (Cons (Movz 8 222) (Cons (Undefined) (Cons (Ext (AddI 1 0 1 31 0 4095)) (Cons (Bhs 252) (Cons (Mov 21 0) (Cons (Movz 0 0) (Cons (Movz 1 0) (Cons (Ext (Movw 1 3 1 1 1024)) (Cons (Movz 2 3) (Cons (Ext (Movw 1 0 4 0 0)) (Cons (Movz 5 0) (Cons (Movz 3 16418) (Cons (Movz 8 222) (Cons (Undefined) (Cons (Ext (AddI 1 0 1 31 0 4095)) (Cons (Bhs 216) (Cons (Mov 22 0) (Cons (Movz 0 0) (Cons (Movz 1 0) (Cons (Ext (Movw 1 3 1 1 256)) (Cons (Movz 2 3) (Cons (Ext (Movw 1 0 4 0 0)) (Cons (Movz 5 0) (Cons (Movz 3 16418) (Cons (Movz 8 222) (Cons (Undefined) (Cons (Ext (AddI 1 0 1 31 0 4095)) (Cons (Bhs 180) (Cons (Mov 23 0) (Cons (Movz 0 0) (Cons (Movz 1 4096) (Cons (Ext (Movw 1 3 1 1 352)) (Cons (Movz 2 3) (Cons (Ext (Movw 1 0 4 0 0)) (Cons (Movz 5 0) (Cons (Movz 3 16418) (Cons (Movz 8 222) (Cons (Undefined) (Cons (Ext (AddI 1 0 1 31 0 4095)) (Cons (Bhs 144) (Cons (Mov 24 0) (Cons (Movz 0 0) (Cons (Movz 1 0) (Cons (Cbz 19 32) (Cons (Ext (Ldst 3 1 0 20 0 0)) (Cons (Subi 8 19 1) (Cons (Ldrq 8 20 8) (Cons (Ext (Ldst 0 1 9 8 2 1)) (Cons (Ext (Cbr 0 1 9 18446744073709551612)) (Cons (Sub 1 8 0) (Cons (Ext (Tbr 1 1 63 112)) (Cons (Mov 2 21) (Cons (Movz 3 1280) (Cons (Ext (Movw 1 3 3 1 24512)) (Cons (Mov 4 22) (Cons (Movz 5 0) (Cons (Ext (Movw 1 3 5 1 1024)) (Cons (Mov 6 23) (Cons (Movz 7 0) (Cons (Ext (Movw 1 3 7 1 256)) (Cons (Mov 8 24) (Cons (Movz 9 1024) (Cons (Ext (Movw 1 3 9 1 88)) (Cons (Ext (Bl 588)) (Cons (Movz 8 94) (Cons (Undefined) (Cons (Adr 1 80) (Cons (Movz 2 112) (Cons (Branch 52) (Cons (Adr 1 180) (Cons (Movz 2 116) (Cons (Branch 40) (Cons (Adr 1 284) (Cons (Movz 2 114) (Cons (Branch 28) (Cons (Ext (Pcrel 0 1 386)) (Cons (Movz 2 116) (Cons (Branch 16) (Cons (Ext (Pcrel 0 1 490)) (Cons (Movz 2 34) (Cons (Branch 4) (Cons (Movz 0 2) (Cons (Movz 8 64) (Cons (Undefined) (Cons (Movz 0 125) (Cons (Branch 18446744073709551532) Nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));

theorem start_decodes: !rest mem p. aligned p /\ loaded (start_code_bytes rest) mem p ==> installed start_code (fetch mem) p
proof
  intro1; unfold [start_code_bytes_def, start_code_def]
  repeat { apply load_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } }
  intro; unfold [installed_def]; simp
qed


primrec small: (small End <=> T) /\ (!b x. small (Byte b x) <=> b < 256 /\ small x);

theorem small_loaded: !xs h p. loaded xs h p ==> small xs ==> !x. p <= x ==> x < p + extent xs ==> h x < 256
proof
  apply bytes_induct
  { intro; simp_at h4 [extent_def]; have no "F" { arith }; absurd }
  intro; unfold_at h2 [loaded_def]; unfold_at h3 [small_def]; unfold_at h5 [extent_def]
  by_cases "x = p" { have xp "x = p" { assumption }; rewrite [xp]; arith }
  apply h1 "h" "p + 1" >> { assumption | arith }
qed
