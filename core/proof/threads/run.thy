define pulls (f:num -> instr) q m =
  ((!j. j < m ==> j < 11 ==> f (q + 20 + 4 * j) = Ext (Ldst 3 1 (j + 1) 12 0 (8 * j + 16))) /\
   (!j. j < m ==> 11 <= j ==> f (q + 20 + 4 * j) = Wide (Ws 3 1 (DIFF j 11) 12 (j + 2))));

define run_in (f:num -> instr) q m off =
  (f q = Subsp 32 /\ f (q + 4) = Ext (Ldp 2 0 0 1 31 0 0) /\ f (q + 8) = Strx 30 16 /\ f (q + 12) = Mov 12 1 /\ f (q + 16) = Mov 13 0 /\
   pulls f q m /\ f (q + 4 * m + 20) = Mov 0 13 /\ f (q + 4 * m + 24) = Ext (Bl off));

define run_out (f:num -> instr) q m =
  (f (q + 4 * m + 28) = Ext (Ldp 2 1 1 2 31 0 0) /\ f (q + 4 * m + 32) = Ext (Ldst 3 1 3 2 0 (8 * m + 16)) /\ f (q + 4 * m + 36) = Strq 0 3 1 /\
   f (q + 4 * m + 40) = Ldrx 30 16 /\ f (q + 4 * m + 44) = Addsp 32 /\ f (q + 4 * m + 48) = Ret);

define picked (u:num -> num) (w:num -> num) m (v:num -> num) = ((!j. j < m ==> arg v (j + 1) = w (j + 2)) /\ (!j. 12 <= j ==> ~scratch j ==> v j = u j));

theorem picked_more: !u w m v. picked u w m v ==> m < 11 ==> picked u w (m + 1) (UPDATE v (m + 1) (w (m + 2)))
proof
  intro; unfold_at h1 [picked_def]; unfold [picked_def]; have old "!j. j < m ==> arg v (j + 1) = w (j + 2)" { assumption }; split
  { intro; by_cases "j = m" { have e "j = m" { assumption }; have a "arg (UPDATE v (m + 1) (w (m + 2))) (m + 1) = UPDATE v (m + 1) (w (m + 2)) (m + 1)" { apply arg_low; arith }; rewrite [e, a]; simp [put_apply] }
    { have e "arg (UPDATE v (m + 1) (w (m + 2))) (j + 1) = arg v (j + 1)"
      { have a "arg (UPDATE v (m + 1) (w (m + 2))) (j + 1) = UPDATE v (m + 1) (w (m + 2)) (j + 1)" { apply arg_low; arith }; have b "arg v (j + 1) = v (j + 1)" { apply arg_low; arith }; rewrite [a, b]; apply update_off; arith }
      rewrite [e]; apply old; arith } }
  { intro; have n1 "~(j = m + 1)" { arith }; have a "UPDATE v (m + 1) (w (m + 2)) j = v j" { apply update_off; assumption }; rewrite [a]; have y "!j. 12 <= j ==> ~scratch j ==> v j = u j" { assumption }; apply y >> assumption }
qed

theorem picked_wide: !u w m v (h:num -> num) a. picked u w m v ==> 11 <= m ==> m < 19 ==> (!i. i < 8 ==> h (a + i) < 256) ==> load 8 h a = w (m + 2) ==>
  picked u w (m + 1) (setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0))
proof
  intro; unfold_at h1 [picked_def]; unfold [picked_def]; have old "!j. j < m ==> arg v (j + 1) = w (j + 2)" { assumption }
  have dm "m = 11 + DIFF m 11" { apply arith_diff_ge; arith }; split
  { intro; by_cases "j < 11"
    { have a "arg (setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0)) (j + 1) = setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0) (j + 1)" { apply arg_low; arith }; have b "arg v (j + 1) = v (j + 1)" { apply arg_low; arith }
      have c "setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0) (j + 1) = v (j + 1)" { apply calm_low { arith } { unfold [scratch_def]; arith } }; have d "arg v (j + 1) = w (j + 2)" { apply old; arith }; unfold_at d [b]; rewrite [a, c]; assumption }
    { have a "arg (setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0)) (j + 1) = dget (setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0)) (DIFF j 11)" { apply arg_next; arith }
      by_cases "j = m" { have e "j = m" { assumption }; have l "dget (setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0)) (DIFF m 11) = load 8 h a" { apply lanes_loaded; assumption }; rewrite [a]; rewrite [e, l]; assumption }
      { have ej "j = 11 + DIFF j 11" { apply arith_diff_ge; arith }; have c "dget (setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0)) (DIFF j 11) = dget v (DIFF j 11)" { apply dget_other; arith }
        have b "arg v (j + 1) = dget v (DIFF j 11)" { apply arg_next; arith }; have d "arg v (j + 1) = w (j + 2)" { apply old; arith }; unfold_at d [b]; rewrite [a, c]; assumption } } }
  { intro; have c "setv v (DIFF m 11) (\i. if i < 8 then h (a + i) else 0) j = v j" { apply calm_low { arith } { assumption } }; rewrite [c]; have y "!j. 12 <= j ==> ~scratch j ==> v j = u j" { assumption }; apply y >> assumption }
qed

define fetched (u:num -> num) z c q h nf vf w m t = ?v. t = Mach v z c q h nf vf /\ picked u w m v;

define supplied (f:num -> instr) q m k (R:num -> bool) o (u:num -> num) (w:num -> num) h =
  (pulls f q m /\ q + 4 * m + 24 < WORD /\ m < 20 /\ u 12 = o /\ o + 8 * k <= WORD /\ m + 2 <= k /\
   (!x. o <= x ==> x < o + 8 * k ==> R x) /\ (!x. o <= x ==> x < o + 8 * k ==> h x < 256) /\ (!j. j < k ==> load 8 h (o + 8 * j) = w j) /\ (!j. j < k ==> w j < WORD));

define picks f (R:num -> bool) (W:num -> bool) q m u z c h nf vf w n = (n <= m ==> returns f R W (Mach u z c (q + 20) h nf vf) (fetched u z c (q + 20 + 4 * n) h nf vf w n));

theorem picks_more: !f R W q m k o u z c h nf vf w n. supplied f q m k R o u w h ==> picks f R W q m u z c h nf vf w n ==> picks f R W q m u z c h nf vf w (n + 1)
proof
  intro; unfold_at h1 [supplied_def]; unfold_at h2 [picks_def]; unfold [picks_def]; intro
  apply follow "fetched u z c (q + 20 + 4 * n) h nf vf w n" { have y "n <= m ==> returns f R W (Mach u z c (q + 20) h nf vf) (fetched u z c (q + 20 + 4 * n) h nf vf w n)" { assumption }; apply y; arith }
  intro; have st "fetched u z c (q + 20 + 4 * n) h nf vf w n t" { assumption }; unfold_at st [fetched_def]; have et "t = Mach v z c (q + 20 + 4 * n) h nf vf" { assumption }; rewrite [et]
  have pk "picked u w n v" { assumption }; unfold_at pk [picked_def]; have hi "!j. 12 <= j ==> ~scratch j ==> v j = u j" { assumption }; have v12 "v 12 = o" { have y "v 12 = u 12" { apply hi { arith } { simp [scratch_def] } }; rewrite [y]; assumption }
  have pu "pulls f q m" { assumption }; unfold_at pu [pulls_def]
  have y1 "!j. j < m ==> j < 11 ==> f (q + 20 + 4 * j) = Ext (Ldst 3 1 (j + 1) 12 0 (8 * j + 16))" { assumption }; have y2 "!j. j < m ==> 11 <= j ==> f (q + 20 + 4 * j) = Wide (Ws 3 1 (DIFF j 11) 12 (j + 2))" { assumption }
  have rr "!x. o <= x ==> x < o + 8 * k ==> R x" { assumption }; have by "!x. o <= x ==> x < o + 8 * k ==> h x < 256" { assumption }
  have lw "!j. j < k ==> load 8 h (o + 8 * j) = w j" { assumption }; have ww "!j. j < k ==> w j < WORD" { assumption }
  have np "WADD (q + 20 + 4 * n) 4 = q + 20 + 4 * (n + 1)" { have a "WADD (q + 20 + 4 * n) 4 = q + 20 + 4 * n + 4" { apply wadd_small >> arith }; rewrite [a]; arith }
  have l2 "load 8 h (o + 8 * (n + 2)) = w (n + 2)" { apply lw; arith }
  by_cases "n < 11"
  { apply do_load "n + 1" "12" "8 * n + 16" "o + 8 * (n + 2)" "w (n + 2)" "q + 20 + 4 * (n + 1)" { apply y1 { arith } { assumption } } { arith } { arith } { assumption } { rewrite [v12]; arith } { arith }
    { intro; apply rr >> arith } { assumption } { apply ww; arith }
    apply leave; unfold [fetched_def]; exists "UPDATE v (n + 1) (w (n + 2))"; split { simp } { apply picked_more { assumption } { arith } } }
  { apply do_pull "DIFF n 11" "12" "n + 2" "o + 8 * (n + 2)" "q + 20 + 4 * (n + 1)" { apply y2 { arith } { arith } } { arith } { assumption } { rewrite [v12] } { arith }
    { intro; apply rr >> arith }
    apply leave; unfold [fetched_def]; exists "setv v (DIFF n 11) (\i. if i < 8 then h (o + 8 * (n + 2) + i) else 0)"; split { simp } { apply picked_wide { assumption } { arith } { arith } { intro; apply by >> arith } { assumption } } }
qed

theorem picks_all: !f R W q m k o u z c h nf vf w n. supplied f q m k R o u w h ==> picks f R W q m u z c h nf vf w n
proof
  intro; gen "n"; apply num_induct
  { unfold [picks_def]; intro; apply leave; unfold [fetched_def]; exists "u"; split { have a "q + 20 + 0 = q + 20" { arith }; simp; rewrite [a] } { unfold [picked_def]; split { intro; arith } { intro; simp } } }
  { intro; have a "SUC n = n + 1" { arith }; rewrite [a]; apply picks_more "f" "R" "W" "q" "m" "k" "o" >> assumption }
qed

theorem do_place: !a v q f R W r z c p h nf vf P. f p = Strq 0 3 1 ==> WADD p 4 = q ==> r 3 + 8 * r 1 = a ==> a + 8 < WORD ==> (!j. j < 8 ==> W (a + j)) ==> r 0 = v ==>
  returns f R W (Mach r z c q (store 8 h a v) nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Strq 0 3 1" { assumption } { rewrite [go_def, h2, h3, h6]; simp [h4, h5]; assumption } qed

define run_end (f:num -> instr) q m = (f (q + 4 * m + 28) = Ldrx 30 16 /\ f (q + 4 * m + 32) = Addsp 32 /\ f (q + 4 * m + 36) = Ret);

define piece_after (r:num -> num) h S (Wi:num -> bool) (Fact:num -> (num -> num) -> bool) t =
  ?s y d g na ov. t = Mach s y d (r 30) g na ov /\ (!j. 16 <= j ==> ~scratch j ==> s j = r j) /\ s 0 < WORD /\ Fact (s 0) g /\
    (!x. ~(r 31 <= x + S /\ x < r 31) ==> ~Wi x ==> (g:num -> num) x = h x) /\ (!x. (h:num -> num) x < 256 ==> g x < 256);

define piece_good f q m n S (Rp:num -> num -> bool) (Wp:num -> num -> bool) (Fact:num -> num -> (num -> num) -> bool) (w:num -> num) (m0:num -> num) =
  !i R W r z c h nf vf. i < n ==> r 0 = i ==> (!j. j < m ==> arg r (j + 1) = w (j + 2)) ==> MOD (r 31) 16 = 0 ==> S <= r 31 ==> r 31 + 16 < WORD ==> r 30 < WORD ==>
    (!x. Rp i x ==> R x) ==> (!x. Wp i x ==> R x /\ W x) ==> (!x. r 31 <= x + S ==> x < r 31 ==> R x /\ W x /\ h x < 256 /\ !k. k < n ==> ~Rp k x /\ ~Wp k x) ==>
    (!x. Rp i x \/ Wp i x ==> h x = m0 x) ==>
    returns f R W (Mach r z c q h nf vf) (piece_after r h S (Wp i) (Fact i));

define part_sees o k (Rp:num -> num -> bool) i x = ((o <= x /\ x < o + 8 * k) \/ Rp i x);

define part_sets t i x = (t + 8 * i <= x /\ x < t + 8 * i + 8);

define gives_too t (Wp:num -> num -> bool) i x = (part_sets t i x \/ Wp i x);

define put_value t (Fact:num -> num -> (num -> num) -> bool) (i:num) (g:num -> num) = Fact i (load 8 g (t + i * 8)) g;

define any_value (Fact:num -> num -> (num -> num) -> bool) (i:num) (g:num -> num) = ?v. v < WORD /\ Fact i v g;

define fact_local n (Rp:num -> num -> bool) (Wp:num -> num -> bool) (Fact:num -> num -> (num -> num) -> bool) =
  !i v g h. i < n ==> Fact i v g ==> (!x. Rp i x \/ Wp i x ==> h x = g x) ==> Fact i v h;

define run_mid (r:num -> num) y q (h:num -> num) o k (w:num -> num) i (Fact:num -> (num -> num) -> bool) t =
  ?s b d g na ov. t = Mach s b d q g na ov /\ s 31 = y /\ (!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> s j = r j) /\ s 0 < WORD /\ Fact (s 0) g /\
    load 8 g y = i /\ load 8 g (y + 8) = o /\ load 8 g (y + 16) = r 30 /\ (!j. j < k ==> load 8 g (o + 8 * j) = w j) /\ (!x. h x < 256 ==> g x < 256);

theorem run_regs: !(r:num -> num) y o i u. u = UPDATE (UPDATE (UPDATE r 31 y) 12 o) 13 i ==> u 12 = o /\ u 13 = i /\ u 31 = y /\ (!j. 14 <= j ==> ~(j = 31) ==> u j = r j)
proof
  intro; rewrite [h1]; conjs { simp [put_apply] } { simp [put_apply] } { simp [put_apply] }
  intro; have n0 "~(j = 12)" { arith }; have n1 "~(j = 13)" { arith }; have n2 "~(j = 31)" { assumption }; simp [put_apply, n0, n1, n2]
qed

theorem piece_regs: !(v:num -> num) i l x. x = UPDATE (UPDATE v 0 i) 30 l ==> x 0 = i /\ x 30 = l /\ x 31 = v 31 /\ (!j. 1 <= j ==> ~(j = 30) ==> x j = v j)
proof
  intro; rewrite [h1]; conjs { simp [put_apply] } { simp [put_apply] } { simp [put_apply] }
  intro; have n0 "~(j = 0)" { arith }; have n1 "~(j = 30)" { assumption }; simp [put_apply, n0, n1]
qed

theorem run_ahead: !f q m k off pq n o S Rp Wp Fact w m0 y i R W r z c h nf vf. run_in f q m off ==> q + 4 * m + 28 < WORD ==> WADD (q + 4 * m + 24) off = pq ==> m < 20 ==> m + 2 <= k ==>
  o + 8 * k <= WORD ==> o < WORD ==> (!j. j < k ==> load 8 m0 (o + 8 * j) = w j) ==> (!j. j < k ==> w j < WORD) ==> (!x. o <= x ==> x < o + 8 * k ==> m0 x < 256) ==>
  piece_good f pq m n S Rp Wp Fact w m0 ==> (!x. o <= x ==> x < o + 8 * k ==> ~Wp i x) ==>
  i < n ==> i < WORD ==> r 0 = i ==> r 1 = o ==> r 31 = y + 32 ==> MOD (r 31) 16 = 0 ==> S <= y ==> r 31 + 16 < WORD ==> r 30 < WORD ==>
  (!x. part_sees o k Rp i x ==> R x) ==> (!x. Wp i x ==> R x /\ W x) ==>
  (!x. y <= x + S ==> x < y + 32 ==> R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x) ==>
  (!x. part_sees o k Rp i x \/ Wp i x ==> h x = m0 x) ==>
  returns f R W (Mach r z c q h nf vf) (run_mid r y (q + 4 * m + 28) h o k w i (Fact i))
proof
  intro; have ri "run_in f q m off" { assumption }; unfold_at ri [run_in_def]
  have ma "!j. j < k ==> load 8 m0 (o + 8 * j) = w j" { assumption }; have ww "!j. j < k ==> w j < WORD" { assumption }; have fb "!x. o <= x ==> x < o + 8 * k ==> m0 x < 256" { assumption }
  have next "!q i. q + i < WORD ==> WADD q i = q + i" { intro; apply wadd_small; arith }
  have r0 "r 0 = i" { assumption }; have r1 "r 1 = o" { assumption }; have r31 "r 31 = y + 32" { assumption }
  have hs "!x. y <= x + S ==> x < y + 32 ==> R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x" { assumption }
  have rs "!x. part_sees o k Rp i x ==> R x" { assumption }; have rw "!x. Wp i x ==> R x /\ W x" { assumption }
  have hm "!x. part_sees o k Rp i x \/ Wp i x ==> h x = m0 x" { assumption }; have fw "!x. o <= x ==> x < o + 8 * k ==> ~Wp i x" { assumption }
  have even "MOD y 16 = 0" { have e "MOD (r 31) 16 = 0" { assumption }; unfold_at e [r31]; have dm "y + 32 = 16 * DIV (y + 32) 16 + MOD (y + 32) 16 /\ MOD (y + 32) 16 < 16" { apply div_mod; arith }; cases dm; apply arith_mod "y" "16" "DIFF (DIV (y + 32) 16) 2" "0" { have k2 "DIV (y + 32) 16 = 2 + DIFF (DIV (y + 32) 16) 2" { apply arith_diff_ge; arith }; arith } { arith } }
  have mine "!x. y <= x + S ==> x < y + 32 ==> R x /\ W x /\ h x < 256 /\ ~part_sees o k Rp i x /\ ~Wp i x"
  { intro; have a "R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x" { apply hs >> assumption }; cases a
    have b "~Rp i x /\ ~Wp i x" { have g "!k. k < n ==> ~Rp k x /\ ~Wp k x" { assumption }; apply g; assumption }; cases b
    conjs { assumption } { assumption } { assumption } { intro; have p "part_sees o k Rp i x" { assumption }; unfold_at p [part_sees_def]; have p2 "(o <= x /\ x < o + 8 * k) \/ Rp i x" { assumption }; cases p2 { have z "o <= x /\ x < o + 8 * k" { split >> assumption }; absurd } { absurd } } { assumption } }
  have wt "!x. y <= x ==> x < y + 32 ==> W x" { intro; have a "R x /\ W x /\ h x < 256 /\ ~part_sees o k Rp i x /\ ~Wp i x" { apply mine >> { assumption | arith } }; cases a; assumption }
  obtain "?g1:num -> num. store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30) = g1" { exists "store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30)"; rewrite [reflexive] }
  have eg "store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30) = g1" { assumption }
  have kw "load 8 (store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30)) y = i /\ load 8 (store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30)) (y + 8) = o /\ load 8 (store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30)) (y + 16) = r 30" { apply kid_words >> assumption }
  unfold_at kw [eg]; have g0 "load 8 g1 y = i" { assumption }; have g8 "load 8 g1 (y + 8) = o" { assumption }; have g16 "load 8 g1 (y + 16) = r 30" { assumption }
  have ks "!x. ~(y <= x /\ x < y + 24) ==> store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30) x = h x" { intro; apply kid_stores; assumption }; unfold_at ks [eg]; have gh "!x. ~(y <= x /\ x < y + 24) ==> g1 x = h x" { assumption }
  have gb "!x. h x < 256 ==> store 8 (store 8 (store 8 h y i) (y + 8) o) (y + 16) (r 30) x < 256" { intro; apply byte_store; apply byte_store; apply byte_store; assumption }; unfold_at gb [eg]; have gb2 "!x. h x < 256 ==> g1 x < 256" { assumption }
  have seen "!x. part_sees o k Rp i x ==> g1 x = m0 x" { intro; have a "g1 x = h x" { apply gh; intro; have b "R x /\ W x /\ h x < 256 /\ ~part_sees o k Rp i x /\ ~Wp i x" { apply mine >> arith }; cases b; absurd }; rewrite [a]; apply hm; left; assumption }
  have seen2 "!x. Wp i x ==> g1 x = m0 x" { intro; have a "g1 x = h x" { apply gh; intro; have b "R x /\ W x /\ h x < 256 /\ ~part_sees o k Rp i x /\ ~Wp i x" { apply mine >> arith }; cases b; absurd }; rewrite [a]; apply hm; right; assumption }
  have slot1 "!x. o <= x ==> x < o + 8 * k ==> part_sees o k Rp i x" { intro; unfold [part_sees_def]; left; split >> assumption }
  apply do_subsp "32" "y" "q + 4" { assumption } { apply next; arith } { rewrite [r31]; have d1 "WSUB (y + 32) 32 = DIFF (y + 32) 32" { apply checked_sub >> arith }; rewrite [d1]; apply arith_diff; arith }
  apply do_pair_store "0" "1" "0" "y" "i" "o" "q + 8" { assumption } { arith } { arith } { have a "WADD (q + 4) 4 = q + 4 + 4" { apply next; arith }; rewrite [a]; arith } { simp [put_apply] } { simp [put_apply]; assumption } { arith } { intro; apply wt >> arith } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { assumption } { assumption }
  apply do_keep "30" "16" "y + 16" "r 30" "q + 12" { assumption } { have a "WADD (q + 8) 4 = q + 8 + 4" { apply next; arith }; rewrite [a]; arith } { simp [put_apply]; assumption } { simp [put_apply] } { arith } { intro; apply wt >> arith } { simp [put_apply] }
  rewrite [eg]
  apply do_mov "12" "1" "o" "q + 16" { assumption } { have a "WADD (q + 12) 4 = q + 12 + 4" { apply next; arith }; rewrite [a]; arith } { simp [put_apply]; assumption }
  apply do_mov "13" "0" "i" "q + 20" { assumption } { have a "WADD (q + 16) 4 = q + 16 + 4" { apply next; arith }; rewrite [a]; arith } { simp [put_apply]; assumption }
  obtain "?u:num -> num. UPDATE (UPDATE (UPDATE r 31 y) 12 o) 13 i = u" { exists "UPDATE (UPDATE (UPDATE r 31 y) 12 o) 13 i"; rewrite [reflexive] }
  have fu "UPDATE (UPDATE (UPDATE r 31 y) 12 o) 13 i = u" { assumption }
  have ur "u 12 = o /\ u 13 = i /\ u 31 = y /\ (!j. 14 <= j ==> ~(j = 31) ==> u j = r j)" { apply run_regs; rewrite [fu] }; cases ur; rewrite [fu]
  apply follow "fetched u z c (q + 20 + 4 * m) g1 nf vf w m"
  { have pa "picks f R W q m u z c g1 nf vf w m" { apply picks_all "f" "R" "W" "q" "m" "k" "o"; unfold [supplied_def]; conjs { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { intro; apply rs; apply slot1 >> assumption } { intro; have a "g1 x = m0 x" { apply seen; apply slot1 >> assumption }; rewrite [a]; apply fb >> assumption } { intro; have a "load 8 g1 (o + 8 * j) = load 8 m0 (o + 8 * j)" { apply load_agree; intro; apply seen; apply slot1 >> arith }; rewrite [a]; apply ma; assumption } { assumption } }
    unfold_at pa [picks_def]; have a "m <= m ==> returns f R W (Mach u z c (q + 20) g1 nf vf) (fetched u z c (q + 20 + 4 * m) g1 nf vf w m)" { assumption }; apply a; arith }
  intro; have ft "fetched u z c (q + 20 + 4 * m) g1 nf vf w m t" { assumption }; unfold_at ft [fetched_def]; have et "t = Mach v z c (q + 20 + 4 * m) g1 nf vf" { assumption }; have e20 "q + 20 + 4 * m = q + 4 * m + 20" { arith }; rewrite [et, e20]
  have pk "picked u w m v" { assumption }; unfold_at pk [picked_def]; have hi "!j. 12 <= j ==> ~scratch j ==> v j = u j" { assumption }; have lo "!j. j < m ==> arg v (j + 1) = w (j + 2)" { assumption }
  have v13 "v 13 = i" { have a "v 13 = u 13" { apply hi { arith } { simp [scratch_def] } }; rewrite [a]; assumption }
  apply do_mov "0" "13" "i" "q + 4 * m + 24" { assumption } { have a "WADD (q + 4 * m + 20) 4 = q + 4 * m + 20 + 4" { apply next; arith }; rewrite [a]; arith } { assumption }
  apply do_call "off" "q + 4 * m + 28" "pq" { assumption } { have a "WADD (q + 4 * m + 24) 4 = q + 4 * m + 24 + 4" { apply next; arith }; rewrite [a]; arith } { assumption }
  have v31 "v 31 = y" { have a "v 31 = u 31" { apply hi { arith } { simp [scratch_def] } }; rewrite [a]; assumption }
  obtain "?x1:num -> num. UPDATE (UPDATE v 0 i) 30 (q + 4 * m + 28) = x1" { exists "UPDATE (UPDATE v 0 i) 30 (q + 4 * m + 28)"; rewrite [reflexive] }
  have fx "UPDATE (UPDATE v 0 i) 30 (q + 4 * m + 28) = x1" { assumption }
  have efx "x1 = UPDATE (UPDATE v 0 i) 30 (q + 4 * m + 28)" { rewrite [fx] }
  have xr "x1 0 = i /\ x1 30 = q + 4 * m + 28 /\ x1 31 = v 31 /\ (!j. 1 <= j ==> ~(j = 30) ==> x1 j = v j)" { apply piece_regs; rewrite [fx] }; cases xr; rewrite [fx]
  have x31 "x1 31 = y" { have a "x1 31 = v 31" { assumption }; rewrite [a]; assumption }; have x30 "x1 30 = q + 4 * m + 28" { assumption }; have xv "!j. 1 <= j ==> ~(j = 30) ==> x1 j = v j" { assumption }
  have pg "piece_good f pq m n S Rp Wp Fact w m0" { assumption }; unfold_at pg [piece_good_def]
  have go "!i R W r z c h nf vf. i < n ==> r 0 = i ==> (!j. j < m ==> arg r (j + 1) = w (j + 2)) ==> MOD (r 31) 16 = 0 ==> S <= r 31 ==> r 31 + 16 < WORD ==> r 30 < WORD ==> (!x. Rp i x ==> R x) ==> (!x. Wp i x ==> R x /\ W x) ==> (!x. r 31 <= x + S ==> x < r 31 ==> R x /\ W x /\ h x < 256 /\ !k. k < n ==> ~Rp k x /\ ~Wp k x) ==> (!x. Rp i x \/ Wp i x ==> h x = m0 x) ==> returns f R W (Mach r z c pq h nf vf) (piece_after r h S (Wp i) (Fact i))" { assumption }
  apply follow "piece_after x1 g1 S (Wp i) (Fact i)"
  { apply go "i" { assumption } { assumption }
    { intro; have a "arg x1 (j + 1) = arg v (j + 1)" { rewrite [efx]; apply arg_kept; arith }; rewrite [a]; apply lo; assumption }
    { rewrite [x31]; assumption } { rewrite [x31]; assumption } { rewrite [x31]; arith } { rewrite [x30]; arith }
    { intro; apply rs; unfold [part_sees_def]; right; assumption } { assumption }
    { rewrite [x31]; intro; have a "R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x" { apply hs >> { assumption | arith } }; cases a; conjs { assumption } { assumption } { apply gb2; assumption } { assumption } }
    { intro; have two "Rp i x \/ Wp i x" { assumption }; cases two { apply seen; unfold [part_sees_def]; right; assumption } { apply seen2; assumption } } }
  intro; have pa "piece_after x1 g1 S (Wp i) (Fact i) t'" { assumption }; unfold_at pa [piece_after_def]; have et2 "t' = Mach s y' d (x1 30) g na ov" { assumption }
  have sr "!j. 16 <= j ==> ~scratch j ==> s j = x1 j" { assumption }; have s31 "s 31 = y" { have a "s 31 = x1 31" { apply sr { arith } { simp [scratch_def] } }; rewrite [a]; assumption }
  have out0 "!x. ~(x1 31 <= x + S /\ x < x1 31) ==> ~Wp i x ==> g x = g1 x" { assumption }; unfold_at out0 [x31]; have out "!x. ~(y <= x + S /\ x < y) ==> ~Wp i x ==> g x = g1 x" { assumption }
  have up "!x. y <= x ==> x < y + 32 ==> g x = g1 x" { intro; apply out { intro; arith } { have a "R x /\ W x /\ h x < 256 /\ ~part_sees o k Rp i x /\ ~Wp i x" { apply mine >> { assumption | arith } }; cases a; assumption } }
  apply leave; unfold [run_mid_def]; exists "s"; exists "y'"; exists "d"; exists "g"; exists "na"; exists "ov"; conjs
  { rewrite [et2, x30] } { assumption }
  { intro; have a1 "s j = x1 j" { apply sr >> assumption }; have a2 "x1 j = v j" { apply xv >> { assumption | arith } }; have a3 "v j = u j" { apply hi >> { assumption | arith } }; have a4 "u j = r j" { have q1 "!j. 14 <= j ==> ~(j = 31) ==> u j = r j" { assumption }; apply q1 >> { assumption | arith } }; rewrite [a1, a2, a3, a4] }
  { assumption } { assumption }
  { have a "load 8 g y = load 8 g1 y" { apply load_agree; intro; apply up >> arith }; rewrite [a]; assumption }
  { have a "load 8 g (y + 8) = load 8 g1 (y + 8)" { apply load_agree; intro; apply up >> arith }; rewrite [a]; assumption }
  { have a "load 8 g (y + 16) = load 8 g1 (y + 16)" { apply load_agree; intro; apply up >> arith }; rewrite [a]; assumption }
  { intro; have a "load 8 g (o + 8 * j) = load 8 m0 (o + 8 * j)"
    { apply load_agree; intro; have inn "o <= x /\ x < o + 8 * k" { split >> arith }; cases inn; have b "part_sees o k Rp i x" { apply slot1 >> assumption }
      have b1 "g x = g1 x" { apply out { intro; have c "R x /\ W x /\ h x < 256 /\ ~part_sees o k Rp i x /\ ~Wp i x" { apply mine >> arith }; cases c; absurd } { apply fw >> assumption } }; rewrite [b1]; apply seen; assumption }
    rewrite [a]; apply ma; assumption }
  { intro; have a "!x. g1 x < 256 ==> g x < 256" { assumption }; apply a; apply gb2; assumption }
qed

theorem run_close: !f q (s:num -> num) y r R W z c g nf vf Good i h. f q = Ldrx 30 16 ==> f (q + 4) = Addsp 32 ==> f (q + 8) = Ret ==> q + 8 < WORD ==>
  s 31 = y ==> MOD y 16 = 0 ==> r 31 = y + 32 ==> r 31 + 16 < WORD ==> (!x. y <= x ==> x < y + 32 ==> R x) ==> load 8 g (y + 16) = r 30 ==>
  (!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> s j = r j) ==> Good i g ==> (!x. h x < 256 ==> g x < 256) ==>
  returns f R W (Mach s z c q g nf vf) (after_run r h Good i)
proof
  intro; have next "!q i. q + i < WORD ==> WADD q i = q + i" { intro; apply wadd_small; arith }; have s31 "s 31 = y" { assumption }; have r31 "r 31 = y + 32" { assumption }; have rd "!x. y <= x ==> x < y + 32 ==> R x" { assumption }
  apply do_fetch "30" "16" "y + 16" "r 30" "q + 4" { assumption } { apply next; arith } { rewrite [s31]; assumption } { rewrite [s31] } { arith } { intro; apply rd >> arith } { assumption }
  apply do_addsp "32" "y + 32" "q + 8" { assumption } { have a "WADD (q + 4) 4 = q + 4 + 4" { apply next; arith }; rewrite [a]; arith } { simp [put_apply, s31]; apply next; arith }
  apply do_ret "r 30" { assumption } { simp [put_apply] }
  apply leave; unfold [after_run_def]; exists "UPDATE (UPDATE s 30 (r 30)) 31 (y + 32)"; exists "z"; exists "c"; exists "g"; exists "nf"; exists "vf"; conjs
  { simp }
  { intro; by_cases "j = 31" { have ej "j = 31" { assumption }; rewrite [ej, r31]; simp [put_apply] }
    { by_cases "j = 30" { have ej "j = 30" { assumption }; rewrite [ej]; simp [put_apply] }
      { have n3 "~(j = 30)" { assumption }; have n4 "~(j = 31)" { assumption }; have a "s j = r j" { have g "!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> s j = r j" { assumption }; apply g >> assumption }; simp [put_apply, n3, n4, a] } } }
  { assumption } { assumption }
qed

theorem run_stack: !(r:num -> num). MOD (r 31) 16 = 0 ==> 32 <= r 31 ==> ?y. r 31 = y + 32 /\ MOD y 16 = 0
proof
  intro; exists "DIFF (r 31) 32"; have a "r 31 = 32 + DIFF (r 31) 32" { apply arith_diff_ge; arith }; split { arith }
  have dm "r 31 = 16 * DIV (r 31) 16 + MOD (r 31) 16 /\ MOD (r 31) 16 < 16" { apply div_mod; arith }; cases dm; apply arith_mod "DIFF (r 31) 32" "16" "DIFF (DIV (r 31) 16) 2" "0" { have k2 "DIV (r 31) 16 = 2 + DIFF (DIV (r 31) 16) 2" { apply arith_diff_ge; arith }; arith } { arith }
qed

theorem run_plain: !f q m k off pq n o S Rp Wp Fact w m0. run_in f q m off ==> run_end f q m ==> q + 4 * m + 40 < WORD ==> WADD (q + 4 * m + 24) off = pq ==> m < 20 ==> m + 2 <= k ==>
  o + 8 * k <= WORD ==> (!j. j < k ==> load 8 m0 (o + 8 * j) = w j) ==> (!j. j < k ==> w j < WORD) ==> (!x. o <= x ==> x < o + 8 * k ==> m0 x < 256) ==> o < WORD ==> n <= WORD ==>
  (!i x. i < n ==> o <= x ==> x < o + 8 * k ==> ~Wp i x) ==>
  piece_good f pq m n S Rp Wp Fact w m0 ==> run_good f q n o (S + 32) (part_sees o k Rp) Wp (any_value Fact) m0
proof
  intro; have ro "run_end f q m" { assumption }; unfold_at ro [run_end_def]; unfold [run_good_def]; intro
  obtain "?y. r 31 = y + 32 /\ MOD y 16 = 0" { apply run_stack >> { assumption | arith } }
  have r31 "r 31 = y + 32" { assumption }; have fw "!i x. i < n ==> o <= x ==> x < o + 8 * k ==> ~Wp i x" { assumption }
  have hs "!x. r 31 <= x + (S + 32) ==> x < r 31 ==> R x /\ W x /\ h x < 256 /\ !k'. k' < n ==> ~part_sees o k Rp k' x /\ ~Wp k' x" { assumption }
  have ht "!x. y <= x + S ==> x < y + 32 ==> R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x"
  { intro; have a "R x /\ W x /\ h x < 256 /\ !k'. k' < n ==> ~part_sees o k Rp k' x /\ ~Wp k' x" { apply hs >> arith }; cases a; have g "!k'. k' < n ==> ~part_sees o k Rp k' x /\ ~Wp k' x" { assumption }; conjs { assumption } { assumption } { assumption }
    { intro; have b "~part_sees o k Rp i x /\ ~Wp i x" { apply g; assumption }; cases b; have c "part_sees o k Rp i x" { unfold [part_sees_def]; left; split >> assumption }; absurd }
    { intro; have b "~part_sees o k Rp k' x /\ ~Wp k' x" { apply g; assumption }; cases b; split { intro; have c "part_sees o k Rp k' x" { unfold [part_sees_def]; right; assumption }; absurd } { assumption } } }
  apply follow "run_mid r y (q + 4 * m + 28) h o k w i (Fact i)"
  { apply run_ahead "f" "q" "m" "k" "off" "pq" "n" "o" "S" "Rp" "Wp" "Fact" "w" "m0" >> { assumption | arith | { intro; have no "~Wp i x" { apply fw >> assumption }; absurd } } }
  intro; have mi "run_mid r y (q + 4 * m + 28) h o k w i (Fact i) t" { assumption }; unfold_at mi [run_mid_def]; have et "t = Mach s b d (q + 4 * m + 28) g na ov" { assumption }; rewrite [et]
  have e4 "q + 4 * m + 28 + 4 = q + 4 * m + 32" { arith }; have e8 "q + 4 * m + 28 + 8 = q + 4 * m + 36" { arith }
  apply run_close "f" "q + 4 * m + 28" "s" "y" { assumption } { rewrite [e4]; assumption } { rewrite [e8]; assumption } { arith } { assumption } { assumption } { assumption } { assumption }
  { intro; have a "R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x" { apply ht >> { assumption | arith } }; cases a; assumption }
  { assumption } { assumption } { unfold [any_value_def]; exists "s 0"; split >> assumption } { assumption }
qed

theorem run_part: !f q m k off pq n o S Rp Wp Fact w m0. run_in f q m off ==> run_out f q m ==> q + 4 * m + 52 < WORD ==> WADD (q + 4 * m + 24) off = pq ==> m < 20 ==> m + 3 <= k ==>
  o + 8 * k <= WORD ==> (!j. j < k ==> load 8 m0 (o + 8 * j) = w j) ==> (!j. j < k ==> w j < WORD) ==> (!x. o <= x ==> x < o + 8 * k ==> m0 x < 256) ==> o < WORD ==> w (m + 2) + 8 * n < WORD ==>
  (!i x. i < n ==> o <= x ==> x < o + 8 * k ==> ~gives_too (w (m + 2)) Wp i x) ==> (!i x. i < n ==> part_sets (w (m + 2)) i x ==> ~Rp i x /\ ~Wp i x) ==> fact_local n Rp Wp Fact ==>
  piece_good f pq m n S Rp Wp Fact w m0 ==> run_good f q n o (S + 32) (part_sees o k Rp) (gives_too (w (m + 2)) Wp) (put_value (w (m + 2)) Fact) m0
proof
  intro; have ro "run_out f q m" { assumption }; unfold_at ro [run_out_def]; unfold [run_good_def]; intro
  obtain "?t. w (m + 2) = t" { exists "w (m + 2)"; rewrite [reflexive] }; have wt "w (m + 2) = t" { assumption }
  obtain "?y. r 31 = y + 32 /\ MOD y 16 = 0" { apply run_stack >> { assumption | arith } }
  have r31 "r 31 = y + 32" { assumption }; have fw0 "!i x. i < n ==> o <= x ==> x < o + 8 * k ==> ~gives_too (w (m + 2)) Wp i x" { assumption }
  have own "!x. part_sets (w (m + 2)) i x ==> gives_too (w (m + 2)) Wp i x" { intro; unfold [gives_too_def]; left; assumption }; have own2 "!i x. Wp i x ==> gives_too (w (m + 2)) Wp i x" { intro; unfold [gives_too_def]; right; assumption }
  have hs "!x. r 31 <= x + (S + 32) ==> x < r 31 ==> R x /\ W x /\ h x < 256 /\ !k'. k' < n ==> ~part_sees o k Rp k' x /\ ~gives_too (w (m + 2)) Wp k' x" { assumption }
  have ht "!x. y <= x + S ==> x < y + 32 ==> R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x"
  { intro; have a "R x /\ W x /\ h x < 256 /\ !k'. k' < n ==> ~part_sees o k Rp k' x /\ ~gives_too (w (m + 2)) Wp k' x" { apply hs >> arith }; cases a; have g "!k'. k' < n ==> ~part_sees o k Rp k' x /\ ~gives_too (w (m + 2)) Wp k' x" { assumption }; conjs { assumption } { assumption } { assumption }
    { intro; have b "~part_sees o k Rp i x /\ ~gives_too (w (m + 2)) Wp i x" { apply g; assumption }; cases b; have c "part_sees o k Rp i x" { unfold [part_sees_def]; left; split >> assumption }; absurd }
    { intro; have b "~part_sees o k Rp k' x /\ ~gives_too (w (m + 2)) Wp k' x" { apply g; assumption }; cases b; split { intro; have c "part_sees o k Rp k' x" { unfold [part_sees_def]; right; assumption }; absurd } { intro; have c "gives_too (w (m + 2)) Wp k' x" { apply own2; assumption }; absurd } } }
  have rw "!x. gives_too (w (m + 2)) Wp i x ==> R x /\ W x" { assumption }; have hm "!x. part_sees o k Rp i x \/ gives_too (w (m + 2)) Wp i x ==> h x = m0 x" { assumption }
  have ww "!j. j < k ==> w j < WORD" { assumption }; have rs "!x. part_sees o k Rp i x ==> R x" { assumption }
  apply follow "run_mid r y (q + 4 * m + 28) h o k w i (Fact i)"
  { apply run_ahead "f" "q" "m" "k" "off" "pq" "n" "o" "S" "Rp" "Wp" "Fact" "w" "m0"
    >> { assumption | arith | { intro; have yes "gives_too (w (m + 2)) Wp i x" { apply own2; assumption }; have no "~gives_too (w (m + 2)) Wp i x" { apply fw0 >> assumption }; absurd } | { intro; apply rw; apply own2; assumption } |
         { intro; apply hm; have two "part_sees o k Rp i x \/ Wp i x" { assumption }; cases two { left; assumption } { right; apply own2; assumption } } } }
  intro; have mi "run_mid r y (q + 4 * m + 28) h o k w i (Fact i) t'" { assumption }; unfold_at mi [run_mid_def]; have et "t' = Mach s b d (q + 4 * m + 28) g na ov" { assumption }; rewrite [et]
  have next "!q i. q + i < WORD ==> WADD q i = q + i" { intro; apply wadd_small; arith }; have s31 "s 31 = y" { assumption }
  have lw "!j. j < k ==> load 8 g (o + 8 * j) = w j" { assumption }; have kt "load 8 g (o + 8 * (m + 2)) = w (m + 2)" { apply lw; arith }
  have rd "!x. y <= x ==> x < y + 32 ==> R x" { intro; have a "R x /\ W x /\ h x < 256 /\ ~(o <= x /\ x < o + 8 * k) /\ !k. k < n ==> ~Rp k x /\ ~Wp k x" { apply ht >> { assumption | arith } }; cases a; assumption }
  have near "!x. w (m + 2) + 8 * i <= x ==> x < w (m + 2) + 8 * i + 8 ==> part_sets (w (m + 2)) i x" { intro; unfold [part_sets_def]; split >> assumption }
  have iw "i < WORD" { have y "w (m + 2) < WORD" { apply ww; arith }; arith }
  apply do_pair_load "1" "2" "0" "y" "i" "o" "q + 4 * m + 32" { assumption } { arith } { arith } { have a "WADD (q + 4 * m + 28) 4 = q + 4 * m + 28 + 4" { apply next; arith }; rewrite [a]; arith } { rewrite [s31]; arith } { rewrite [s31]; assumption } { arith } { intro; apply rd >> arith } { assumption } { assumption } { assumption } { assumption }
  apply do_load "3" "2" "8 * m + 16" "o + 8 * (m + 2)" "w (m + 2)" "q + 4 * m + 36" { assumption } { arith } { arith } { have a "WADD (q + 4 * m + 32) 4 = q + 4 * m + 32 + 4" { apply next; arith }; rewrite [a]; arith } { simp [put_apply]; arith } { arith } { intro; apply rs; unfold [part_sees_def]; left; split >> arith } { assumption } { apply ww; arith }
  apply do_place "w (m + 2) + 8 * i" "s 0" "q + 4 * m + 40" { assumption } { have a "WADD (q + 4 * m + 36) 4 = q + 4 * m + 36 + 4" { apply next; arith }; rewrite [a]; arith } { simp [put_apply] } { arith } { intro; have a "R (w (m + 2) + 8 * i + j) /\ W (w (m + 2) + 8 * i + j)" { apply rw; apply own; apply near >> arith }; cases a; assumption } { simp [put_apply] }
  have off3 "!x. ~(w (m + 2) + 8 * i <= x /\ x < w (m + 2) + 8 * i + 8) ==> store 8 g (w (m + 2) + 8 * i) (s 0) x = g x" { intro; apply store_away; assumption }
  have clean "!x. y <= x ==> x < y + 32 ==> ~(w (m + 2) + 8 * i <= x /\ x < w (m + 2) + 8 * i + 8)"
  { intro; intro; have b1 "gives_too (w (m + 2)) Wp i x" { apply own; apply near >> assumption }; have b2 "R x /\ W x /\ h x < 256 /\ !k'. k' < n ==> ~part_sees o k Rp k' x /\ ~gives_too (w (m + 2)) Wp k' x" { apply hs >> arith }; cases b2
    have b3 "~part_sees o k Rp i x /\ ~gives_too (w (m + 2)) Wp i x" { have g "!k'. k' < n ==> ~part_sees o k Rp k' x /\ ~gives_too (w (m + 2)) Wp k' x" { assumption }; apply g; assumption }; cases b3; absurd }
  have e4 "q + 4 * m + 40 + 4 = q + 4 * m + 44" { arith }; have e8 "q + 4 * m + 40 + 8 = q + 4 * m + 48" { arith }
  apply run_close "f" "q + 4 * m + 40" "UPDATE (UPDATE (UPDATE s 1 i) 2 o) 3 (w (m + 2))" "y" { assumption } { rewrite [e4]; assumption } { rewrite [e8]; assumption } { arith } { simp [put_apply, s31] } { assumption } { assumption } { assumption } { assumption }
  { have a "load 8 (store 8 g (w (m + 2) + 8 * i) (s 0)) (y + 16) = load 8 g (y + 16)" { apply load_agree; intro; apply off3; apply clean >> arith }; rewrite [a]; assumption }
  { intro; have n0 "~(j = 1)" { arith }; have n1 "~(j = 2)" { arith }; have n2 "~(j = 3)" { arith }; have a "s j = r j" { have g "!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> s j = r j" { assumption }; apply g >> assumption }; simp [put_apply, n0, n1, n2, a] }
  { have e9 "i * 8 = 8 * i" { arith }; have a "load 8 (store 8 g (w (m + 2) + 8 * i) (s 0)) (w (m + 2) + 8 * i) = s 0" { apply load_hit; assumption }; unfold [put_value_def]; rewrite [e9, a]
    have lo "fact_local n Rp Wp Fact" { assumption }; unfold_at lo [fact_local_def]; have g2 "!i v g h. i < n ==> Fact i v g ==> (!x. Rp i x \/ Wp i x ==> h x = g x) ==> Fact i v h" { assumption }
    apply g2 "i" "s 0" "g" { assumption } { assumption } { intro; apply off3; intro; have b1 "part_sets (w (m + 2)) i x" { apply near >> assumption }; have b2 "~Rp i x /\ ~Wp i x" { have g3 "!i x. i < n ==> part_sets (w (m + 2)) i x ==> ~Rp i x /\ ~Wp i x" { assumption }; apply g3 >> assumption }; cases b2; have two "Rp i x \/ Wp i x" { assumption }; cases two >> absurd } }
  { intro; apply byte_store; have a "!x. h x < 256 ==> g x < 256" { assumption }; apply a; assumption }
qed

theorem value_local: !n Rn t Rp Wp Fact. (!i x. i < n ==> Rp i x ==> Rn i x) ==> fact_local n Rp Wp Fact ==> local_good n Rn (gives_too t Wp) (put_value t Fact)
proof
  intro; unfold_at h2 [fact_local_def]; unfold [local_good_def]; intro; unfold_at h4 [put_value_def]; unfold [put_value_def]
  have e "load 8 h (t + i * 8) = load 8 g (t + i * 8)" { apply load_agree; intro; apply h5; right; unfold [gives_too_def, part_sets_def]; left; split >> arith }
  rewrite [e]; apply h2 "i" "load 8 g (t + i * 8)" "g" { assumption } { assumption } { intro; apply h5; have two "Rp i x \/ Wp i x" { assumption }; cases two { left; apply h1 >> assumption } { right; unfold [gives_too_def]; right; assumption } }
qed

theorem any_local: !n Rn Rp Wp Fact. (!i x. i < n ==> Rp i x ==> Rn i x) ==> fact_local n Rp Wp Fact ==> local_good n Rn Wp (any_value Fact)
proof
  intro; unfold_at h2 [fact_local_def]; unfold [local_good_def]; intro; unfold_at h4 [any_value_def]; cases h4; unfold [any_value_def]; exists "v"; split { assumption }
  apply h2 "i" "v" "g" { assumption } { assumption } { intro; apply h5; have two "Rp i x \/ Wp i x" { assumption }; cases two { left; apply h1 >> assumption } { right; assumption } }
qed

theorem run_moved: !f q q' n o id S Rn Wn Good m0. run_good f q' n o S Rn Wn Good m0 ==>
  (!R W r z c h nf vf P. r 1 = o + id ==> (!v z c nf vf. returns f R W (Mach (UPDATE (UPDATE r 9 v) 1 o) z c q' h nf vf) P) ==> returns f R W (Mach r z c q h nf vf) P) ==>
  run_good f q n (o + id) S Rn Wn Good m0
proof
  intro; unfold_at h1 [run_good_def]; unfold [run_good_def]; intro; apply h2 { assumption }
  intro; have r31 "UPDATE (UPDATE r 9 v) 1 o 31 = r 31" { simp [put_apply] }; have r30 "UPDATE (UPDATE r 9 v) 1 o 30 = r 30" { simp [put_apply] }
  apply follow "after_run (UPDATE (UPDATE r 9 v) 1 o) h Good i"
  { apply h1 { assumption } { simp [put_apply]; assumption } { simp [put_apply] } { rewrite [r31]; assumption } { rewrite [r31]; assumption } { rewrite [r31]; assumption } { rewrite [r30]; assumption } { assumption } { assumption } { rewrite [r31]; assumption } { assumption } }
  intro; have a "after_run (UPDATE (UPDATE r 9 v) 1 o) h Good i t" { assumption }; unfold_at a [after_run_def, r30]
  apply leave; unfold [after_run_def]; exists "s"; exists "y"; exists "d"; exists "g"; exists "na"; exists "ov"; conjs { assumption }
  { intro; have k "!j. 16 <= j ==> ~scratch j ==> s j = UPDATE (UPDATE r 9 v) 1 o j" { assumption }; have k2 "s j = UPDATE (UPDATE r 9 v) 1 o j" { apply k >> assumption }; have n1 "~(j = 1)" { arith }; have n2 "~(j = 9)" { arith }; rewrite [k2]; simp [put_apply, n1, n2] }
  { assumption } { assumption }
qed

theorem do_low: !t n q f R W r z c p h nf vf P. f p = Ext (Bfm 1 2 t n 0 3) ==> ~(t = 31) ==> ~(n = 31) ==> r n < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r t (MOD (r n) 16)) z c q h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; have m "MOD (r n) WORD = r n" { apply fits_word; assumption }
  have d1 "DIV (r n) 1 = r n" { have y "r n = 1 * DIV (r n) 1 + MOD (r n) 1 /\ MOD (r n) 1 < 1" { apply div_mod; arith }; cases y; arith }; have m1 "MOD (r n) 16 * 1 = MOD (r n) 16" { arith }; have k0 "pow2 0 = 1" { simp [pow2_num] }; have k4 "pow2 4 = 16" { simp [pow2_num] }
  have l "MOD (r n) 16 < WORD" { have y "r n = 16 * DIV (r n) 16 + MOD (r n) 16 /\ MOD (r n) 16 < 16" { apply div_mod; arith }; cases y; rewrite [WORD_def]; arith }
  have l2 "MOD (MOD (r n) 16) WORD = MOD (r n) 16" { apply fits_word; assumption }
  apply enter "Ext (Bfm 1 2 t n 0 3)" { assumption }
  { rewrite [go_def, ago_def, abfm_def]; simp [aget_def, aput_def, alim_def, afield_def, abfk_def, abfpos_def, abfsrc_def, h2, h3, h5, m, k0, k4, d1, m1, l2]; assumption }
qed

theorem low_number: !o id. MOD o 16 = 0 ==> id < 16 ==> MOD (o + id) 16 = id
proof intro; have y "o = 16 * DIV o 16 + MOD o 16 /\ MOD o 16 < 16" { apply div_mod; arith }; cases y; apply arith_mod "o + id" "16" "DIV o 16" "id" >> arith qed
