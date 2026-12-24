define hall f act p d1 d2 ds df b L kr =
  (decent f act /\ p + 288 < WORD /\ crew_open f p /\ crew_give f d1 p /\ crew_own f p /\ crew_take f d2 p /\ crew_close f p /\ crew_kid f p /\
   act (p + 116) = Last 8 T 1 9 /\ act (p + 192) = First 8 1 8 9 /\ act (p + 228) = First 8 1 8 1 /\ act (p + 280) = Last 8 T 0 9 /\
   WADD (p + 96) d1 = ds /\ WADD (p + 172) d2 = df /\ act ds = Call steady T 8192 /\ act df = Call steady T 8192 /\
   !j. 0 < j ==> kid_state b L p kr act j);

define camp b L RP WP =
  (MOD b 16 = 0 /\ b + L * 131072 < WORD /\ word_free b L RP /\ word_free b L WP /\
   (!x. 0 < L ==> b + 256 <= x ==> x < b + 264 ==> RP x /\ WP x) /\ (!r x. r < L ==> slip b r x \/ nest b r x ==> RP x /\ WP x));

define pushes (f:num -> instr) e k =
  ((!j. j < k ==> j < 12 ==> f (e + 4 + 4 * j) = Strx j (8 * j)) /\ (!j. j < k ==> 12 <= j ==> f (e + 4 + 4 * j) = Wide (Ws 3 0 (DIFF j 12) 31 j)));

define team_in (f:num -> instr) e k Z v off =
  (f e = Subsp Z /\ pushes f e k /\ f (e + 4 * k + 4) = Strx 30 (8 * k) /\ f (e + 4 * k + 8) = Ldrx 0 0 /\ f (e + 4 * k + 12) = Ldrx 1 8 /\
   f (e + 4 * k + 16) = Ldrx 2 (8 * DIFF k 1) /\ f (e + 4 * k + 20) = Spadd 3 v /\ f (e + 4 * k + 24) = Ext (Bl off));

define team_out (f:num -> instr) e k Z =
  (f (e + 4 * k + 28) = Movz 0 0 /\ f (e + 4 * k + 32) = Ldrx 30 (8 * k) /\ f (e + 4 * k + 36) = Addsp Z /\ f (e + 4 * k + 40) = Ret);

define stashed h o (w:num -> num) k g =
  ((!j. j < k ==> load 8 g (o + 8 * j) = w j) /\ (!x. ~(o <= x /\ x < o + 8 * k) ==> (g:num -> num) x = h x) /\ (!x. (h:num -> num) x < 256 ==> g x < 256));

theorem stashed_more: !h o w k g. stashed h o w k g ==> w k < WORD ==> stashed h o w (k + 1) (store 8 g (o + 8 * k) (w k))
proof
  intro; unfold_at h1 [stashed_def]; unfold [stashed_def]; conjs
  { intro; by_cases "j = k" { have e "j = k" { assumption }; rewrite [e]; apply load_hit; assumption }
    { have a "load 8 (store 8 g (o + 8 * k) (w k)) (o + 8 * j) = load 8 g (o + 8 * j)" { apply load_far; left; arith }; rewrite [a]; have y "!j. j < k ==> load 8 g (o + 8 * j) = w j" { assumption }; apply y; arith } }
  { intro; have a "store 8 g (o + 8 * k) (w k) x = g x" { apply store_away; intro; have y "o <= x /\ x < o + 8 * (k + 1)" { split >> arith }; absurd }; rewrite [a]
    have y "!x. ~(o <= x /\ x < o + 8 * k) ==> g x = h x" { assumption }; apply y; intro; have y "o <= x /\ x < o + 8 * (k + 1)" { split >> arith }; absurd }
  { intro; apply byte_store; have y "!x. h x < 256 ==> g x < 256" { assumption }; apply y; assumption }
qed

theorem stashed_none: !h o w. stashed h o w 0 h
proof intro; unfold [stashed_def]; conjs { intro; arith } { intro; simp } { intro; assumption } qed

define stowed (u:num -> num) z c q nf vf h o w k t = ?g. t = Mach u z c q g nf vf /\ stashed h o w k g;

define slotted (f:num -> instr) e k W o (u:num -> num) (w:num -> num) =
  (pushes f e k /\ e + 4 * k + 8 < WORD /\ u 31 = o /\ MOD o 16 = 0 /\ o + 8 * k + 8 < WORD /\
   (!x. o <= x ==> x < o + 8 * k ==> W x) /\ (!j. j < k ==> arg u j = w j) /\ (!j. j < k ==> w j < WORD));

define slots_to f (R:num -> bool) W e k o u z c h nf vf w m = (m <= k ==> returns f R W (Mach u z c (e + 4) h nf vf) (stowed u z c (e + 4 + 4 * m) nf vf h o w m));

theorem slots_more: !f R W e k o u z c h nf vf w n. slotted f e k W o u w ==> slots_to f R W e k o u z c h nf vf w n ==> slots_to f R W e k o u z c h nf vf w (n + 1)
proof
  intro; unfold_at h1 [slotted_def]; unfold_at h2 [slots_to_def]; unfold [slots_to_def]; intro
  apply follow "stowed u z c (e + 4 + 4 * n) nf vf h o w n" { have y "n <= k ==> returns f R W (Mach u z c (e + 4) h nf vf) (stowed u z c (e + 4 + 4 * n) nf vf h o w n)" { assumption }; apply y; arith }
  intro; have st "stowed u z c (e + 4 + 4 * n) nf vf h o w n t" { assumption }; unfold_at st [stowed_def]; have et "t = Mach u z c (e + 4 + 4 * n) g nf vf" { assumption }; rewrite [et]
  have pu "pushes f e k" { assumption }; unfold_at pu [pushes_def]
  have y1 "!j. j < k ==> j < 12 ==> f (e + 4 + 4 * j) = Strx j (8 * j)" { assumption }; have y2 "!j. j < k ==> 12 <= j ==> f (e + 4 + 4 * j) = Wide (Ws 3 0 (DIFF j 12) 31 j)" { assumption }; have sp "u 31 = o" { assumption }; have wt "!x. o <= x ==> x < o + 8 * k ==> W x" { assumption }
  have uw "!j. j < k ==> arg u j = w j" { assumption }; have un "arg u n = w n" { apply uw; arith }; have np "WADD (e + 4 + 4 * n) 4 = e + 4 + 4 * (n + 1)" { have a "WADD (e + 4 + 4 * n) 4 = e + 4 + 4 * n + 4" { apply wadd_small >> arith }; rewrite [a]; arith }; have ww "!j. j < k ==> w j < WORD" { assumption }; have wn "w n < WORD" { apply ww; arith }
  by_cases "n < 12"
  { have an "arg u n = u n" { apply arg_low; assumption }; have ru "u n = w n" { unfold_at un [an]; assumption }
    apply do_keep "n" "8 * n" "o + 8 * n" "w n" "e + 4 + 4 * (n + 1)" { apply y1 { arith } { assumption } } { assumption } { rewrite [sp]; assumption } { rewrite [sp] } { arith } { intro; apply wt >> arith } { assumption }
    apply leave; unfold [stowed_def]; exists "store 8 g (o + 8 * n) (w n)"; split { simp } { apply stashed_more >> assumption } }
  { have an "arg u n = dget u (DIFF n 12)" { apply arg_high; arith }; have ru "dget u (DIFF n 12) = w n" { unfold_at un [an]; assumption }
    apply do_push "DIFF n 12" "n" "o + 8 * n" "w n" "e + 4 + 4 * (n + 1)" { apply y2 { arith } { arith } } { assumption } { rewrite [sp]; assumption } { rewrite [sp] } { arith } { intro; apply wt >> arith } { assumption }
    apply leave; unfold [stowed_def]; exists "store 8 g (o + 8 * n) (w n)"; split { simp } { apply stashed_more >> assumption } }
qed

theorem slots_all: !f R W e k o u z c h nf vf w n. slotted f e k W o u w ==> slots_to f R W e k o u z c h nf vf w n
proof
  intro; gen "n"; apply num_induct
  { unfold [slots_to_def]; intro; apply leave; unfold [stowed_def]; exists "h"; split { have q "e + 4 + 0 = e + 4" { arith }; simp; rewrite [q] } { apply stashed_none } }
  { intro; have q "SUC n = n + 1" { arith }; rewrite [q]; apply slots_more >> assumption }
qed

theorem tent_with: !b L kid RP WP f act R W s P. (covers RP R ==> covers WP W ==> weaves f act (tent b L kid RP WP) R W s P) ==> weaves f act (tent b L kid RP WP) R W s P
proof
  intro; unfold [weaves_def]; intro; have g "guards (tent b L kid RP WP) R W" { assumption }; have g2 "guards (tent b L kid RP WP) R W" { assumption }; unfold_at g [guards_def]
  have k "tent b L kid RP WP B gave (memory s)" { assumption }; have k2 "tent b L kid RP WP B gave (memory s)" { assumption }
  have c "covers (all_reads B) R /\ covers (all_writes B) W" { have y "!B gave m. tent b L kid RP WP B gave m ==> covers (all_reads B) R /\ covers (all_writes B) W" { assumption }; apply y "B" "gave" "memory s"; assumption }
  unfold_at k [tent_def]; note q yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases q
  have e1 "all_reads (yard b L kid Rd Wr RP WP) = RP" { assumption }; have e2 "all_writes (yard b L kid Rd Wr RP WP) = WP" { assumption }; have eb "B = yard b L kid Rd Wr RP WP" { assumption }
  unfold_at c [eb, e1, e2]
  have w "weaves f act (tent b L kid RP WP) R W s P" { apply h1 >> assumption }; unfold_at w [weaves_def]
  have y "guards (tent b L kid RP WP) R W ==> !B gave. tent b L kid RP WP B gave (memory s) ==> drives f act (polls f (resign act)) (homely (tent b L kid RP WP) P) B s blank gave" { assumption }; apply y >> assumption
qed

define stacked a D Z x = (a <= x + D /\ x < a + 64 + Z);

define roster b L n a D Z k (R:num -> bool) (W:num -> bool) (Rn:num -> num -> bool) (Wn:num -> num -> bool) (h:num -> num) =
  ((!x. stacked a D Z x ==> R x /\ W x /\ ~plot b L x /\ h x < 256) /\ (!x. plot b L x ==> h x < 256) /\
   (!i x. i < n ==> Rn i x ==> R x /\ ~plot b L x /\ ((a + 64 <= x /\ x < a + 64 + 8 * k) \/ ~stacked a D Z x)) /\
   (!i x. i < n ==> Wn i x ==> R x /\ W x /\ ~plot b L x /\ ~stacked a D Z x) /\
   (!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Rn k x /\ ~Wn k x));

define filed (r:num -> num) = ((!j. 15 <= j ==> j <= 23 ==> r j < WORD) /\ r 29 < WORD /\ r 30 < WORD);

define team_end (r:num -> num) b L n a D Z (Wn:num -> num -> bool) (Good:num -> (num -> num) -> bool) h t =
  ?s z y m nf vf. t = Mach s z y (r 30) m nf vf /\ s 0 = 0 /\ (!j. 15 <= j ==> ~scratch j ==> s j = r j) /\ (!i. i < n ==> Good i m) /\
    (!x. (!i. i < n ==> ~Wn i x) ==> ~plot b L x ==> ~stacked a D Z x ==> m x = h x) /\ (!x. (h:num -> num) x < 256 ==> m x < 256);

theorem team_site: !b L n a D Z k id R W Rn Wn h RP WP. camp b L RP WP ==> roster b L n a D Z k R W Rn Wn h ==> covers RP R ==> covers WP W ==> MOD a 16 = 0 ==> D <= a ==> 8192 <= D ==> a + 64 + id < WORD ==> n < WORD ==>
  site b L n (a + 64 + id) a D RP WP Rn Wn
proof
  intro; unfold_at h1 [camp_def]; unfold_at h2 [roster_def]; unfold_at h3 [covers_def]; unfold_at h4 [covers_def]
  have cr "!q. R q ==> RP q" { assumption }; have cw "!q. W q ==> WP q" { assumption }
  have be "!x. bench a D x ==> stacked a D Z x /\ x < a + 64" { intro; have b1 "bench a D x" { assumption }; unfold_at b1 [bench_def]; unfold [stacked_def]; conjs >> arith }
  have st "!x. stacked a D Z x ==> R x /\ W x /\ ~plot b L x /\ h x < 256" { assumption }
  have rn "!i x. i < n ==> Rn i x ==> R x /\ ~plot b L x /\ ((a + 64 <= x /\ x < a + 64 + 8 * k) \/ ~stacked a D Z x)" { assumption }
  have wn "!i x. i < n ==> Wn i x ==> R x /\ W x /\ ~plot b L x /\ ~stacked a D Z x" { assumption }
  unfold [site_def]; conjs { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have b2 "stacked a D Z x /\ x < a + 64" { apply be; assumption }; cases b2; have s2 "R x /\ W x /\ ~plot b L x /\ h x < 256" { apply st; assumption }; cases s2; conjs { apply cr; assumption } { apply cw; assumption } { assumption } }
  { intro; have two "Rn i x \/ Wn i x" { assumption }; cases two
    { have r1 "R x /\ ~plot b L x /\ ((a + 64 <= x /\ x < a + 64 + 8 * k) \/ ~stacked a D Z x)" { apply rn "i" >> assumption }; cases r1; conjs { apply cr; assumption } { assumption } { intro; have b2 "stacked a D Z x /\ x < a + 64" { apply be; assumption }; cases b2; have y "(a + 64 <= x /\ x < a + 64 + 8 * k) \/ ~stacked a D Z x" { assumption }; cases y { arith } { absurd } } }
    { have r1 "R x /\ W x /\ ~plot b L x /\ ~stacked a D Z x" { apply wn "i" >> assumption }; cases r1; conjs { apply cr; assumption } { assumption } { intro; have b2 "stacked a D Z x /\ x < a + 64" { apply be; assumption }; cases b2; absurd } } }
  { intro; have r1 "R x /\ W x /\ ~plot b L x /\ ~stacked a D Z x" { apply wn "i" >> assumption }; cases r1; apply cw; assumption }
  { assumption }
qed

define crewing f act p d1 d2 ds df b L kr S n (Rn:num -> num -> bool) (Wn:num -> num -> bool) (Good:num -> (num -> num) -> bool) =
  (hall f act p d1 d2 ds df b L kr /\ S <= 98272 /\ local_good n Rn Wn Good);

theorem call_regs: !(u:num -> num) b w n o l v. v = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE u 0 b) 1 w) 2 n) 3 o) 30 l ==>
  v 0 = b /\ v 1 = w /\ v 2 = n /\ v 3 = o /\ v 30 = l /\ v 31 = u 31 /\ (!j. 15 <= j ==> ~(j = 30) ==> v j = u j)
proof
  intro; rewrite [h1]; conjs { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] }
  intro; have n0 "~(j = 0)" { arith }; have n1 "~(j = 1)" { arith }; have n2 "~(j = 2)" { arith }; have n3 "~(j = 3)" { arith }; have n4 "~(j = 30)" { assumption }; simp [put_apply, n0, n1, n2, n3, n4]
qed

theorem load_at: !x y m v w. load 8 m x = v ==> x = y ==> v = w ==> load 8 m y = w
proof intro; have e "x = y" { assumption }; have e2 "v = w" { assumption }; unfold_at h1 [e, e2]; assumption qed

theorem make_row: !(r:num -> num) k v. ?w:num -> num. (!j. j < k ==> w j = arg r j) /\ w k = v
proof
  intro; exists "\j. if j < k then arg r j else v"; split { intro; simp [h1] } { have no "~(k < k)" { arith }; simp [no] }
qed

theorem team_runs: !f act p d1 d2 ds df b L n a D Z k RP WP Rn Wn S Good kr kz kc kn kv R W e off id r z c h nf vf.
  crewing f act p d1 d2 ds df b L kr S n Rn Wn Good ==> team_in f e k Z id off ==> team_out f e k Z ==> e + 4 * k + 44 < WORD ==> WADD (e + 4 * k + 24) off = p ==> 3 <= k ==> k <= 20 ==>
  8 * k + 8 <= Z ==> id < 16 ==> filed r ==> (!j. j < k ==> arg r j < WORD) ==> r 0 = b ==> DIV (r 1) 16384 = L ==> arg r (DIFF k 1) = n ==>
  r 31 = a + 64 + Z ==> r 31 < WORD ==> MOD a 16 = 0 ==> MOD (r 31) 16 = 0 ==> D <= a ==> 8192 <= D ==> S <= D ==>
  camp b L RP WP ==> roster b L n a D Z k R W Rn Wn h ==>
  (!g. (!j. j < k ==> load 8 g (a + 64 + 8 * j) = arg r j) ==> (!x. a + 64 <= x ==> x < a + 64 + 8 * k ==> g x < 256) ==> (!x. ~stacked a D Z x ==> g x = h x) ==> run_good f (p + 288) n (a + 64 + id) S Rn Wn Good g) ==>
  weaves f act (tent b L (kids p kr kz kc kn kv) RP WP) R W (Mach r z c e h nf vf) (team_end r b L n a D Z Wn Good h)
proof
  intro; apply tent_with; intro
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  have ti "team_in f e k Z id off" { assumption }; have ti2 "team_in f e k Z id off" { assumption }; unfold_at ti [team_in_def]; have to "team_out f e k Z" { assumption }; unfold_at to [team_out_def]
  have cw "crewing f act p d1 d2 ds df b L kr S n Rn Wn Good" { assumption }; unfold_at cw [crewing_def]; have ha "hall f act p d1 d2 ds df b L kr" { assumption }; unfold_at ha [hall_def]
  have ro "roster b L n a D Z k R W Rn Wn h" { assumption }; have ro2 "roster b L n a D Z k R W Rn Wn h" { assumption }; unfold_at ro [roster_def]
  have fi "filed r" { assumption }; unfold_at fi [filed_def]
  have st "!x. stacked a D Z x ==> R x /\ W x /\ ~plot b L x /\ h x < 256" { assumption }
  have r31 "r 31 = a + 64 + Z" { assumption }; have r0 "r 0 = b" { assumption }; have rn "arg r (DIFF k 1) = n" { assumption }
  have small1 "!j. j < k ==> arg r j < WORD" { assumption }; have a0r "arg r 0 = r 0" { apply arg_low; arith }; have a1r "arg r 1 = r 1" { apply arg_low; arith }; have small2 "r 1 < WORD" { have y "arg r 1 < WORD" { apply small1; arith }; unfold_at y [a1r]; assumption }
  have even "MOD (a + 64) 16 = 0" { have dm "a = 16 * DIV a 16 + MOD a 16 /\ MOD a 16 < 16" { apply div_mod; arith }; cases dm; apply arith_mod "a + 64" "16" "DIV a 16 + 4" "0" >> arith }
  obtain "?w:num -> num. (!j. j < k ==> w j = arg r j) /\ w k = r 30" { apply make_row }
  have wr "!j. j < k ==> w j = arg r j" { assumption }; have wk "w k = r 30" { assumption }
  obtain "?u:num -> num. u = UPDATE r 31 (a + 64)" { exists "UPDATE r 31 (a + 64)"; simp }
  have eu "u = UPDATE r 31 (a + 64)" { assumption }; have u31 "u 31 = a + 64" { rewrite [eu]; simp [put_apply] }; have ur "!j. ~(j = 31) ==> u j = r j" { intro; rewrite [eu]; apply update_off; assumption }
  have w0 "w 0 = b" { have y "w 0 = arg r 0" { apply wr; arith }; rewrite [y, a0r]; assumption }; have w1 "w 1 = r 1" { have y "w 1 = arg r 1" { apply wr; arith }; rewrite [y]; assumption }; have wn1 "w (DIFF k 1) = n" { have y "w (DIFF k 1) = arg r (DIFF k 1)" { apply wr; have kk "k = 1 + DIFF k 1" { apply arith_diff_ge; arith }; arith }; rewrite [y]; assumption }
  have ws "!j. j < k ==> w j < WORD" { intro; have y "w j = arg r j" { apply wr; assumption }; rewrite [y]; apply small1; assumption }
  have kk "k = 1 + DIFF k 1" { apply arith_diff_ge; arith }
  have mine "!x. a + 64 <= x ==> x < a + 64 + Z ==> R x /\ W x" { intro; have s1 "stacked a D Z x" { unfold [stacked_def]; split >> arith }; have s2 "R x /\ W x /\ ~plot b L x /\ h x < 256" { apply st; assumption }; cases s2; split >> assumption }
  apply weaves_code
  apply do_subsp "Z" "a + 64" "e + 4" { assumption } { apply wadd_small >> arith } { rewrite [r31]; have d1 "WSUB (a + 64 + Z) Z = DIFF (a + 64 + Z) Z" { apply checked_sub >> arith }; rewrite [d1]; apply arith_diff; arith }
  have fold "UPDATE r 31 (a + 64) = u" { rewrite [eu] }; rewrite [fold]
  apply follow "stowed u z c (e + 4 + 4 * k) nf vf h (a + 64) w k"
  { have sl "slots_to f R W e k (a + 64) u z c h nf vf w k" { apply slots_all; unfold [slotted_def]; conjs { assumption } { arith } { assumption } { assumption } { arith } { intro; have m2 "R x /\ W x" { apply mine >> arith }; cases m2; assumption } { intro; have y "w j = arg r j" { apply wr; assumption }; rewrite [y, eu]; apply arg_put; arith } { assumption } }
    unfold_at sl [slots_to_def]; have y "k <= k ==> returns f R W (Mach u z c (e + 4) h nf vf) (stowed u z c (e + 4 + 4 * k) nf vf h (a + 64) w k)" { assumption }; apply y; arith }
  intro; have so "stowed u z c (e + 4 + 4 * k) nf vf h (a + 64) w k t" { assumption }; unfold_at so [stowed_def]; have et "t = Mach u z c (e + 4 + 4 * k) g nf vf" { assumption }; rewrite [et]
  have e4 "e + 4 + 4 * k = e + 4 * k + 4" { arith }; rewrite [e4]
  have u30 "u 30 = w k" { rewrite [wk]; apply ur; arith }
  apply do_keep "30" "8 * k" "a + 64 + 8 * k" "w k" "e + 4 * k + 8" { assumption } { have q "WADD (e + 4 * k + 4) 4 = e + 4 * k + 4 + 4" { apply wadd_small >> arith }; rewrite [q]; arith } { rewrite [u31]; assumption } { rewrite [u31] } { arith }
  { intro; have m2 "R (a + 64 + 8 * k + j) /\ W (a + 64 + 8 * k + j)" { apply mine >> arith }; cases m2; assumption } { assumption }
  have sa "stashed h (a + 64) w (k + 1) (store 8 g (a + 64 + 8 * k) (w k))" { apply stashed_more { assumption } { rewrite [wk]; assumption } }
  obtain "?m:num -> num. m = store 8 g (a + 64 + 8 * k) (w k)" { exists "store 8 g (a + 64 + 8 * k) (w k)"; simp }
  have em "store 8 g (a + 64 + 8 * k) (w k) = m" { have y "m = store 8 g (a + 64 + 8 * k) (w k)" { assumption }; rewrite [y] }; rewrite [em]; unfold_at sa [em]
  have sm "stashed h (a + 64) w (k + 1) m" { assumption }; unfold_at sm [stashed_def]
  have lm "!j. j < k + 1 ==> load 8 m (a + 64 + 8 * j) = w j" { assumption }; have om "!x. ~(a + 64 <= x /\ x < a + 64 + 8 * (k + 1)) ==> m x = h x" { assumption }; have bm "!x. h x < 256 ==> m x < 256" { assumption }
  have l0 "load 8 m (a + 64) = b" { apply load_at "a + 64 + 8 * 0" "a + 64" "m" "w 0" { apply lm; arith } { arith } { assumption } }
  have l1 "load 8 m (a + 64 + 8) = r 1" { apply load_at "a + 64 + 8 * 1" "a + 64 + 8" "m" "w 1" { apply lm; arith } { arith } { assumption } }
  have l2 "load 8 m (a + 64 + 8 * DIFF k 1) = n" { apply load_at "a + 64 + 8 * DIFF k 1" "a + 64 + 8 * DIFF k 1" "m" "w (DIFF k 1)" { apply lm; arith } { arith } { assumption } }
  have lk "load 8 m (a + 64 + 8 * k) = r 30" { apply load_at "a + 64 + 8 * k" "a + 64 + 8 * k" "m" "w k" { apply lm; arith } { arith } { assumption } }
  have next "!q i. q + i < WORD ==> WADD q i = q + i" { intro; apply wadd_small; arith }
  have rd "!x. a + 64 <= x ==> x < a + 64 + Z ==> R x" { intro; have m2 "R x /\ W x" { apply mine >> arith }; cases m2; assumption }
  apply do_fetch "0" "0" "a + 64" "b" "e + 4 * k + 12" { assumption } { have q "WADD (e + 4 * k + 8) 4 = e + 4 * k + 8 + 4" { apply next; arith }; rewrite [q]; arith } { rewrite [u31]; assumption } { rewrite [u31]; arith } { arith } { intro; apply rd >> arith } { assumption }
  apply do_fetch "1" "8" "a + 64 + 8" "r 1" "e + 4 * k + 16" { assumption } { have q "WADD (e + 4 * k + 12) 4 = e + 4 * k + 12 + 4" { apply next; arith }; rewrite [q]; arith } { simp [put_apply, u31]; assumption } { simp [put_apply, u31] } { arith } { intro; apply rd >> arith } { assumption }
  apply do_fetch "2" "8 * DIFF k 1" "a + 64 + 8 * DIFF k 1" "n" "e + 4 * k + 20" { assumption } { have q "WADD (e + 4 * k + 16) 4 = e + 4 * k + 16 + 4" { apply next; arith }; rewrite [q]; arith } { simp [put_apply, u31]; assumption } { simp [put_apply, u31] } { arith } { intro; apply rd >> arith } { assumption }
  apply enter "Spadd 3 id" { assumption }
  have p20 "WADD (e + 4 * k + 20) 4 = e + 4 * k + 24" { have q "WADD (e + 4 * k + 20) 4 = e + 4 * k + 20 + 4" { apply next; arith }; rewrite [q]; arith }
  have p0 "WADD (a + 64) id = a + 64 + id" { apply next; arith }
  have sp3 "UPDATE (UPDATE (UPDATE u 0 b) 1 (r 1)) 2 n 31 = a + 64" { simp [put_apply, u31] }
  rewrite [go_def, p20, sp3, p0]
  apply do_call "off" "e + 4 * k + 28" "p" { assumption } { have q "WADD (e + 4 * k + 24) 4 = e + 4 * k + 24 + 4" { apply next; arith }; rewrite [q]; arith } { assumption }
  obtain "?v:num -> num. UPDATE (UPDATE (UPDATE (UPDATE (UPDATE u 0 b) 1 (r 1)) 2 n) 3 (a + 64 + id)) 30 (e + 4 * k + 28) = v" { exists "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE u 0 b) 1 (r 1)) 2 n) 3 (a + 64 + id)) 30 (e + 4 * k + 28)"; rewrite [reflexive] }
  have fv "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE u 0 b) 1 (r 1)) 2 n) 3 (a + 64 + id)) 30 (e + 4 * k + 28) = v" { assumption }; rewrite [fv]
  have cr "v 0 = b /\ v 1 = r 1 /\ v 2 = n /\ v 3 = a + 64 + id /\ v 30 = e + 4 * k + 28 /\ v 31 = u 31 /\ (!j. 15 <= j ==> ~(j = 30) ==> v j = u j)" { apply call_regs; rewrite [fv] }; cases cr
  have v31 "v 31 = a + 64" { have y "v 31 = u 31" { assumption }; rewrite [y]; assumption }; have v30 "v 30 = e + 4 * k + 28" { assumption }
  have vr "!j. 15 <= j ==> ~(j = 30) ==> ~(j = 31) ==> v j = r j" { intro; have y "v j = u j" { have q "!j. 15 <= j ==> ~(j = 30) ==> v j = u j" { assumption }; apply q >> assumption }; rewrite [y]; apply ur; assumption }
  have vs "!j. 15 <= j ==> j <= 23 ==> v j < WORD" { intro; have y "v j = r j" { apply vr >> arith }; rewrite [y]; have q "!j. 15 <= j ==> j <= 23 ==> r j < WORD" { assumption }; apply q >> assumption }
  have sv "small v" { unfold [small_def]; conjs { apply vs >> arith } { apply vs >> arith } { apply vs >> arith } { apply vs >> arith } { apply vs >> arith } { apply vs >> arith } { have y "v 29 = r 29" { apply vr >> arith }; rewrite [y]; assumption } { rewrite [v30]; arith } }
  have in1 "!x. ~stacked a D Z x ==> m x = h x" { intro; apply om; intro; have y "stacked a D Z x" { unfold [stacked_def]; split >> arith }; absurd }
  have ncount "n < WORD" { have y "arg r (DIFF k 1) < WORD" { apply small1; arith }; unfold_at y [rn]; assumption }
  have wo "world f act p d1 d2 ds df b L n (a + 64 + id) a D RP WP Rn Wn S Good m kr kz kc kn kv"
  { unfold [world_def]; conjs { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
    { apply team_site "b" "L" "n" "a" "D" "Z" "k" "id" "R" "W" "Rn" "Wn" "h" >> { assumption | arith } }
    { have y "!g. (!j. j < k ==> load 8 g (a + 64 + 8 * j) = arg r j) ==> (!x. a + 64 <= x ==> x < a + 64 + 8 * k ==> g x < 256) ==> (!x. ~stacked a D Z x ==> g x = h x) ==> run_good f (p + 288) n (a + 64 + id) S Rn Wn Good g" { assumption }; apply y { intro; have q "load 8 m (a + 64 + 8 * j) = w j" { apply lm; arith }; rewrite [q]; apply wr; assumption } { intro; apply bm; have s1 "stacked a D Z x" { unfold [stacked_def]; split >> arith }; have s2 "R x /\ W x /\ ~plot b L x /\ h x < 256" { apply st; assumption }; cases s2; assumption } { assumption } }
    { assumption } { assumption } { assumption } { assumption } { simp } { simp } { simp } { simp }
    { intro; apply bm; have two "plot b L x \/ bench a D x" { assumption }; cases two { have y "!x. plot b L x ==> h x < 256" { assumption }; apply y; assumption }
      { have bn "bench a D x" { assumption }; unfold_at bn [bench_def]; have s1 "stacked a D Z x" { unfold [stacked_def]; split >> arith }; have s2 "R x /\ W x /\ ~plot b L x /\ h x < 256" { apply st; assumption }; cases s2; assumption } } }
  apply leave; apply follow_w "crew_after v b L n a D Rn Wn Good m"
  { apply crew_weaves "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "a + 64 + id" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m" "kr" "kz" "kc" "kn" "kv" "R" "W" "r 1" >> assumption }
  intro; have ca "crew_after v b L n a D Rn Wn Good m t'" { assumption }; unfold_at ca [crew_after_def]
  have et2 "t' = Mach s z' y (v 30) m' nf' vf'" { assumption }; have sr "!j. 15 <= j ==> ~scratch j ==> s j = v j" { assumption }
  have td "tide b L n a D Rn Wn Good m (\i. T) m'" { assumption }; unfold_at td [tide_def]
  have t1 "!i. i < n ==> T ==> Good i m'" { assumption }
  have t3 "!x. (!i. i < n ==> ~Wn i x) ==> ~bench a D x ==> ~plot b L x ==> m' x = m x" { assumption }; have t4 "!x. m x < 256 ==> m' x < 256" { assumption }
  have wn2 "!i x. i < n ==> Wn i x ==> R x /\ W x /\ ~plot b L x /\ ~stacked a D Z x" { assumption }
  have s31 "s 31 = a + 64" { have y "s 31 = v 31" { apply sr { arith } { simp [scratch_def] } }; rewrite [y]; assumption }
  have high "!x. a + 64 <= x ==> x < a + 64 + Z ==> m' x = m x"
  { intro; have s1 "stacked a D Z x" { unfold [stacked_def]; split >> arith }; have s2 "R x /\ W x /\ ~plot b L x /\ h x < 256" { apply st; assumption }; cases s2
    apply t3 { intro; intro; have w3 "R x /\ W x /\ ~plot b L x /\ ~stacked a D Z x" { apply wn2 "i" >> assumption }; cases w3; absurd } { intro; have bn "bench a D x" { assumption }; unfold_at bn [bench_def]; arith } { assumption } }
  have lb "load 8 m' (a + 64 + 8 * k) = r 30" { have y "load 8 m' (a + 64 + 8 * k) = load 8 m (a + 64 + 8 * k)" { apply load_agree; intro; apply high >> arith }; rewrite [y]; assumption }
  rewrite [et2, v30]; apply weaves_code
  apply do_movz "0" "0" "e + 4 * k + 32" { assumption } { have q "WADD (e + 4 * k + 28) 4 = e + 4 * k + 28 + 4" { apply next; arith }; rewrite [q]; arith }
  apply do_fetch "30" "8 * k" "a + 64 + 8 * k" "r 30" "e + 4 * k + 36" { assumption } { have q "WADD (e + 4 * k + 32) 4 = e + 4 * k + 32 + 4" { apply next; arith }; rewrite [q]; arith } { simp [put_apply, s31]; assumption } { simp [put_apply, s31] } { arith } { intro; apply rd >> arith } { assumption }
  apply do_addsp "Z" "a + 64 + Z" "e + 4 * k + 40" { assumption } { have q "WADD (e + 4 * k + 36) 4 = e + 4 * k + 36 + 4" { apply next; arith }; rewrite [q]; arith } { simp [put_apply, s31]; apply next; arith }
  apply do_ret "r 30" { assumption } { simp [put_apply] }
  apply leave; apply leave_w; unfold [team_end_def]; exists "UPDATE (UPDATE (UPDATE s 0 0) 30 (r 30)) 31 (a + 64 + Z)"; exists "z'"; exists "y"; exists "m'"; exists "nf'"; exists "vf'"; conjs
  { simp } { simp [put_apply] }
  { intro; by_cases "j = 31" { have ej "j = 31" { assumption }; rewrite [ej, r31]; simp [put_apply] }
    { by_cases "j = 30" { have ej "j = 30" { assumption }; rewrite [ej]; simp [put_apply] }
      { have n0 "~(j = 0)" { arith }; have n1 "~(j = 30)" { assumption }; have n2 "~(j = 31)" { assumption }; have y "s j = r j" { have y1 "s j = v j" { apply sr >> assumption }; rewrite [y1]; apply vr >> assumption }; simp [put_apply, n0, n1, n2, y] } } }
  { intro; apply t1 { assumption } { simp } }
  { intro; have q1 "m' x = m x" { apply t3 { assumption } { intro; have bn "bench a D x" { assumption }; unfold_at bn [bench_def]; have s1 "stacked a D Z x" { unfold [stacked_def]; split >> arith }; absurd } { assumption } }; rewrite [q1]; apply in1; assumption }
  { intro; apply t4; apply bm; assumption }
qed
