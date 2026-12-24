define crew_open (f:num -> instr) p =
  (f p = Ext (Ldp 2 0 29 30 31 1 18446744073709551552) /\ f (p + 4) = Ext (Ldp 2 0 19 20 31 0 16) /\ f (p + 8) = Ext (Ldp 2 0 21 22 31 0 32) /\ f (p + 12) = Ext (Ldp 2 0 23 15 31 0 48) /\ f (p + 16) = Mov 19 0 /\ f (p + 20) = Ext (Bfm 1 2 20 1 14 63) /\ f (p + 24) = Mov 21 2 /\ f (p + 28) = Mov 22 3 /\ f (p + 32) = Movz 23 0 /\ f (p + 36) = Cbz 20 88 /\ f (p + 40) = Ext (Ldst 3 1 8 19 0 256) /\ f (p + 44) = Addi 8 8 1 /\ f (p + 48) = Cbz 8 76 /\ f (p + 52) = Ext (Ldst 3 0 8 19 0 256));

define crew_give (f:num -> instr) d1 p =
  (f (p + 56) = Addi 8 23 1 /\ f (p + 60) = Cmp 8 21 /\ f (p + 64) = Bhs 60 /\ f (p + 68) = Cmp 23 20 /\ f (p + 72) = Bhs 52 /\ f (p + 76) = Ext (AddR 1 0 0 0 0 19 23 17) /\ f (p + 80) = Ext (Ldst 3 0 23 0 0 512) /\ f (p + 84) = Ext (Ldst 3 0 22 0 0 520) /\ f (p + 88) = Ext (Ldst 3 1 1 19 0 256) /\ f (p + 92) = Adr 2 136 /\ f (p + 96) = Ext (Bl d1) /\ f (p + 100) = Ext (Cbr 1 1 0 24) /\ f (p + 104) = Ext (Ldst 3 1 1 19 0 256) /\ f (p + 108) = Ext (AddR 1 0 0 0 9 19 23 17) /\ f (p + 112) = Addi 23 23 1 /\ f (p + 120) = Branch 18446744073709551552);

define crew_own (f:num -> instr) p =
  (f (p + 124) = Mov 20 23 /\ f (p + 128) = Cmp 20 21 /\ f (p + 132) = Bhs 24 /\ f (p + 136) = Mov 0 20 /\ f (p + 140) = Mov 1 22 /\ f (p + 144) = Ext (Bl 144) /\ f (p + 148) = Addi 20 20 1 /\ f (p + 152) = Branch 18446744073709551592);

define crew_take (f:num -> instr) d2 p =
  (f (p + 156) = Movz 20 0 /\ f (p + 160) = Cmp 20 23 /\ f (p + 164) = Bhs 44 /\ f (p + 168) = Ext (AddR 1 0 0 0 0 19 20 17) /\ f (p + 172) = Ext (Bl d2) /\ f (p + 176) = Ext (Ldst 3 1 1 19 0 256) /\ f (p + 180) = Ext (AddR 1 0 0 0 9 19 20 17) /\ f (p + 184) = Addi 9 9 128 /\ f (p + 188) = Addi 20 20 1 /\ f (p + 196) = Sub 8 8 1 /\ f (p + 200) = Ext (Cbr 1 1 8 18446744073709551608) /\ f (p + 204) = Branch 18446744073709551572);

define crew_close (f:num -> instr) p =
  (f (p + 208) = Ext (Ldp 2 1 19 20 31 0 16) /\ f (p + 212) = Ext (Ldp 2 1 21 22 31 0 32) /\ f (p + 216) = Ext (Ldp 2 1 23 15 31 0 48) /\ f (p + 220) = Ext (Ldp 2 1 29 30 31 2 64) /\ f (p + 224) = Ret);

define crew_kid (f:num -> instr) p =
  (f (p + 232) = Sub 8 8 0 /\ f (p + 236) = Ext (Cbr 1 1 8 18446744073709551608) /\ f (p + 240) = Subsp 32 /\ f (p + 244) = Ext (Ldp 2 0 0 1 31 0 0) /\ f (p + 248) = Strx 30 16 /\ f (p + 252) = Ext (Ldst 3 1 0 1 0 512) /\ f (p + 256) = Ext (Ldst 3 1 1 1 0 520) /\ f (p + 260) = Ext (Bl 28) /\ f (p + 264) = Ext (Ldp 2 1 0 1 31 0 0) /\ f (p + 268) = Ldrx 30 16 /\ f (p + 272) = Addsp 32 /\ f (p + 276) = Addi 9 1 128 /\ f (p + 284) = Ret);

define able (R:num -> bool) a k = !j. j < k ==> R (a + j);

define away j = (16 <= j /\ ~scratch j /\ ~(19 <= j /\ j <= 23) /\ ~(j = 30) /\ ~(j = 31));

define desk (r:num -> num) b n fr a (e:num -> num) = (r 19 = b /\ r 21 = n /\ r 22 = fr /\ r 31 = a /\ !j. away j ==> r j = e j);

define small (r:num -> num) = (r 15 < WORD /\ r 19 < WORD /\ r 20 < WORD /\ r 21 < WORD /\ r 22 < WORD /\ r 23 < WORD /\ r 29 < WORD /\ r 30 < WORD);

define pushed h a (r:num -> num) =
  store 8 (store 8 (store 8 (store 8 (store 8 (store 8 (store 8 (store 8 h a (r 29)) (a + 8) (r 30)) (a + 16) (r 19)) (a + 24) (r 20)) (a + 32) (r 21)) (a + 40) (r 22)) (a + 48) (r 23)) (a + 56) (r 15);

theorem able_part: !R a k b m. able R a k ==> a <= b ==> b + m <= a + k ==> able R b m
proof
  intro; unfold_at h1 [able_def]; unfold [able_def]; intro
  have g "R (a + DIFF (b + j) a)" { apply h1; diffs; arith }; have e "a + DIFF (b + j) a = b + j" { diffs; arith }; unfold_at g [e]; assumption
qed

theorem able_at: !R a k b m. able R a k ==> a <= b ==> b + m <= a + k ==> !j. j < m ==> R (b + j)
proof intro; have g "able R b m" { apply able_part "R" "a" "k" >> assumption }; unfold_at g [able_def]; apply h5; assumption qed

theorem able_all: !R a k. able R a k ==> !j. j < k ==> R (a + j)
proof intro; unfold_at h1 [able_def]; apply h1; assumption qed

theorem desk_put: !r b n fr a e t v. desk r b n fr a e ==> ~(t = 19) ==> ~(t = 21) ==> ~(t = 22) ==> ~(t = 31) ==> ~away t ==> desk (UPDATE r t v) b n fr a e
proof
  intro; unfold_at h1 [desk_def]; unfold [desk_def]
  have n1 "~(19 = t)" { arith }; have n2 "~(21 = t)" { arith }; have n3 "~(22 = t)" { arith }; have n4 "~(31 = t)" { arith }
  rewrite [put_apply]; conjs { simp [n1]; assumption } { simp [n2]; assumption } { simp [n3]; assumption } { simp [n4]; assumption }
  { intro; have ne "~(j = t)" { intro; have e "j = t" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
    simp [ne]; have g "!j. away j ==> r j = e j" { assumption }; apply g; assumption }
qed

theorem here_away: ~away 0 /\ ~away 1 /\ ~away 2 /\ ~away 8 /\ ~away 9 /\ ~away 15 /\ ~away 19 /\ ~away 20 /\ ~away 21 /\ ~away 22 /\ ~away 23 /\ ~away 30 /\ ~away 31
proof unfold [away_def]; conjs >> simp qed

theorem away_not: !j. away j ==> ~(j = 0) /\ ~(j = 1) /\ ~(j = 2) /\ ~(j = 8) /\ ~(j = 9) /\ ~(j = 15) /\ ~(j = 19) /\ ~(j = 20) /\ ~(j = 21) /\ ~(j = 22) /\ ~(j = 23) /\ ~(j = 30) /\ ~(j = 31)
proof
  intro; note ha here_away; cases ha; conjs
  { intro; have e "j = 0" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 1" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 2" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 8" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 9" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 15" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 19" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 20" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 21" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 22" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 23" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 30" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
  { intro; have e "j = 31" { assumption }; have w "away j" { assumption }; unfold_at w [e]; absurd }
qed

theorem seg_open: !p a b n fr words v f R W r z c h nf vf P. crew_open f p ==> p + 288 < WORD ==> r 31 = a + 64 ==> MOD a 16 = 0 ==> a + 64 < WORD ==> able W a 64 ==>
  small r ==> r 0 = b ==> r 1 = words ==> words < WORD ==> r 2 = n ==> r 3 = fr ==>
  (~(DIV words 16384 = 0) ==> able R (b + 256) 8 /\ able W (b + 256) 8 /\ b + 264 <= WORD /\ load 8 (pushed h a r) (b + 256) = v /\ v < WORD) ==>
  (!s z c nf vf. DIV words 16384 = 0 \/ v + 1 = WORD ==> desk s b n fr a r ==> s 20 = DIV words 16384 ==> s 23 = 0 ==> returns f R W (Mach s z c (p + 124) (pushed h a r) nf vf) P) ==>
  (!s z c nf vf. ~(DIV words 16384 = 0) ==> v + 1 < WORD ==> desk s b n fr a r ==> s 20 = DIV words 16384 ==> s 23 = 0 ==> returns f R W (Mach s z c (p + 56) (store 8 (pushed h a r) (b + 256) (v + 1)) nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; unfold_at h1 [crew_open_def]; unfold_at h7 [small_def]
  have ma "MOD (a + 64) 16 = 0" { have k "a = 16 * DIV a 16 + MOD a 16 /\ MOD a 16 < 16" { apply div_mod; arith }; cases k; apply arith_mod "a + 64" "16" "DIV a 16 + 4" "0" >> arith }
  apply do_pair_push "29" "30" "18446744073709551552" "a" "r 29" "r 30" "p + 4" { assumption } { arith } { arith } { apply wadd_small >> arith } { have back "WADD (a + 64) 18446744073709551552 = a + 0" { apply pc_back { simp [WORD_def] } { arith } }; have z "a + 0 = a" { arith }; rewrite [h3, back, z] } { rewrite [h3]; assumption } { arith } { apply able_at "W" "a" "64" { assumption } { arith } { arith } } { simp } { simp } { assumption } { assumption }
  apply do_pair_store "19" "20" "16" "a + 16" "r 19" "r 20" "p + 8" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { simp [put_apply]; assumption } { arith } { apply able_at "W" "a" "64" { assumption } { arith } { arith } } { simp [put_apply] } { simp [put_apply] } { assumption } { assumption }
  apply do_pair_store "21" "22" "32" "a + 32" "r 21" "r 22" "p + 12" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { simp [put_apply]; assumption } { arith } { apply able_at "W" "a" "64" { assumption } { arith } { arith } } { simp [put_apply] } { simp [put_apply] } { assumption } { assumption }
  apply do_pair_store "23" "15" "48" "a + 48" "r 23" "r 15" "p + 16" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { simp [put_apply]; assumption } { arith } { apply able_at "W" "a" "64" { assumption } { arith } { arith } } { simp [put_apply] } { simp [put_apply] } { assumption } { assumption }
  have shape "store 8 (store 8 (store 8 (store 8 (store 8 (store 8 (store 8 (store 8 h a (r 29)) (a + 8) (r 30)) (a + 16) (r 19)) (a + 16 + 8) (r 20)) (a + 32) (r 21)) (a + 32 + 8) (r 22)) (a + 48) (r 23)) (a + 48 + 8) (r 15) = pushed h a r"
  { have e1 "a + 16 + 8 = a + 24" { arith }; have e2 "a + 32 + 8 = a + 40" { arith }; have e3 "a + 48 + 8 = a + 56" { arith }; rewrite [e1, e2, e3, pushed_def] }
  rewrite [shape]
  apply do_mov "19" "0" "b" "p + 20" { assumption } { apply wadd_small >> arith } { simp [put_apply]; assumption }
  apply do_limit "20" "1" "p + 24" { assumption } { arith } { arith } { simp [put_apply]; arith } { apply wadd_small >> arith }
  have wd "UPDATE (UPDATE r 31 a) 19 b 1 = words" { simp [put_apply]; assumption }; rewrite [wd]
  apply do_mov "21" "2" "n" "p + 28" { assumption } { apply wadd_small >> arith } { simp [put_apply]; assumption }
  apply do_mov "22" "3" "fr" "p + 32" { assumption } { apply wadd_small >> arith } { simp [put_apply]; assumption }
  apply do_movz "23" "0" "p + 36" { assumption } { apply wadd_small >> arith }
  have dk "desk (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0) b n fr a r"
  { unfold [desk_def]; conjs { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] }
    { intro; note an away_not "j"; have an2 "~(j = 0) /\ ~(j = 1) /\ ~(j = 2) /\ ~(j = 8) /\ ~(j = 9) /\ ~(j = 15) /\ ~(j = 19) /\ ~(j = 20) /\ ~(j = 21) /\ ~(j = 22) /\ ~(j = 23) /\ ~(j = 30) /\ ~(j = 31)" { apply an; assumption }; cases an2
      have n1 "~(j = 31)" { assumption }; have n2 "~(j = 19)" { assumption }; have n3 "~(j = 20)" { assumption }; have n4 "~(j = 21)" { assumption }; have n5 "~(j = 22)" { assumption }; have n6 "~(j = 23)" { assumption }; simp [put_apply, n1, n2, n3, n4, n5, n6] } }
  have e20 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0 20 = DIV words 16384" { simp [put_apply] }
  apply do_cbz "20" "88" "p + 40" "p + 124" { assumption } { apply wadd_small >> arith } { apply wadd_small >> arith }
  { intro; have nz "~(DIV words 16384 = 0)" { have z "~(UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0 20 = 0)" { assumption }; unfold_at z [e20]; assumption }
    have cell "able R (b + 256) 8 /\ able W (b + 256) 8 /\ b + 264 <= WORD /\ load 8 (pushed h a r) (b + 256) = v /\ v < WORD" { apply h13; assumption }; cases cell
    apply do_load "8" "19" "256" "b + 256" "v" "p + 44" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { arith } { apply able_all; assumption } { assumption } { assumption }
    note ha here_away; cases ha
    by_cases "v + 1 = WORD"
    { have w0 "WADD v 1 = 0" { unfold [WADD_def]; apply arith_mod "v + 1" "WORD" "1" "0" { arith } { simp [WORD_def] } }
      apply do_addi "8" "8" "1" "0" "p + 48" { assumption } { apply wadd_small >> arith } { simp [put_apply, w0] }
      apply do_cbz "8" "76" "p + 52" "p + 124" { assumption } { apply wadd_small >> arith } { apply wadd_small >> arith }
      { intro; have z "~(UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0) 8 v) 8 0 8 = 0)" { assumption }; have y "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0) 8 v) 8 0 8 = 0" { simp [put_apply] }; absurd }
      { intro; apply h14 { right; assumption } { apply desk_put { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply] } { simp [put_apply] } } }
    { have lt "v + 1 < WORD" { arith }
      apply do_addi "8" "8" "1" "v + 1" "p + 48" { assumption } { apply wadd_small >> arith } { simp [put_apply]; apply wadd_small { simp } { assumption } }
      apply do_cbz "8" "76" "p + 52" "p + 124" { assumption } { apply wadd_small >> arith } { apply wadd_small >> arith }
      { intro; apply do_store "8" "19" "256" "b + 256" "v + 1" "p + 56" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { arith } { apply able_all; assumption } { simp [put_apply] } { assumption }
        apply h15 { assumption } { assumption } { apply desk_put { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply] } { simp [put_apply] } }
      { intro; have z "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0) 8 v) 8 (v + 1) 8 = 0" { assumption }; have y "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0) 8 v) 8 (v + 1) 8 = v + 1" { simp [put_apply] }; unfold_at z [y]; arith } } }
  { intro; have z "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 a) 19 b) 20 (DIV words 16384)) 21 n) 22 fr) 23 0 20 = 0" { assumption }; unfold_at z [e20]; apply h14 { left; assumption } { assumption } { assumption } { simp [put_apply] } }
qed

theorem desk_is: !r b n fr a e. desk r b n fr a e ==> r 19 = b /\ r 21 = n /\ r 22 = fr /\ r 31 = a
proof intro; unfold_at h1 [desk_def]; conjs >> assumption qed

theorem seg_give: !p d1 b n fr a e L i c ds f R W s z k h nf vf P. crew_give f d1 p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 20 = L ==> s 23 = i ==> b + L * 131072 <= WORD ==> i <= L ==> fr < WORD ==>
  WADD (p + 96) d1 = ds ==>
  (i + 1 < n ==> i < L ==> able W (b + i * 131072 + 512) 16 /\ able R (b + 256) 8 /\ load 8 (store 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 520) fr) (b + 256) = c /\ c < WORD) ==>
  (!s z k nf vf. n <= i + 1 \/ L <= i ==> desk s b n fr a e ==> s 20 = L ==> s 23 = i ==> returns f R W (Mach s z k (p + 124) h nf vf) P) ==>
  (!s z k nf vf. i + 1 < n ==> i < L ==> desk s b n fr a e ==> s 20 = L ==> s 23 = i ==> s 0 = b + i * 131072 ==> s 1 = c ==> s 30 = p + 100 ==> s 2 = p + 228 ==>
    returns f R W (Mach s z k ds (store 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 520) fr) nf vf) P) ==>
  returns f R W (Mach s z k (p + 56) h nf vf) P
proof
  intro; unfold_at h1 [crew_give_def]
  note di desk_is "s" "b" "n" "fr" "a" "e"; have di2 "s 19 = b /\ s 21 = n /\ s 22 = fr /\ s 31 = a" { apply di; assumption }; cases di2
  have r19 "s 19 = b" { assumption }; have r21 "s 21 = n" { assumption }; have r22 "s 22 = fr" { assumption }; have r23 "s 23 = i" { assumption }; have r20 "s 20 = L" { assumption }
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  note ha here_away; cases ha
  apply do_addi "8" "23" "1" "i + 1" "p + 60" { assumption } { apply wadd_small >> arith } { rewrite [r23]; apply wadd_small >> arith }
  have d1x "desk (UPDATE s 8 (i + 1)) b n fr a e" { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } }
  apply do_compare "8" "21" "60" "p + 68" "p + 124" { assumption } { have k "p + 60 + 4 = p + 64" { arith }; rewrite [k]; assumption } { apply wadd_small >> arith } { apply wadd_small >> arith } { apply wadd_small >> arith }
  { intro; apply do_compare "23" "20" "52" "p + 76" "p + 124" { have k "p + 68 = p + 68" { simp }; assumption } { have k "p + 68 + 4 = p + 72" { arith }; rewrite [k]; assumption } { apply wadd_small >> arith } { apply wadd_small >> arith } { apply wadd_small >> arith }
    { intro; have c1 "i + 1 < n" { have x "UPDATE s 8 (i + 1) 8 < UPDATE s 8 (i + 1) 21" { assumption }; simp_at x [put_apply, r21]; assumption }
      have c2 "i < L" { have x "UPDATE s 8 (i + 1) 23 < UPDATE s 8 (i + 1) 20" { assumption }; simp_at x [put_apply, r23, r20]; assumption }
      have ri "able W (b + i * 131072 + 512) 16 /\ able R (b + 256) 8 /\ load 8 (store 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 520) fr) (b + 256) = c /\ c < WORD" { apply h10 >> assumption }; cases ri
      apply do_shift "0" "19" "23" "b + i * 131072" "p + 80" { assumption } { arith } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r19, r23] } { arith }
      apply do_store "23" "0" "512" "b + i * 131072 + 512" "i" "p + 84" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { arith } { apply able_at "W" "b + i * 131072 + 512" "16" { assumption } { arith } { arith } } { simp [put_apply]; assumption } { arith }
      apply do_store "22" "0" "520" "b + i * 131072 + 520" "fr" "p + 88" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { arith } { apply able_at "W" "b + i * 131072 + 512" "16" { assumption } { arith } { arith } } { simp [put_apply]; assumption } { assumption }
      apply do_load "1" "19" "256" "b + 256" "c" "p + 92" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r19] } { arith } { apply able_all; assumption } { assumption } { assumption }
      apply do_adr "2" "136" "p + 228" "p + 96" { assumption } { apply wadd_small >> arith } { apply wadd_small >> arith }
      apply do_call "d1" "p + 100" "ds" { assumption } { apply wadd_small >> arith } { assumption }
      apply h12 { assumption } { assumption } { apply desk_put { apply desk_put { apply desk_put { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } }
    { intro; apply h11 { right; have x "UPDATE s 8 (i + 1) 20 <= UPDATE s 8 (i + 1) 23" { assumption }; simp_at x [put_apply, r23, r20]; assumption } { assumption } { simp [put_apply]; assumption } { simp [put_apply]; assumption } } }
  { intro; apply h11 { left; have x "UPDATE s 8 (i + 1) 21 <= UPDATE s 8 (i + 1) 8" { assumption }; simp_at x [put_apply, r21]; assumption } { assumption } { simp [put_apply]; assumption } { simp [put_apply]; assumption } }
qed

theorem seg_spawned: !p d1 b n fr a e L i c f R W s z k h nf vf P. crew_give f d1 p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 20 = L ==> s 23 = i ==> b + L * 131072 <= WORD ==> i < L ==>
  able R (b + 256) 8 ==> load 8 h (b + 256) = c ==> c < WORD ==>
  returns f R W (Mach s z k (p + 124) h nf vf) P ==>
  (!s. desk s b n fr a e ==> s 20 = L ==> s 23 = i + 1 ==> s 9 = b + i * 131072 ==> s 1 = c ==> returns f R W (Mach s z k (p + 116) h nf vf) P) ==>
  returns f R W (Mach s z k (p + 100) h nf vf) P
proof
  intro; unfold_at h1 [crew_give_def]
  note di desk_is "s" "b" "n" "fr" "a" "e"; have di2 "s 19 = b /\ s 21 = n /\ s 22 = fr /\ s 31 = a" { apply di; assumption }; cases di2
  have r19 "s 19 = b" { assumption }; have r21 "s 21 = n" { assumption }; have r22 "s 22 = fr" { assumption }; have r31 "s 31 = a" { assumption }
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  note ha here_away; cases ha
  have r23 "s 23 = i" { assumption }; have r20 "s 20 = L" { assumption }
  apply do_cbnz_any "0" "24" "p + 104" "p + 124" { assumption } { arith } { apply wadd_small >> arith } { apply wadd_small >> arith }
  { apply do_load "1" "19" "256" "b + 256" "c" "p + 108" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [r19] } { arith } { apply able_all; assumption } { assumption } { assumption }
    apply do_shift "9" "19" "23" "b + i * 131072" "p + 112" { assumption } { arith } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r19, r23] } { arith }
    apply do_addi "23" "23" "1" "i + 1" "p + 116" { assumption } { apply wadd_small >> arith } { simp [put_apply, r23]; apply wadd_small >> arith }
    have goal "!s. desk s b n fr a e ==> s 20 = L ==> s 23 = i + 1 ==> s 9 = b + i * 131072 ==> s 1 = c ==> returns f R W (Mach s z k (p + 116) h nf vf) P" { assumption }
    apply goal { apply desk_put { apply desk_put { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply]; assumption } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } }
  { assumption }
qed

theorem seg_own: !p d2 b n fr a e j g f R W s z k h nf vf P. crew_own f p ==> crew_take f d2 p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==>
  (!s z k nf vf. n <= j ==> desk s b n fr a e ==> s 20 = 0 ==> s 23 = g ==> returns f R W (Mach s z k (p + 160) h nf vf) P) ==>
  (!s z k nf vf. j < n ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> s 0 = j ==> s 1 = fr ==> s 30 = p + 148 ==> returns f R W (Mach s z k (p + 288) h nf vf) P) ==>
  returns f R W (Mach s z k (p + 128) h nf vf) P
proof
  intro; unfold_at h1 [crew_own_def]; have ct "crew_take f d2 p" { assumption }; unfold_at ct [crew_take_def]
  note di desk_is "s" "b" "n" "fr" "a" "e"; have di2 "s 19 = b /\ s 21 = n /\ s 22 = fr /\ s 31 = a" { apply di; assumption }; cases di2
  have r19 "s 19 = b" { assumption }; have r21 "s 21 = n" { assumption }; have r22 "s 22 = fr" { assumption }; have r31 "s 31 = a" { assumption }
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  note ha here_away; cases ha
  have r23 "s 23 = g" { assumption }; have r20 "s 20 = j" { assumption }
  apply do_compare "20" "21" "24" "p + 136" "p + 156" { assumption } { have k "p + 128 + 4 = p + 132" { arith }; rewrite [k]; assumption } { apply wadd_small >> arith } { apply wadd_small >> arith } { apply wadd_small >> arith }
  { intro; have c1 "j < n" { have x "s 20 < s 21" { assumption }; unfold_at x [r20, r21]; assumption }
    apply do_mov "0" "20" "j" "p + 140" { assumption } { apply wadd_small >> arith } { assumption }
    apply do_mov "1" "22" "fr" "p + 144" { assumption } { apply wadd_small >> arith } { simp [put_apply]; assumption }
    apply do_call "144" "p + 148" "p + 288" { assumption } { apply wadd_small >> arith } { apply wadd_small >> arith }
    have goal "!s z k nf vf. j < n ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> s 0 = j ==> s 1 = fr ==> s 30 = p + 148 ==> returns f R W (Mach s z k (p + 288) h nf vf) P" { assumption }
    apply goal { assumption } { apply desk_put { apply desk_put { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } }
  { intro; have c1 "n <= j" { have x "s 21 <= s 20" { assumption }; unfold_at x [r20, r21]; assumption }
    apply do_movz "20" "0" "p + 160" { assumption } { apply wadd_small >> arith }
    have goal "!s z k nf vf. n <= j ==> desk s b n fr a e ==> s 20 = 0 ==> s 23 = g ==> returns f R W (Mach s z k (p + 160) h nf vf) P" { assumption }
    apply goal { assumption } { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply] } { simp [put_apply]; assumption } }
qed

theorem seg_first: !p b n fr a e g f R W s z k h nf vf P. crew_own f p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 23 = g ==>
  (!s. desk s b n fr a e ==> s 20 = g ==> s 23 = g ==> returns f R W (Mach s z k (p + 128) h nf vf) P) ==>
  returns f R W (Mach s z k (p + 124) h nf vf) P
proof
  intro; unfold_at h1 [crew_own_def]; note ha here_away; cases ha
  apply do_mov "20" "23" "g" "p + 128" { assumption } { apply wadd_small >> arith } { assumption }
  apply h5 { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply] } { simp [put_apply]; assumption }
qed

theorem seg_ran: !p b n fr a e j g f R W s z k h nf vf P. crew_own f p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> j + 1 < WORD ==>
  (!s. desk s b n fr a e ==> s 20 = j + 1 ==> s 23 = g ==> returns f R W (Mach s z k (p + 128) h nf vf) P) ==>
  returns f R W (Mach s z k (p + 148) h nf vf) P
proof
  intro; unfold_at h1 [crew_own_def]; note ha here_away; cases ha; have r20 "s 20 = j" { assumption }
  apply do_addi "20" "20" "1" "j + 1" "p + 152" { assumption } { apply wadd_small >> arith } { rewrite [r20]; apply wadd_small >> arith }
  apply do_jump "18446744073709551592" "p + 128" { assumption } { have back "WADD (p + 128 + 24) 18446744073709551592 = p + 128 + 0" { apply pc_back { simp [WORD_def] } { arith } }; have ee "p + 128 + 24 = p + 152" { arith }; have zz "p + 128 + 0 = p + 128" { arith }; unfold_at back [ee, zz]; assumption }
  apply h7 { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply] } { simp [put_apply]; assumption }
qed

theorem seg_take: !p d2 b n fr a e L j g df f R W s z k h nf vf P. crew_take f d2 p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> b + L * 131072 <= WORD ==> g <= L ==>
  WADD (p + 172) d2 = df ==>
  (!s z k nf vf. g <= j ==> desk s b n fr a e ==> returns f R W (Mach s z k (p + 208) h nf vf) P) ==>
  (!s z k nf vf. j < g ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> s 0 = b + j * 131072 ==> s 30 = p + 176 ==> returns f R W (Mach s z k df h nf vf) P) ==>
  returns f R W (Mach s z k (p + 160) h nf vf) P
proof
  intro; unfold_at h1 [crew_take_def]
  note di desk_is "s" "b" "n" "fr" "a" "e"; have di2 "s 19 = b /\ s 21 = n /\ s 22 = fr /\ s 31 = a" { apply di; assumption }; cases di2
  have r19 "s 19 = b" { assumption }; have r21 "s 21 = n" { assumption }; have r22 "s 22 = fr" { assumption }; have r31 "s 31 = a" { assumption }
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  note ha here_away; cases ha
  have r23 "s 23 = g" { assumption }; have r20 "s 20 = j" { assumption }
  apply do_compare "20" "23" "44" "p + 168" "p + 208" { assumption } { have k "p + 160 + 4 = p + 164" { arith }; rewrite [k]; assumption } { apply wadd_small >> arith } { apply wadd_small >> arith } { apply wadd_small >> arith }
  { intro; have c1 "j < g" { have x "s 20 < s 23" { assumption }; unfold_at x [r20, r23]; assumption }
    apply do_shift "0" "19" "20" "b + j * 131072" "p + 172" { assumption } { arith } { arith } { arith } { apply wadd_small >> arith } { simp [r19, r20] } { arith }
    apply do_call "d2" "p + 176" "df" { assumption } { apply wadd_small >> arith } { assumption }
    apply h10 { assumption } { apply desk_put { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { simp [put_apply] } { simp [put_apply] } }
  { intro; have c1 "g <= j" { have x "s 23 <= s 20" { assumption }; unfold_at x [r20, r23]; assumption }
    apply h9 >> assumption }
qed

theorem seg_finished: !p d2 b n fr a e L j g c f R W s z k h nf vf P. crew_take f d2 p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> b + L * 131072 <= WORD ==> j < g ==> g <= L ==>
  able R (b + 256) 8 ==> load 8 h (b + 256) = c ==> c < WORD ==>
  (!s. desk s b n fr a e ==> s 20 = j + 1 ==> s 23 = g ==> s 1 = c ==> s 9 = b + j * 131072 + 128 ==> returns f R W (Mach s z k (p + 192) h nf vf) P) ==>
  returns f R W (Mach s z k (p + 176) h nf vf) P
proof
  intro; unfold_at h1 [crew_take_def]
  note di desk_is "s" "b" "n" "fr" "a" "e"; have di2 "s 19 = b /\ s 21 = n /\ s 22 = fr /\ s 31 = a" { apply di; assumption }; cases di2
  have r19 "s 19 = b" { assumption }; have r21 "s 21 = n" { assumption }; have r22 "s 22 = fr" { assumption }; have r31 "s 31 = a" { assumption }
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  note ha here_away; cases ha
  have r23 "s 23 = g" { assumption }; have r20 "s 20 = j" { assumption }
  apply do_load "1" "19" "256" "b + 256" "c" "p + 180" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [r19] } { arith } { apply able_all; assumption } { assumption } { assumption }
  apply do_shift "9" "19" "20" "b + j * 131072" "p + 184" { assumption } { arith } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r19, r20] } { arith }
  apply do_addi "9" "9" "128" "b + j * 131072 + 128" "p + 188" { assumption } { apply wadd_small >> arith } { simp [put_apply]; apply wadd_small >> arith }
  apply do_addi "20" "20" "1" "j + 1" "p + 192" { assumption } { apply wadd_small >> arith } { simp [put_apply, r20]; apply wadd_small >> arith }
  apply h12 { apply desk_put { apply desk_put { apply desk_put { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply] } { simp [put_apply]; assumption } { simp [put_apply] } { simp [put_apply] }
qed

theorem seg_miss: !p d2 w c f R W s z k h nf vf P. crew_take f d2 p ==> p + 288 < WORD ==> s 8 = w ==> s 1 = c ==> w < WORD ==> c < WORD ==> ~(w = c) ==>
  returns f R W (Mach (UPDATE s 8 (WSUB w c)) z k (p + 192) h nf vf) P ==> returns f R W (Mach s z k (p + 196) h nf vf) P
proof
  intro; unfold_at h1 [crew_take_def]; have lo "(WSUB w c = 0 <=> w = c) /\ WSUB w c < WORD" { apply zero_gap >> assumption }; cases lo
  have iff "WSUB w c = 0 <=> w = c" { assumption }; have nz "~(WSUB w c = 0)" { rewrite [iff]; assumption }
  apply do_sub "8" "8" "1" "WSUB w c" "p + 200" { assumption } { apply wadd_small >> arith } { rewrite [h3, h4] }
  apply do_cbnz "8" "18446744073709551608" "p + 204" "p + 192" { assumption } { arith } { simp [put_apply]; assumption } { apply wadd_small >> arith } { have back "WADD (p + 192 + 8) 18446744073709551608 = p + 192 + 0" { apply pc_back { simp [WORD_def] } { arith } }; have ee "p + 192 + 8 = p + 200" { arith }; have zz "p + 192 + 0 = p + 192" { arith }; unfold_at back [ee, zz]; assumption }
  { intro; have x "UPDATE s 8 (WSUB w c) 8 = 0" { assumption }; simp_at x [put_apply]; absurd } { intro; assumption }
qed

theorem seg_hit: !p d2 b n fr a e c f R W s z k h nf vf P. crew_take f d2 p ==> p + 288 < WORD ==> desk s b n fr a e ==> s 8 = c ==> s 1 = c ==> c < WORD ==>
  (!t. desk t b n fr a e ==> t 20 = s 20 ==> t 23 = s 23 ==> returns f R W (Mach t z k (p + 160) h nf vf) P) ==> returns f R W (Mach s z k (p + 196) h nf vf) P
proof
  intro; unfold_at h1 [crew_take_def]; have lo "(WSUB c c = 0 <=> c = c) /\ WSUB c c < WORD" { apply zero_gap >> assumption }; cases lo; note ha here_away; cases ha
  have ze "WSUB c c = 0" { have q "WSUB c c = 0 <=> c = c" { assumption }; rewrite [q] }
  apply do_sub "8" "8" "1" "0" "p + 200" { assumption } { apply wadd_small >> arith } { rewrite [h4, h5]; assumption }
  apply do_cbnz "8" "18446744073709551608" "p + 204" "p + 192" { assumption } { arith } { simp [put_apply, WORD_def] } { apply wadd_small >> arith } { have back "WADD (p + 192 + 8) 18446744073709551608 = p + 192 + 0" { apply pc_back { simp [WORD_def] } { arith } }; have ee "p + 192 + 8 = p + 200" { arith }; have zz "p + 192 + 0 = p + 192" { arith }; unfold_at back [ee, zz]; assumption }
  { intro; apply do_jump "18446744073709551572" "p + 160" { assumption } { have back "WADD (p + 160 + 44) 18446744073709551572 = p + 160 + 0" { apply pc_back { simp [WORD_def] } { arith } }; have ee "p + 160 + 44 = p + 204" { arith }; have zz "p + 160 + 0 = p + 160" { arith }; unfold_at back [ee, zz]; assumption }; apply h7 { apply desk_put { assumption } { arith } { arith } { arith } { arith } { assumption } } { simp [put_apply] } { simp [put_apply] } }
  { intro; have x "~(UPDATE s 8 0 8 = 0)" { assumption }; have y "UPDATE s 8 0 8 = 0" { simp [put_apply] }; absurd }
qed

define shelved m a (e:num -> num) =
  (load 8 m a = e 29 /\ load 8 m (a + 8) = e 30 /\ load 8 m (a + 16) = e 19 /\ load 8 m (a + 24) = e 20 /\ load 8 m (a + 32) = e 21 /\ load 8 m (a + 40) = e 22 /\
   load 8 m (a + 48) = e 23 /\ load 8 m (a + 56) = e 15);

theorem seg_close: !p b n fr a e f R W s z k h nf vf P. crew_close f p ==> p + 288 < WORD ==> desk s b n fr a e ==> MOD a 16 = 0 ==> a + 64 < WORD ==> able R a 64 ==> shelved h a e ==> small e ==>
  (!s. (!j. 15 <= j ==> ~scratch j ==> ~(j = 31) ==> s j = e j) ==> s 31 = a + 64 ==> returns f R W (Mach s z k (e 30) h nf vf) P) ==>
  returns f R W (Mach s z k (p + 208) h nf vf) P
proof
  intro; unfold_at h1 [crew_close_def]; have ds "desk s b n fr a e" { assumption }; unfold_at h7 [shelved_def]; unfold_at h8 [small_def]
  note di desk_is "s" "b" "n" "fr" "a" "e"; have di2 "s 19 = b /\ s 21 = n /\ s 22 = fr /\ s 31 = a" { apply di; assumption }; cases di2
  have r19 "s 19 = b" { assumption }; have r21 "s 21 = n" { assumption }; have r22 "s 22 = fr" { assumption }; have r31 "s 31 = a" { assumption }
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  note ha here_away; cases ha
  apply do_pair_load "19" "20" "16" "a + 16" "e 19" "e 20" "p + 212" { assumption } { arith } { arith } { apply wadd_small >> arith } { rewrite [r31] } { rewrite [r31]; assumption } { arith } { apply able_at "R" "a" "64" { assumption } { arith } { arith } } { assumption } { have q "a + 16 + 8 = a + 24" { arith }; rewrite [q]; assumption } { assumption } { assumption }
  apply do_pair_load "21" "22" "32" "a + 32" "e 21" "e 22" "p + 216" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r31] } { simp [put_apply, r31]; assumption } { arith } { apply able_at "R" "a" "64" { assumption } { arith } { arith } } { assumption } { have q "a + 32 + 8 = a + 40" { arith }; rewrite [q]; assumption } { assumption } { assumption }
  apply do_pair_load "23" "15" "48" "a + 48" "e 23" "e 15" "p + 220" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r31] } { simp [put_apply, r31]; assumption } { arith } { apply able_at "R" "a" "64" { assumption } { arith } { arith } } { assumption } { have q "a + 48 + 8 = a + 56" { arith }; rewrite [q]; assumption } { assumption } { assumption }
  apply do_pair_pop "29" "30" "64" "a" "a + 64" "e 29" "e 30" "p + 224" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r31] } { apply wadd_small >> arith } { assumption } { arith } { apply able_at "R" "a" "64" { assumption } { arith } { arith } } { assumption } { assumption } { assumption } { assumption }
  apply do_ret "e 30" { assumption } { simp [put_apply] }
  apply h9
  { intro; by_cases "j = 15" { have q "j = 15" { assumption }; rewrite [q]; simp [put_apply] } by_cases "j = 19" { have q "j = 19" { assumption }; rewrite [q]; simp [put_apply] } by_cases "j = 20" { have q "j = 20" { assumption }; rewrite [q]; simp [put_apply] }
    by_cases "j = 21" { have q "j = 21" { assumption }; rewrite [q]; simp [put_apply] } by_cases "j = 22" { have q "j = 22" { assumption }; rewrite [q]; simp [put_apply] } by_cases "j = 23" { have q "j = 23" { assumption }; rewrite [q]; simp [put_apply] }
    by_cases "j = 29" { have q "j = 29" { assumption }; rewrite [q]; simp [put_apply] } by_cases "j = 30" { have q "j = 30" { assumption }; rewrite [q]; simp [put_apply] }
    have n1 "~(j = 15)" { assumption }; have n2 "~(j = 19)" { assumption }; have n3 "~(j = 20)" { assumption }; have n4 "~(j = 21)" { assumption }; have n5 "~(j = 22)" { assumption }; have n6 "~(j = 23)" { assumption }
    have n7 "~(j = 29)" { assumption }; have n8 "~(j = 30)" { assumption }; have n9 "~(j = 31)" { assumption }
    simp [put_apply, n1, n2, n3, n4, n5, n6, n7, n8, n9]
    have aw "away j" { unfold [away_def]; conjs { arith } { assumption } { intro; arith } { assumption } { assumption } }
    unfold_at ds [desk_def]; have g "!j. away j ==> s j = e j" { assumption }; apply g; assumption }
  { simp [put_apply] }
qed

theorem kid_miss: !p w c f R W s z k h nf vf P. crew_kid f p ==> p + 288 < WORD ==> s 8 = w ==> s 0 = c ==> w < WORD ==> c < WORD ==> ~(w = c) ==>
  returns f R W (Mach (UPDATE s 8 (WSUB w c)) z k (p + 228) h nf vf) P ==> returns f R W (Mach s z k (p + 232) h nf vf) P
proof
  intro; unfold_at h1 [crew_kid_def]; have lo "(WSUB w c = 0 <=> w = c) /\ WSUB w c < WORD" { apply zero_gap >> assumption }; cases lo
  have iff "WSUB w c = 0 <=> w = c" { assumption }; have nz "~(WSUB w c = 0)" { rewrite [iff]; assumption }
  apply do_sub "8" "8" "0" "WSUB w c" "p + 236" { assumption } { apply wadd_small >> arith } { rewrite [h3, h4] }
  apply do_cbnz "8" "18446744073709551608" "p + 240" "p + 228" { assumption } { arith } { simp [put_apply]; assumption } { apply wadd_small >> arith } { have back "WADD (p + 228 + 8) 18446744073709551608 = p + 228 + 0" { apply pc_back { simp [WORD_def] } { arith } }; have ee "p + 228 + 8 = p + 236" { arith }; have zz "p + 228 + 0 = p + 228" { arith }; unfold_at back [ee, zz]; assumption }
  { intro; have x "UPDATE s 8 (WSUB w c) 8 = 0" { assumption }; simp_at x [put_apply]; absurd } { intro; assumption }
qed

theorem kid_open: !p c g o i fr back f R W s z k h nf vf P. crew_kid f p ==> p + 288 < WORD ==> s 8 = c ==> s 0 = c ==> c < WORD ==> s 1 = g ==> s 30 = back ==> s 31 = o + 32 ==> MOD o 16 = 0 ==> o + 32 < WORD ==>
  g + 528 <= WORD ==> able W o 32 ==> able R (g + 512) 16 ==>
  load 8 (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) back) (g + 512) = i ==> load 8 (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) back) (g + 520) = fr ==> i < WORD ==> fr < WORD ==>
  (!s. s 0 = i ==> s 1 = fr ==> s 31 = o ==> s 30 = p + 264 ==> returns f R W (Mach s z k (p + 288) (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) back) nf vf) P) ==>
  returns f R W (Mach s z k (p + 232) h nf vf) P
proof
  intro; unfold_at h1 [crew_kid_def]; have lo "(WSUB c c = 0 <=> c = c) /\ WSUB c c < WORD" { apply zero_gap >> assumption }; cases lo
  have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  have ze "WSUB c c = 0" { have q "WSUB c c = 0 <=> c = c" { assumption }; rewrite [q] }
  have r1 "s 1 = g" { assumption }; have r0 "s 0 = c" { assumption }; have r30 "s 30 = back" { assumption }; have r31 "s 31 = o + 32" { assumption }
  apply do_sub "8" "8" "0" "0" "p + 236" { assumption } { apply wadd_small >> arith } { rewrite [h3, h4]; assumption }
  apply do_cbnz "8" "18446744073709551608" "p + 240" "p + 228" { assumption } { arith } { simp [put_apply, WORD_def] } { apply wadd_small >> arith } { have back "WADD (p + 228 + 8) 18446744073709551608 = p + 228 + 0" { apply pc_back { simp [WORD_def] } { arith } }; have ee "p + 228 + 8 = p + 236" { arith }; have zz "p + 228 + 0 = p + 228" { arith }; unfold_at back [ee, zz]; assumption }
  { intro; apply do_subsp "32" "o" "p + 244" { assumption } { apply wadd_small >> arith } { simp [put_apply, r31]; have ov "o + 32 < 18446744073709551616" { arith }; unfold [WSUB_def, WORD_def]; diffs; arith }
    apply do_pair_store "0" "1" "0" "o" "c" "g" "p + 248" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply] } { simp [put_apply]; assumption } { arith } { apply able_at "W" "o" "32" { assumption } { arith } { arith } } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { assumption } { arith }
    apply do_keep "30" "16" "o + 16" "back" "p + 252" { assumption } { apply wadd_small >> arith } { simp [put_apply]; assumption } { simp [put_apply] } { arith } { apply able_at "W" "o" "32" { assumption } { arith } { arith } } { simp [put_apply]; assumption }
    apply do_load "0" "1" "512" "g + 512" "i" "p + 256" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r1] } { arith } { apply able_at "R" "g + 512" "16" { assumption } { arith } { arith } } { assumption } { assumption }
    apply do_load "1" "1" "520" "g + 520" "fr" "p + 260" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [put_apply, r1] } { arith } { apply able_at "R" "g + 512" "16" { assumption } { arith } { arith } } { assumption } { assumption }
    apply do_call "28" "p + 264" "p + 288" { assumption } { apply wadd_small >> arith } { apply wadd_small >> arith }
    have goal "!s. s 0 = i ==> s 1 = fr ==> s 31 = o ==> s 30 = p + 264 ==> returns f R W (Mach s z k (p + 288) (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) back) nf vf) P" { assumption }
    apply goal { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } { simp [put_apply] } }
  { intro; have x "~(UPDATE s 8 0 8 = 0)" { assumption }; have y "UPDATE s 8 0 8 = 0" { simp [put_apply] }; absurd }
qed

theorem kid_close: !p c g o back f R W s z k h nf vf P. crew_kid f p ==> p + 288 < WORD ==> s 31 = o ==> MOD o 16 = 0 ==> o + 32 < WORD ==> g + 528 <= WORD ==> c < WORD ==>
  able R o 32 ==> load 8 h o = c ==> load 8 h (o + 8) = g ==> load 8 h (o + 16) = back ==>
  (!s. s 0 = c ==> s 9 = g + 128 ==> s 30 = back ==> returns f R W (Mach s z k (p + 280) h nf vf) P) ==>
  returns f R W (Mach s z k (p + 264) h nf vf) P
proof
  intro; unfold_at h1 [crew_kid_def]; have wv "WORD = 18446744073709551616" { simp [WORD_def] }; have r31 "s 31 = o" { assumption }
  apply do_pair_load "0" "1" "0" "o" "c" "g" "p + 268" { assumption } { arith } { arith } { apply wadd_small >> arith } { simp [r31] } { simp [r31]; assumption } { arith } { apply able_at "R" "o" "32" { assumption } { arith } { arith } } { assumption } { assumption } { assumption } { arith }
  apply do_fetch "30" "16" "o + 16" "back" "p + 272" { assumption } { apply wadd_small >> arith } { simp [put_apply, r31]; assumption } { simp [put_apply, r31] } { arith } { apply able_at "R" "o" "32" { assumption } { arith } { arith } } { assumption }
  apply do_addsp "32" "o + 32" "p + 276" { assumption } { apply wadd_small >> arith } { simp [put_apply, r31]; apply wadd_small >> arith }
  apply do_addi "9" "1" "128" "g + 128" "p + 280" { assumption } { apply wadd_small >> arith } { simp [put_apply]; apply wadd_small >> arith }
  apply h12 { simp [put_apply] } { simp [put_apply] } { simp [put_apply] }
qed
