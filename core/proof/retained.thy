theorem equal_branch: !z c nf vf. aholds 0 z c nf vf = z
proof intro; simp [aholds_def] qed

theorem return_home: !dest f R W (r:num -> num) z c p h nf vf P.
  f p = Ret ==> r 30 = dest ==>
  returns f R W (Mach r z c dest h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Ret" { assumption }
  rewrite [go_def, h2]; assumption
qed

theorem stack_floor: !b k s. s = b + k * 16 ==> MOD s 16 = 0 ==> MOD b 16 = 0
proof
  intro; have top "s = k * 16 + b" { arith }
  have same "MOD (k * 16 + b) 16 = MOD b 16" { apply mod_shift; arith }
  arith
qed

theorem stack_access: !A (r:num -> num) b i room.
  r 31 = b ==> MOD b 16 = 0 ==> b + room < WORD ==> i + 16 <= room ==>
  permits A b room ==> aok A r 31 (b + i) 16 = T
proof
  intro; have open "!j. j < 16 ==> A (b + i + j)"
  { intro; have same "b + i + j = b + (i + j)" { arith }
    rewrite [same]; apply may_access "A" "b" "room" >> { assumption | arith } }
  have edge "b + i + 16 <= WORD" { arith }
  unfold [aok_def]; rewrite [h1]; simp >> { arith | { intro; apply open; arith } }
qed

theorem stack_save: !t u i b room x y next f R W (r:num -> num) z c p h nf vf P.
  f p = Ext (Ldp 2 0 t u 31 0 i) ==> WADD p 4 = next ==>
  r 31 = b ==> MOD b 16 = 0 ==> b + room < WORD ==> i + 16 <= room ==>
  permits W b room ==> (if t = 31 then 0 else r t) = x ==> (if u = 31 then 0 else r u) = y ==>
  x < WORD ==> y < WORD ==>
  returns f R W (Mach r z c next (store 8 (store 8 h (b + i) x) (b + (i + 8)) y) nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have good "aok W r 31 (b + i) 16 = T" { apply stack_access "W" "r" "b" "i" "room" >> assumption }
  have pos "WADD b i = b + i" { apply wadd_small >> arith }
  have other "b + i + 8 = b + (i + 8)" { arith }
  have first "aget 1 r t = x" { rewrite [aget_def, h8, h9]; simp [alim_def]; apply within_word; assumption }
  have second "aget 1 r u = y" { rewrite [aget_def, h8, h9]; simp [alim_def]; apply within_word; assumption }
  have yes "(0 = 0) = T" { simp }
  have no "(0 = 2) = F" { simp }
  have scale "(2 = 2) = T" { simp }
  apply enter "Ext (Ldp 2 0 t u 31 0 i)" { assumption }
  rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def, yes, no, scale, select_yes, select_no, h3, pos, good, other, first, second, h2]; assumption
qed

define stack_result (r:num -> num) t x = if t = 31 then r else UPDATE r t x;

theorem stack_restore: !t u i b room x y next f R W (r:num -> num) z c p h nf vf P.
  f p = Ext (Ldp 2 1 t u 31 0 i) ==> WADD p 4 = next ==>
  r 31 = b ==> MOD b 16 = 0 ==> b + room < WORD ==> i + 16 <= room ==>
  permits R b room ==>
  load 8 h (b + i) = x ==> load 8 h (b + (i + 8)) = y ==> x < WORD ==> y < WORD ==>
  returns f R W (Mach (stack_result (stack_result r t x) u y) z c next h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have good "aok R r 31 (b + i) 16 = T" { apply stack_access "R" "r" "b" "i" "room" >> assumption }
  have pos "WADD b i = b + i" { apply wadd_small >> arith }
  have other "b + i + 8 = b + (i + 8)" { arith }
  have first "MOD x WORD = x" { apply within_word; assumption }
  have second "MOD y WORD = y" { apply within_word; assumption }
  have limit "alim 1 = WORD" { simp [alim_def] }
  have yes "(0 = 0) = T" { simp }
  have no "(0 = 2) = F" { simp }
  have scale "(2 = 2) = T" { simp }
  have kind "(2 = 1) = F" { simp }
  have read "(1 = 0) = F" { simp }
  have plain "!a. aldv 1 8 a = a" { intro; simp [aldv_def] }
  unfold_at h12 [stack_result_def]
  apply enter "Ext (Ldp 2 1 t u 31 0 i)" { assumption }
  rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def, yes, no, scale, kind, read, select_yes, select_no, h3, pos, good, other, plain, h8, h9, aput_def, limit, first, second, stack_result_def, h2]; assumption
qed

theorem compare_register: !n m x y q f R W (r:num -> num) z c p h nf vf P.
  f p = Cmp n m ==> r n = x ==> r m = y ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (x = y) (y <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Cmp n m" { assumption }
  rewrite [go_def, h2, h3, h4]; apply h5
qed

theorem transfer_branch: !off target f R W r z c p h nf vf P.
  f p = Branch off ==> WADD p off = target ==>
  returns f R W (Mach r z c target h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Branch off" { assumption }
  rewrite [go_def, h2]; assumption
qed
