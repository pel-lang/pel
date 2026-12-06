theorem reach_go: !f R W r z c p h (P:mach -> bool).
  (?u. reaches f R W (go (f p) R W r z c p h) u /\ P u) ==> ?u. reaches f R W (Mach r z c p h) u /\ P u
proof
  intro
  exists "u"
  split
  { apply reaches_rule2; simp [step_def]; assumption }
  { assumption }
qed

theorem fwd_step: !f R W s r z c p h t.
  reaches f R W s (Mach r z c p h) ==> go (f p) R W r z c p h = t ==> reaches f R W s t
proof
  intro
  have e "go (f p) R W r z c p h = t" { assumption }
  apply reaches_trans "f" "R" "W" "s" "Mach r z c p h" { assumption }
  apply reaches_rule2
  simp [step_def, e]
  apply reaches_rule1
qed

theorem reach_from: !f R W s t (P:mach -> bool).
  reaches f R W s t ==> (?u. reaches f R W t u /\ P u) ==> ?u. reaches f R W s u /\ P u
proof
  intro
  exists "u"
  split
  { apply reaches_trans "f" "R" "W" "s" "t" >> assumption }
  { assumption }
qed

theorem reach_here: !f R W s (P:mach -> bool). P s ==> ?u. reaches f R W s u /\ P u
proof intro; exists "s"; split { apply reaches_rule1 } { assumption } qed

theorem mloop: !f R W (I:mach -> bool) (m:mach -> num) (P:mach -> bool).
  (!t. I t ==> ?u. reaches f R W t u /\ (P u \/ I u /\ m u < m t)) ==>
  !s. I s ==> ?u. reaches f R W s u /\ P u
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have st "!t. (I:mach -> bool) t ==> ?u. reaches f R W t u /\ ((P:mach -> bool) u \/ I u /\ (m:mach -> num) u < m t)" { assumption }
  apply measure_induct "m"
  intro1; intro1; intro1
  have ih "!y. (m:mach -> num) y < m x ==> (I:mach -> bool) y ==> ?u. reaches f R W y u /\ (P:mach -> bool) u" { assumption }
  obtain "?u. reaches f R W x u /\ ((P:mach -> bool) u \/ (I:mach -> bool) u /\ (m:mach -> num) u < m x)" { apply st; assumption }
  cases "(P:mach -> bool) u"
  { exists "u"; split >> assumption }
  { obtain "?v. reaches f R W u v /\ (P:mach -> bool) v" { apply ih >> { assumption | auto } }
    exists "v"; split
    { apply reaches_trans "f" "R" "W" "x" "u" >> assumption }
    { assumption } }
qed

primrec regs: (!r z c p h. regs (Mach r z c p h) = r);
primrec mheap: (!r z c p h. mheap (Mach r z c p h) = h);

primrec at: (!r z c p h (F:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool). at (Mach r z c p h) F <=> F r z c p h);

theorem mloop_at0: !(m:mach -> num) f R W (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool).
  (!t. at t A ==> ?u. reaches f R W t u /\ (at u B \/ at u A /\ m u < m t)) ==>
  !s. at s A ==> ?u. reaches f R W s u /\ at u B
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have st "!t. at t (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?u. reaches f R W t u /\ (at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) \/ at u A /\ (m:mach -> num) u < m t)" { assumption }
  apply measure_induct "m"
  intro1; intro1; intro1
  have ih "!y. (m:mach -> num) y < m x ==> at y (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?u. reaches f R W y u /\ at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool)" { assumption }
  obtain "?u. reaches f R W x u /\ (at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) \/ at u A /\ (m:mach -> num) u < m x)" { apply st; assumption }
  cases "at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool)"
  { exists "u"; split >> assumption }
  { obtain "?v. reaches f R W u v /\ at v (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool)" { apply ih >> { assumption | auto } }
    exists "v"; split
    { apply reaches_trans "f" "R" "W" "x" "u" >> assumption }
    { assumption } }
qed

theorem mloop_at: !(m:mach -> num) f R W (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) s.
  (!t. at t A ==> ?u. reaches f R W t u /\ (at u B \/ at u A /\ m u < m t)) ==> at s A ==>
  ?u. reaches f R W s u /\ at u B
proof
  intro
  have l "!s. at s (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?u. reaches f R W s u /\ at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool)" { apply mloop_at0 "m"; assumption }
  apply l; assumption
qed

theorem at_reach: !f R W s v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool). reaches f R W s v /\ at v G ==> ?k z1 c1 p1 h1. reaches f R W s (Mach k z1 c1 p1 h1) /\ G k z1 c1 p1 h1
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  have g "!v. reaches f R W s v /\ at v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?k z1 c1 p1 h1. reaches f R W s (Mach k z1 c1 p1 h1) /\ G k z1 c1 p1 h1"
    { apply mach_induct; simp [at_def]; intro; exists "x0" "x1" "x2" "x3" "x4"; split >> assumption }
  apply g
qed

theorem upd_low: !(k:num -> num) (r:num -> num) d v. d < 16 ==> (!y. 16 <= y ==> k y = r y) ==> !y. 16 <= y ==> UPDATE k d v y = r y
proof intro; have ne "~(y = d)" { intro; arith }; simp [update_same]; apply h2; assumption qed

theorem flag_not: !c. ((if c then 0 else 1) = 0) <=> c
proof intro; cases "c" { auto } { auto } qed

theorem flag_zero: !c. ((if c then 1 else 0) = 0) <=> ~c
proof intro; cases "c" { auto } { auto } qed

theorem flag_sum: !c d. (if c then 1 else 0) + (if d then 1 else 0) < WORD
proof intro; unfold [WORD_def]; cases "c" { cases "d" { auto } { auto } } { cases "d" { auto } { auto } } qed

theorem flag_and: !c d. ((if c then 1 else 0) + (if d then 1 else 0) = 2) <=> (c /\ d)
proof intro; cases "c" { cases "d" { auto } { auto } } { cases "d" { auto } { auto } } qed

theorem at_all: !(P:mach -> bool) (F:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool).
  (!k z c p h. F k z c p h ==> P (Mach k z c p h)) ==> !t. at t F ==> P t
proof intro1; intro1; intro1; apply mach_induct; simp [at_def]; assumption qed


theorem wsub_diff: !a b. b <= a ==> a < WORD ==> WSUB a b = DIFF a b
proof
  intro
  apply wsub_small
  { have d "a = b + DIFF a b" { apply diff_spec; assumption }; arith }
  { assumption }
qed

theorem wadd_plus: !a b. a + b < WORD ==> WADD a b = a + b
proof intro; apply wadd_small >> { arith | assumption } qed

theorem upd_prefix: !(F:num -> num) (h:num -> num) b n v.
  (!j. j < n ==> h (b + j) = F j) ==> v = F n ==> !j. j < n + 1 ==> UPDATE h (b + n) v (b + j) = F j
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  cases "j < n"
  { have ne "~(b + j = b + n)" { intro; arith }
    simp [update_same]; apply h1; assumption }
  { have e "j = n" { arith }
    rewrite [e, update_at]; assumption }
qed

theorem upd_frame: !(h1:num -> num) (h:num -> num) b n v.
  (!p. ~(b <= p /\ p < b + n) ==> h1 p = h p) ==> !p. ~(b <= p /\ p < b + (n + 1)) ==> UPDATE h1 (b + n) v p = h p
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have hh "~(b <= p /\ p < b + (n + 1))" { assumption }
  have ne "~(p = b + n)" { intro; have x "b <= p /\ p < b + (n + 1)" { split >> arith }; absurd }
  have no "~(b <= p /\ p < b + n)" { intro; have x "b <= p /\ p < b + (n + 1)" { split >> arith }; absurd }
  simp [update_same]; apply h1; assumption
qed

theorem diff_down: !a b. b < a ==> DIFF a (b + 1) < DIFF a b
proof
  intro
  have d3 "a = (b + 1) + DIFF a (b + 1)" { apply diff_spec; arith }
  have d4 "a = b + DIFF a b" { apply diff_spec; arith }
  arith
qed

theorem store_frame: !(P:num -> bool) (g:num -> num) (h:num -> num) a v.
  (!x. P x ==> h x = g x) /\ ~P a ==> !x. P x ==> UPDATE h a v x = g x
proof
  intro
  cases "x = (a:num)"
  { have e "x = (a:num)" { assumption }
    have px "(P:num -> bool) x" { assumption }
    unfold_at px [e]; absurd }
  { note e update_same "h" "a" "v" "x"
    have old "!x. (P:num -> bool) x ==> (h:num -> num) x = g x" { assumption }
    rewrite [e]; apply old; assumption }
qed

theorem store_read: !c m (X:num -> num) (h:num -> num) a v.
  (!i. i < m ==> h (c + i) = X i) /\ (!i. i < m ==> ~(c + i = a)) ==> !i. i < m ==> UPDATE h a v (c + i) = X i
proof
  intro
  have ne "~(c + i = (a:num))" { have d "!i. i < m ==> ~(c + i = (a:num))" { assumption }; apply d; assumption }
  note e update_same "h" "a" "v" "c + i"
  have old "!i. i < m ==> (h:num -> num) (c + i) = X i" { assumption }
  rewrite [e]; apply old; assumption
qed

theorem frame_read: !(h1:num -> num) (h:num -> num) b n c m (v:num -> num).
  (!p. ~(b <= p /\ p < b + n) ==> h1 p = h p) /\ (!i. i < m ==> h (c + i) = v i) /\
  (!i j. i < n ==> j < m ==> ~(b + i = c + j)) ==> !i. i < m ==> h1 (c + i) = v i
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have out "~(b <= c + i /\ c + i < b + n)"
    { intro
      have e "c + i = b + DIFF (c + i) b" { apply diff_spec; arith }
      have d "~(b + DIFF (c + i) b = c + i)" { apply h3; arith }
      have e2 "b + DIFF (c + i) b = c + i" { arith }
      absurd }
  have s "h1 (c + i) = h (c + i)" { apply h1; assumption }
  rewrite [s]; apply h2; assumption
qed

theorem upd_prefix0: !(F:num -> num) (h:num -> num) b n v.
  (!j. 0 <= j /\ j < n ==> h (b + j) = F j) ==> v = F n ==> !j. 0 <= j /\ j < n + 1 ==> UPDATE h (b + n) v (b + j) = F j
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  cases "j < n"
  { have ne "~(b + j = b + n)" { intro; arith }
    simp [update_same]; apply h1; split >> assumption }
  { have e "j = n" { arith }
    rewrite [e, update_at]; assumption }
qed

theorem upd_inside: !(h1:num -> num) (h:num -> num) b n a v.
  (!p. ~(b <= p /\ p < b + n) ==> h1 p = h p) ==> b <= a ==> a < b + n ==>
  !p. ~(b <= p /\ p < b + n) ==> UPDATE h1 a v p = h p
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have ne "~(p = a)" { intro; have x "b <= p /\ p < b + n" { split >> arith }; absurd }
  simp [update_same]; apply h1; assumption
qed

theorem upd_pred0: !(P:num -> num -> bool) (h:num -> num) b n v.
  (!j. 0 <= j /\ j < n ==> P j (h (b + j))) ==> P n v ==> !j. 0 <= j /\ j < n + 1 ==> P j (UPDATE h (b + n) v (b + j))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  cases "j < n"
  { have ne "~(b + j = b + n)" { intro; arith }
    simp [update_same]; apply h1; split >> assumption }
  { have e "j = n" { arith }
    rewrite [e, update_at]; assumption }
qed

theorem upd_any: !(C:num -> bool) (P:num -> num -> bool) (h:num -> num) b a v.
  (!j. j = a ==> P j v) ==> (!j. ~(j = a) ==> C j ==> P j (h (b + j))) ==>
  !j. C j ==> P j (UPDATE h (b + a) v (b + j))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  cases "j = a"
  { have e "b + j = b + a" { arith }
    rewrite [e, update_at]; apply h1; assumption }
  { have ne "~(b + j = b + a)" { intro; have x "j = a" { arith }; absurd }
    simp [update_same]; apply h2 >> assumption }
qed

theorem diff_cancel: !a b. DIFF (a + b) a = b
proof intro; apply arith_diff; arith qed

theorem diff_cancel2: !a b. DIFF (a + b) b = a
proof intro; apply arith_diff; arith qed

define dfunc body v =
  Cons (Subsp 96) (scode frame_regs 0 (Cons (Adr 29 (64 + size body))
    (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil)))))));

theorem dfunc_size: !body v. size (dfunc body v) = size body + 116
proof
  intro; unfold [dfunc_def]
  rewrite [size_def, size_scode, size_def, size_app, size_def, size_lcode, size_def, frame_lens]
  arith
qed

theorem align_down2: !s a. MOD a 16 = 0 /\ MOD (s + 96 + a) 16 = 0 ==> MOD s 16 = 0
proof
  intro
  have pos "0 < 16" { simp }
  note d div_mod "s + 96 + a" "16"
  note d2 div_mod "a" "16"
  have six "6 + DIV a 16 <= DIV (s + 96 + a) 16" { arith }
  note e diff_spec "DIV (s + 96 + a) 16" "6 + DIV a 16"
  apply arith_mod "s" "16" "DIFF (DIV (s + 96 + a) 16) (6 + DIV a 16)" "0" { arith } { simp }
qed

define afunc body v a =
  Cons (Subsp (96 + a)) (scode frame_regs 0 (Cons (Adr 29 (64 + size body))
    (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp (96 + a)) (Cons Ret Nil)))))));

theorem afunc_size: !body v a. size (afunc body v a) = size body + 116
proof
  intro; unfold [afunc_def]
  rewrite [size_def, size_scode, size_def, size_app, size_def, size_lcode, size_def, frame_lens]
  arith
qed

theorem func_frame: !f q n m body E v Z a.
  m = n + 96 + a /\ MOD a 16 = 0 /\ (!p. tame (f p)) /\ installed (afunc body v a) f q /\ q + size (afunc body v a) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m (\r. owned E (lens r) r) Z
proof
  intro; unfold [meets_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have own0 "!U V r h Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q ==> !q. owned E (lens r) r q ==> V q" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q" { assumption }
  have fn "fine r h" { assumption }
  have ow "!q. owned E (lens r) r q ==> ~(r 31 <= q + m /\ q < r 31)"
    { intro1; intro1
      have sw "safe W r m q'" { apply own0 "safe R r m" "safe W r m" "r" "h" "Q" >> assumption }
      unfold_at sw [safe_def]; assumption }
  have big "m = n + 96 + a" { assumption }
  have st "stack R W r m" { assumption }
  unfold_at st [stack_def]
  have al "MOD (r 31) 16 = 0" { assumption }
  have enough "m <= r 31" { assumption }
  have area "!q. r 31 <= q + m /\ q < r 31 ==> (R:num -> bool) q /\ (W:num -> bool) q" { assumption }
  have words "!y. r y < WORD" { unfold_at fn [fine_def]; assumption }
  note top words "31"
  have le96 "96 + a <= r 31" { arith }
  note df diff_spec "r 31" "96 + a"
  obtain "?sp. r 31 = sp + 96 + a" { exists "DIFF (r 31) (96 + a)"; arith }
  have spd "r 31 = sp + 96 + a" { assumption }
  have al2 "MOD sp 16 = 0" { apply align_down2 "sp" "a" { assumption } { have t "MOD (r 31) 16 = 0" { assumption }; unfold_at t [spd]; assumption } }
  have sub "WSUB (r 31) (96 + a) = sp" { apply wsub_small { arith } { assumption } }
  have total "size (afunc body v a) = size body + 116" { apply afunc_size }
  have code0 "installed (afunc body v a) f q" { assumption }
  unfold_at code0 [afunc_def, installed_def]
  have i1 "f q = Subsp (96 + a)" { assumption }
  have c1 "installed (scode frame_regs 0 (Cons (Adr 29 (64 + size body)) (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))))))) f (q + 4)" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  obtain "?u. u = UPDATE (r:num -> num) 31 sp" { exists "UPDATE (r:num -> num) 31 sp"; simp }
  have ud "u = UPDATE (r:num -> num) 31 sp" { assumption }
  have back "UPDATE (r:num -> num) 31 sp = u" { rewrite [ud] }
  have u31 "u 31 = sp" { rewrite [ud, update_at] }
  have uo "!y. ~(y = 31) ==> u y = (r:num -> num) y" { intro; rewrite [ud]; apply update_same; assumption }
  have uw "!y. (u:num -> num) y < WORD"
    { intro; cases "y = 31" { have e "y = 31" { assumption }; rewrite [e, u31]; arith } { note e uo "y"; rewrite [e]; apply words } }
  note fl frame_lens
  have cl "clen frame_regs = 48" { simp [frame_lens] }
  have sl "slen frame_regs = 96" { simp [frame_lens] }
  have n31 "~has frame_regs 31" { simp [frame_lens] }
  have s1 "reaches f R W (Mach u z c (q + 4) h) (Mach u z c (q + 4 + clen frame_regs) (pushed frame_regs 0 u h)) /\ installed (Cons (Adr 29 (64 + size body)) (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp (96 + a)) (Cons Ret Nil)))))) f (q + 4 + clen frame_regs)"
    { apply spill_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [u31]; assumption }
      { rewrite [u31, sl]; arith }
      { rewrite [u31, sl]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s1 [cl, installed_def, installed_app]
  have i2 "f (q + 4 + 48) = Adr 29 (64 + size body)" { assumption }
  have c2 "installed body f (q + 4 + 48 + 4)" { assumption }
  have i3 "f (q + 4 + 48 + 4 + size body) = Mov 0 v" { assumption }
  have c3 "installed (lcode frame_regs 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))) f (q + 4 + 48 + 4 + size body + 4)" { assumption }
  have w2 "WADD (q + 4 + 48) 4 = q + 4 + 48 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (q + 4 + 48) (64 + size body) = q + size (afunc body v a)" { apply wadd_small { arith } { assumption } }
  have enter "reaches f R W (Mach r z c q h) (Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h))"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, sub, back]
      apply reaches_trans "f" "R" "W" "Mach u z c (q + 4) h" "Mach u z c (q + 4 + 48) (pushed frame_regs 0 u h)" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, w3]
      apply reaches_rule1 }
  have r31 "UPDATE u 29 (q + size (afunc body v a)) 31 = sp"
    { have e "UPDATE u 29 (q + size (afunc body v a)) 31 = u 31" { apply update_same; simp }
      rewrite [e, u31] }
  have r27 "UPDATE u 29 (q + size (afunc body v a)) 29 = q + size (afunc body v a)" { rewrite [update_at] }
  have ro "!y. ~(y = 29) /\ ~(y = 31) ==> UPDATE u 29 (q + size (afunc body v a)) y = r y"
    { intro; note e update_same "u" "29" "q + size (afunc body v a)" "y"; note g uo "y"; rewrite [e, g] }
  have held "slots frame_regs 0 u (pushed frame_regs 0 u h) (u 31)" { apply slots_pushed; assumption }
  unfold_at held [u31]
  have slot0 "slots frame_regs 0 u (pushed frame_regs 0 u h) sp" { assumption }
  have out "!x. x < sp \/ sp + 96 <= x ==> pushed frame_regs 0 u h x = h x"
    { intro1; intro1
      have side "x < sp \/ sp + 96 <= x" { assumption }
      apply pushed_outside; rewrite [u31, sl]
      cases side { left; arith } { right; arith } }
  have fk "fine (UPDATE u 29 (q + size (afunc body v a))) (pushed frame_regs 0 u h)"
    { apply reach_fine "f" "R" "W" "r" "z" "c" "q" "h" "UPDATE u 29 (q + size (afunc body v a))" "z" "c" "q + 4 + 48 + 4" "pushed frame_regs 0 u h" >> assumption }
  have sk "stack R W (UPDATE u 29 (q + size (afunc body v a))) n"
    { unfold [stack_def, r31]; conjs
      { assumption }
      { arith }
      { intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; split >> assumption } }
  have fk2 "fine (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) (pushed frame_regs 0 (UPDATE r 31 sp) h)" { rewrite [back]; assumption }
  have sk2 "stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) n" { rewrite [back]; assumption }
  have endw "q + 4 + 48 + 4 + size body < WORD" { arith }
  have out2 "!x. x < sp \/ sp + 96 <= x ==> pushed frame_regs 0 (UPDATE r 31 sp) h x = h x" { rewrite [back]; assumption }
  have arr "!x. sp + 96 <= x /\ x < sp + 96 + a ==> (R:num -> bool) x /\ (W:num -> bool) x"
    { intro1; intro1
      have x1 "r 31 <= x + m" { arith }
      have x2 "x < r 31" { arith }
      use area "x"; split >> assumption }
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)" { assumption }
  obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)"
    { apply h7 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
  have qq "Q (k v) h1" { assumption }
  have rb "reaches f R W (Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1)" { rewrite [ud]; assumption }
  have ko "!y. outer y ==> k y = UPDATE u 29 (q + size (afunc body v a)) y" { rewrite [ud]; assumption }
  have mem "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 u h q" { rewrite [ud]; assumption }
  have k31 "k 31 = sp"
    { have e "k 31 = UPDATE u 29 (q + size (afunc body v a)) 31" { apply ko; simp [outer_sp] }
      rewrite [e, r31] }
  have slot1 "slots frame_regs 0 u h1 sp"
    { apply slots_same "frame_regs" "0" "u" "h1" "pushed frame_regs 0 u h" "sp" { assumption }
      { intro1; intro1; apply mem
        { intro; arith }
        { intro; note o ow "q'"
          have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
          absurd }
        { intro; arith } } }
  have v31 "UPDATE k 0 (k v) 31 = sp"
    { have e "UPDATE k 0 (k v) 31 = k 31" { apply update_same; simp }
      rewrite [e, k31] }
  have w4 "WADD (q + 4 + 48 + 4 + size body) 4 = q + 4 + 48 + 4 + size body + 4" { apply wadd_small { simp } { arith } }
  have s3 "reaches f R W (Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + 48 + 4 + size body + 4) h1) (Mach (popped frame_regs 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + 48 + 4 + size body + 4 + clen frame_regs) h1) /\ installed (Cons (Addsp (96 + a)) (Cons Ret Nil)) f (q + 4 + 48 + 4 + size body + 4 + clen frame_regs)"
    { apply reload_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [v31]; assumption }
      { assumption }
      { rewrite [v31, sl]; arith }
      { rewrite [v31, sl]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s3 [cl, installed_def]
  have i4 "f (q + 4 + 48 + 4 + size body + 4 + 48) = Addsp (96 + a)" { assumption }
  have i5 "f (q + 4 + 48 + 4 + size body + 4 + 48 + 4) = Ret" { assumption }
  have w5 "WADD (q + 4 + 48 + 4 + size body + 4 + 48) 4 = q + 4 + 48 + 4 + size body + 4 + 48 + 4" { apply wadd_small { simp } { arith } }
  have pop "!y. popped frame_regs 0 (UPDATE k 0 (k v)) h1 y = (if has frame_regs y then u y else UPDATE k 0 (k v) y)"
    { intro; apply popped_at { rewrite [v31]; assumption } { assumption } }
  have yes30 "has frame_regs 30 <=> T" { simp [frame_link] }
  have no31 "has frame_regs 31 <=> F" { simp [frame_lens] }
  have p31 "popped frame_regs 0 (UPDATE k 0 (k v)) h1 31 = sp" { rewrite [pop, no31, cond_false, v31] }
  have p30 "popped frame_regs 0 (UPDATE k 0 (k v)) h1 30 = r 30"
    { have e "u 30 = (r:num -> num) 30" { apply uo; simp }
      rewrite [pop, yes30, cond_true, e] }
  have w6 "WADD sp (96 + a) = r 31" { apply wadd_small { arith } { assumption } }
  have f30 "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = r 30"
    { have e "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = popped frame_regs 0 (UPDATE k 0 (k v)) h1 30" { apply update_same; simp }
      rewrite [e, p30] }
  exists "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31)" "z1" "w1" "h1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c q h" "Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" { assumption }
    apply reaches_trans "f" "R" "W" "Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" "Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i3, go_def, w4]
    apply reaches_trans "f" "R" "W" "Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + 48 + 4 + size body + 4) h1" "Mach (popped frame_regs 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + 48 + 4 + size body + 4 + 48) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i4, go_def, w5, p31, w6]
    apply reaches_rule2; rewrite [step_def, i5, go_def, f30]
    apply reaches_rule1 }
  { have e1 "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 0 = popped frame_regs 0 (UPDATE k 0 (k v)) h1 0" { apply update_same; simp }
    have no0 "has frame_regs 0 <=> F" { simp [frame_regs_def, has_def] }
    rewrite [e1, pop, no0, cond_false, update_at]; assumption }
  { unfold [abi_def]; intro1; intro1
    have range "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
    cases "y = 31"
    { have e "y = 31" { assumption }; rewrite [e, update_at] }
    { note e1 update_same "popped frame_regs 0 (UPDATE k 0 (k v)) h1" "31" "r 31" "y"
      rewrite [e1, pop]
      note ur uo "y"
      cases "has frame_regs y"
      { have yes "has frame_regs y <=> T" { split { intro; simp } { intro; assumption } }
        rewrite [yes, cond_true, ur] }
      { have no "has frame_regs y <=> F" { split { intro; absurd } { intro; absurd } }
        rewrite [no, cond_false]
        have n27 "~(y = 29)"
          { intro; have e "y = 29" { assumption }
            have hh "has frame_regs y" { apply frame_has >> arith }
            absurd }
        have nz "~(y = 0)" { intro; cases range >> arith }
        note e2 update_same "k" "0" "k v" "y"
        note e4 ro "y"
        have oo "outer y"
          { unfold [outer_def]
            cases "y < 19"
            { left; split { cases range >> arith } { assumption } }
            { right; cases "y < 30"
              { have hh "has frame_regs y" { apply frame_has >> arith }
                absurd }
              { right
                cases "y < 31"
                { have e "y = 30" { arith }
                  have hh "has frame_regs y" { rewrite [e]; apply frame_link }
                  absurd }
                { cases range { left; split >> arith } { right; assumption } } } } }
        note e3 ko "y"
        rewrite [e2, e3, e4] } } }
  { intro1; intro1
    have far "~(r 31 <= p + m /\ p < r 31)" { assumption }
    have e1 "h1 p = pushed frame_regs 0 u h p"
      { apply mem
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd }
        { assumption }
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd } }
    have e2 "pushed frame_regs 0 u h p = h p"
      { apply out; cases "p < sp"
        { left; assumption }
        { right; cases "sp + 96 <= p"
          { assumption }
          { have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
            absurd } } }
    rewrite [e1, e2] }
qed

theorem dfunc_same: !body v. dfunc body v = afunc body v 0
proof
  intro; unfold [dfunc_def, afunc_def]
  have e "96 + 0 = 96" { arith }
  rewrite [e]
qed

theorem func_direct: !f q n m body E v Z.
  m = n + 96 /\ (!p. tame (f p)) /\ installed (dfunc body v) f q /\ q + size (dfunc body v) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m (\r. owned E (lens r) r) Z
proof
  intro
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)" { assumption }
  have ins "installed (dfunc body v) f q" { assumption }
  have sz "q + size (dfunc body v) < WORD" { assumption }
  unfold_at ob [dfunc_same]; unfold_at ins [dfunc_same]; unfold_at sz [dfunc_same]
  apply func_frame "f" "q" "n" "m" "body" "E" "v" "Z" "0"
  { arith }
  { simp }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro
    have s0 "r 31 = sp + 96" { arith }
    obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v 0))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)"
      { apply h7 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
    exists "k" "z1" "w1" "h1"; conjs
    { assumption }
    { assumption }
    { assumption }
    { intro; have mm "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q" { assumption }
      apply mm >> assumption } }
qed

theorem call_through: !f R W n M Z A d r z c p h (Q:(num -> num) -> num -> (num -> num) -> bool) (P:mach -> bool).
  installed (call_code A d) f p /\ p + 124 < WORD /\ d < 10 /\
  (!p. tame (f p)) /\ fine r h /\ stack R W r n /\ meets f (r 29) n M Z /\
  (!j. j < 8 ==> A j < 10) /\
  (!g. (!j. j < 8 ==> g j = r (A j)) ==> Z (safe R r n) (safe W r n) g h (Q g)) /\
  (!k z1 c1 h1 g. Q g (k d) h1 /\ (!y. y < 10 /\ ~(y = d) ==> k y = r y) /\ (!j. j < 8 ==> g j = r (A j)) /\ moves_on n (M g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 ==>
     ?u. reaches f R W (Mach k z1 c1 (p + 124) h1) u /\ P u) ==>
  ?u. reaches f R W (Mach r z c p h) u /\ P u
proof
  intro
  have nx "!k z1 c1 h1 g. Q g (k d) h1 /\ (!y. y < 10 /\ ~(y = d) ==> k y = r y) /\ (!j. j < 8 ==> g j = r (A j)) /\ moves_on n (M g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 ==> ?u. reaches f R W (Mach k z1 c1 (p + 124) h1) u /\ (P:mach -> bool) u" { assumption }
  obtain "?k z1 c1 h1 g. reaches f R W (Mach r z c p h) (Mach k z1 c1 (p + 124) h1) /\ Q g (k d) h1 /\ (!y. y < 10 /\ ~(y = d) ==> k y = r y) /\ (!j. j < 8 ==> g j = r (A j)) /\ moves_on n (M g) r h k h1"
    { apply call_run "f" "R" "W" "n" "M" "Z" "A" "d" "r" "z" "c" "p" "h" "Q" >> assumption }
  have mo "moves_on n (M g) r h k h1" { assumption }
  unfold_at mo [moves_on_def]
  have ko "!y. outer y ==> k y = r y" { assumption }
  have k29 "k 29 = r 29" { apply ko; simp [outer_sp] }
  have k31 "k 31 = r 31" { apply ko; simp [outer_sp] }
  have fk "fine k h1" { apply reach_fine "f" "R" "W" "r" "z" "c" "p" "h" "k" "z1" "c1" "p + 124" "h1" >> assumption }
  have sk "stack R W k n" { have st "stack R W r n" { assumption }; unfold_at st [stack_def]; unfold [stack_def, k31]; conjs >> assumption }
  have mo2 "moves_on n (M g) r h k h1" { unfold [moves_on_def]; split >> assumption }
  obtain "?u. reaches f R W (Mach k z1 c1 (p + 124) h1) u /\ (P:mach -> bool) u" { apply nx "k" "z1" "c1" "h1" "g" >> assumption }
  exists "u"; split { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach k z1 c1 (p + 124) h1" >> assumption } { assumption }
qed

theorem owned_only: !E (l:num -> num) (b:num -> num) q u. owned E l b q /\ (!y. E y = Unique ==> y = u) ==> ?i. i < l u /\ q = b u + i
proof
  intro
  have ow "owned E (l:num -> num) (b:num -> num) q" { assumption }
  unfold_at ow [owned_def]
  have eu "u = x" { have t "x = u" { apply h2; assumption }; rewrite [t] }
  exists "i"; rewrite [eu]; split >> assumption
qed

theorem pick_first: !(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) Y U V g h Q.
  g 7 = 0 /\ Z U V g h Q ==> pick Z Y U V g h Q
proof intro; unfold [pick_def]; left; split >> assumption qed

theorem pick_next: !(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) Y U V g h Q c.
  g 7 = c + 1 /\ Y U V (UPDATE g 7 c) h Q ==> pick Z Y U V g h Q
proof
  intro; unfold [pick_def]; right
  have e "(g:num -> num) 7 = c + 1" { assumption }
  have d "DIFF (g 7) 1 = c" { rewrite [e, diff_cancel2] }
  split { rewrite [e]; arith } { rewrite [d]; assumption }
qed

theorem stack_same: !b R W r n. stack R W b n /\ r 31 = b 31 ==> stack R W r n
proof
  intro
  have sb "stack R W b n" { assumption }
  have e "r 31 = b 31" { assumption }
  unfold_at sb [stack_def]
  unfold [stack_def, e]
  conjs >> assumption
qed

theorem pick_at: !c (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) Y U V g h Q.
  g 7 = c + 1 /\ Y U V (UPDATE g 7 c) h Q ==> pick Z Y U V g h Q
proof intro; apply pick_next "Z" "Y" "U" "V" "g" "h" "Q" "c" >> assumption qed

theorem outer_trans: !(b:num -> num) (a:num -> num) c. (!y. outer y ==> a y = b y) /\ (!y. outer y ==> b y = c y) ==> !y. outer y ==> a y = c y
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  have e1 "(a:num -> num) y = b y" { apply h1; assumption }
  have e2 "(b:num -> num) y = c y" { apply h2; assumption }
  rewrite [e1, e2]
qed

theorem outer_upd: !(b:num -> num) r i v. (!y. outer y ==> r y = b y) /\ ~outer i ==> !y. outer y ==> UPDATE r i v y = b y
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have ne "~(y = i)" { intro; have e "y = i" { assumption }; have ei "i = y" { rewrite [e] }; have o "outer i" { rewrite [ei]; assumption }; absurd }
  have e1 "UPDATE r i v y = (r:num -> num) y" { apply update_same; assumption }
  have e2 "(r:num -> num) y = b y" { apply h1; assumption }
  rewrite [e1, e2]
qed

theorem outer_refl: !(b:num -> num). !y. outer y ==> b y = b y
proof intro; simp qed

theorem disj_range: !b l u m. (!i j. i < m ==> j < l ==> ~(u + i = b + j)) ==> !j. j < l ==> ~(u <= b + j /\ b + j < u + m)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have e0 "b + j = u + DIFF (b + j) u" { apply diff_spec; assumption }
  have lt "DIFF (b + j) u < m" { arith }
  have no "~(u + DIFF (b + j) u = b + j)" { apply h1 >> assumption }
  have yes "u + DIFF (b + j) u = b + j" { arith }
  absurd
qed

theorem range_out: !b l lo hi x. (!j. j < l ==> ~(lo <= b + j /\ b + j < hi)) /\ lo <= x /\ x < hi ==> ~(b <= x /\ x < b + l)
proof
  intro1; intro1; intro1; intro1; intro1; intro; intro
  have e0 "x = b + DIFF x b" { apply diff_spec; assumption }
  have lt "DIFF x b < l" { arith }
  have dj "!j. j < l ==> ~(lo <= b + j /\ b + j < hi)" { assumption }
  use dj "DIFF x b"
  have yes "lo <= b + DIFF x b /\ b + DIFF x b < hi" { split >> arith }
  absurd
qed

theorem upd_out: !(C:num -> bool) (P:num -> num -> bool) (h:num -> num) b a v.
  (!j. C j ==> ~(j = a)) ==> (!j. C j ==> P j (h (b + j))) ==>
  !j. C j ==> P j (UPDATE h (b + a) v (b + j))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have ne "~(j = a)" { apply h1; assumption }
  have ne2 "~(b + j = b + a)" { intro; have e "j = a" { arith }; absurd }
  have e "UPDATE h (b + a) v (b + j) = (h:num -> num) (b + j)" { apply update_same; assumption }
  rewrite [e]; apply h2; assumption
qed

theorem diff_diff: !a b c. b + c <= a ==> DIFF (DIFF a b) c = DIFF a (b + c)
proof
  intro
  have e1 "a = b + DIFF a b" { apply diff_spec; arith }
  have e2 "DIFF a b = c + DIFF (DIFF a b) c" { apply diff_spec; arith }
  have e3 "a = (b + c) + DIFF a (b + c)" { apply diff_spec; arith }
  arith
qed

theorem upd_far: !(C:num -> bool) (P:num -> num -> bool) (h:num -> num) a v b.
  (!j. C j ==> ~(b + j = a)) ==> (!j. C j ==> P j (h (b + j))) ==>
  !j. C j ==> P j (UPDATE h a v (b + j))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have ne "~(b + j = a)" { apply h1; assumption }
  simp [update_same]; apply h2; assumption
qed

theorem all_next0: !(P:num -> bool) n. (!j. 0 <= j /\ j < n ==> P j) ==> P n ==> !j. 0 <= j /\ j < n + 1 ==> P j
proof
  intro1; intro1; intro1; intro1; intro
  cases "j < n"
  { apply h1; conjs >> { assumption } }
  { have e "j = n" { arith }; rewrite [e]; assumption }
qed

theorem done_lt0: !c b. ~(c = 1) ==> 0 < (if c = 1 then 0 else b + 1)
proof
  intro
  simp [h1]
  arith
qed

theorem done_lt1: !c a b. ~(c = 1) ==> a < b ==> a + 1 < (if c = 1 then 0 else b + 1)
proof
  intro
  simp [h1]
  arith
qed

theorem room_pos: !n. 0 < room n
proof
  apply num_induct
  { rewrite [room_def]; arith }
  { intro; rewrite [room_def]; arith }
qed

theorem load_store_mod: !n h a v. load n (store n h a v) a = MOD v (room n)
proof
  apply num_induct
  { intro; rewrite [load_def, room_def]
    have pos "0 < 1" { arith }
    note d div_mod "v" "1"
    arith }
  { intro; rewrite [load_def, store_def, room_def]
    have pos "0 < 256" { simp }
    note d div_mod "v" "256"
    have rp "0 < room n" { apply room_pos }
    note d2 div_mod "DIV v 256" "room n"
    note rest h1 "UPDATE h a (MOD v 256)" "a + 1" "DIV v 256"
    have first "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = MOD v 256"
      { have o "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = UPDATE h a (MOD v 256) a"
          { apply store_outside; left; arith }
        rewrite [o, update_at] }
    rewrite [first, rest]
    have c1 "DIV (DIV v 256) (room n) * (256 * room n) = (256 * room n) * DIV (DIV v 256) (room n)" { apply arith_mult_comm }
    have c2 "256 * (room n * DIV (DIV v 256) (room n)) = (256 * room n) * DIV (DIV v 256) (room n)" { apply arith_mult_assoc }
    have e "DIV (DIV v 256) (room n) * (256 * room n) = 256 * (room n * DIV (DIV v 256) (room n))" { rewrite [c1, c2] }
    have m "MOD v (256 * room n) = MOD v 256 + 256 * MOD (DIV v 256) (room n)"
      { apply arith_mod "v" "256 * room n" "DIV (DIV v 256) (room n)" "MOD v 256 + 256 * MOD (DIV v 256) (room n)"
        { rewrite [e]; arith }
        { arith } }
    rewrite [m] }
qed

define word_fit v = MOD v WORD;

define word_part (h:num -> num) a v p = store 8 h a v p;

theorem word_fit_small: !v. v < WORD ==> word_fit v = v
proof intro; unfold [word_fit_def]; apply arith_mod "v" "WORD" "0" "v" { arith } { assumption } qed

theorem storeq_same: !h b k v. load 8 (store 8 h (b + 8 * k) v) (b + 8 * k) = word_fit v
proof intro; rewrite [load_store_mod, room_word, word_fit_def] qed

theorem storeq_other: !h b k v j. ~(j = k) ==> load 8 (store 8 h (b + 8 * k) v) (b + 8 * j) = load 8 h (b + 8 * j)
proof
  intro
  apply load_same; intro
  apply store_outside
  cases "j < k"
  { left; have g "j + 1 <= k" { arith }; arith }
  { right; cases "k < j"
    { have g "k + 1 <= j" { arith }; arith }
    { have e "j = (k:num)" { arith }; absurd } }
qed

theorem storeq_read: !h b k v j.
  load 8 (store 8 h (b + 8 * k) v) (b + 8 * j) = (if j = k then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  cases "j = (k:num)"
  { have e "j = (k:num)" { assumption }; rewrite [e]; simp; apply storeq_same }
  { have ne "~(j = (k:num))" { assumption }; simp [ne]; apply storeq_other; assumption }
qed

theorem storeq_at: !h a v p. store 8 h a v p = (if a <= p /\ p < a + 8 then word_part h a v p else h p)
proof
  intro
  cases "a <= p /\ p < a + 8"
  { have lo "a <= p" { assumption }; have hi "p < a + 8" { assumption }; simp [lo, hi, word_part_def] }
  { have c "~(a <= p /\ p < a + 8)" { assumption }
    have e "store 8 h a v p = h p"
      { apply store_outside
        cases "p < a" { left; assumption } { right; cases "p < a + 8" { have both "a <= p /\ p < a + 8" { split { arith } { assumption } }; absurd } { arith } } }
    simp [c, e] }
qed

theorem storeq_frame: !h b n k v p. k < n /\ ~(b <= p /\ p < b + 8 * n) ==> store 8 h (b + 8 * k) v p = h p
proof
  intro
  apply store_outside
  cases "p < b" { left; arith } { right; have g "k + 1 <= n" { arith }
    cases "p < b + 8 * n"
    { have in "b <= p /\ p < b + 8 * n" { split { arith } { assumption } }; absurd }
    { arith } }
qed

theorem loadq_word: !r h a. fine r h ==> load 8 h a < WORD
proof
  intro
  have f "fine r h" { assumption }
  unfold_at f [fine_def]
  have lb "load 8 h a < room 8" { apply load_less; assumption }
  simp_at lb [room_word]; assumption
qed

theorem storeq_hit: !h a v. v < WORD ==> load 8 (store 8 h a v) a = v
proof
  intro; rewrite [load_store_mod, room_word]; apply arith_mod "v" "WORD" "0" "v" { arith } { assumption }
qed

theorem storeq_k0: !h b v j. load 8 (store 8 h (b) v) (b + 8 * j) = (if j = 0 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 0) v) (b + 8 * j) = (if j = 0 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k1: !h b v j. load 8 (store 8 h (b + 8) v) (b + 8 * j) = (if j = 1 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 1) v) (b + 8 * j) = (if j = 1 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k2: !h b v j. load 8 (store 8 h (b + 16) v) (b + 8 * j) = (if j = 2 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 2) v) (b + 8 * j) = (if j = 2 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k3: !h b v j. load 8 (store 8 h (b + 24) v) (b + 8 * j) = (if j = 3 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 3) v) (b + 8 * j) = (if j = 3 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k4: !h b v j. load 8 (store 8 h (b + 32) v) (b + 8 * j) = (if j = 4 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 4) v) (b + 8 * j) = (if j = 4 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k5: !h b v j. load 8 (store 8 h (b + 40) v) (b + 8 * j) = (if j = 5 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 5) v) (b + 8 * j) = (if j = 5 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k6: !h b v j. load 8 (store 8 h (b + 48) v) (b + 8 * j) = (if j = 6 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 6) v) (b + 8 * j) = (if j = 6 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k7: !h b v j. load 8 (store 8 h (b + 56) v) (b + 8 * j) = (if j = 7 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 7) v) (b + 8 * j) = (if j = 7 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k8: !h b v j. load 8 (store 8 h (b + 64) v) (b + 8 * j) = (if j = 8 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 8) v) (b + 8 * j) = (if j = 8 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k9: !h b v j. load 8 (store 8 h (b + 72) v) (b + 8 * j) = (if j = 9 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 9) v) (b + 8 * j) = (if j = 9 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k10: !h b v j. load 8 (store 8 h (b + 80) v) (b + 8 * j) = (if j = 10 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 10) v) (b + 8 * j) = (if j = 10 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k11: !h b v j. load 8 (store 8 h (b + 88) v) (b + 8 * j) = (if j = 11 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 11) v) (b + 8 * j) = (if j = 11 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k12: !h b v j. load 8 (store 8 h (b + 96) v) (b + 8 * j) = (if j = 12 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 12) v) (b + 8 * j) = (if j = 12 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k13: !h b v j. load 8 (store 8 h (b + 104) v) (b + 8 * j) = (if j = 13 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 13) v) (b + 8 * j) = (if j = 13 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k14: !h b v j. load 8 (store 8 h (b + 112) v) (b + 8 * j) = (if j = 14 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 14) v) (b + 8 * j) = (if j = 14 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_k15: !h b v j. load 8 (store 8 h (b + 120) v) (b + 8 * j) = (if j = 15 then word_fit v else load 8 h (b + 8 * j))
proof
  intro
  have e "load 8 (store 8 h (b + 8 * 15) v) (b + 8 * j) = (if j = 15 then word_fit v else load 8 h (b + 8 * j))" { apply storeq_read }
  simp_at e []
  assumption
qed

theorem storeq_miss: !h a v b k j. a = b + 8 * k /\ ~(j = k) ==> load 8 (store 8 h a v) (b + 8 * j) = load 8 h (b + 8 * j)
proof
  intro; rewrite [h1]; apply storeq_other; assumption
qed

theorem storeq_away: !h a v p. p + 8 <= a \/ a + 8 <= p ==> load 8 (store 8 h a v) p = load 8 h p
proof
  intro; apply load_same; intro; apply store_outside
  cases h1 { left; arith } { right; arith }
qed

theorem loadq_skip: !(h:num -> num) a v p. ~(p <= a /\ a < p + 8) ==> load 8 (UPDATE h a v) p = load 8 h p
proof
  intro; apply load_same; intro; apply update_same; intro
  have both "p <= a /\ a < p + 8" { split >> arith }
  absurd
qed

theorem storeq_keep: !(P:num -> bool) (g:num -> num) (h:num -> num) a v.
  (!x. P x ==> h x = g x) /\ (!j. j < 8 ==> ~P (a + j)) ==> !x. P x ==> store 8 h a v x = g x
proof
  intro
  have hg "!x. P x ==> (h:num -> num) x = g x" { assumption }
  have np "!j. j < 8 ==> ~(P:num -> bool) (a + j)" { assumption }
  have e "store 8 h a v x = h x"
    { apply store_outside
      cases "x < a" { left; assumption }
        { right; cases "x < a + 8"
          { have e0 "x = a + DIFF x a" { apply diff_spec; arith }
            have lt "DIFF x a < 8" { arith }
            have no "~(P:num -> bool) (a + DIFF x a)" { apply np; assumption }
            have yes "(P:num -> bool) (a + DIFF x a)" { have e1 "a + DIFF x a = x" { arith }; rewrite [e1]; assumption }
            absurd }
          { arith } } }
  rewrite [e]; apply hg; assumption
qed

theorem outside_area: !lo hi a q. ~(lo <= q /\ q < hi) /\ lo <= a /\ a + 8 <= hi ==> q < a \/ a + 8 <= q
proof
  intro
  cases "q < lo" { left; arith }
    { right; cases "q < hi" { have both "lo <= q /\ q < hi" { split >> arith }; absurd } { arith } }
qed

theorem interval_apart: !b m lo hi. (!p. b <= p /\ p < b + m ==> ~(lo <= p /\ p < hi)) /\ lo < hi ==> m = 0 \/ b + m <= lo \/ hi <= b
proof
  intro
  have dj "!p. b <= p /\ p < b + m ==> ~(lo <= p /\ p < hi)" { assumption }
  cases "0 < m"
    { right
      cases "hi <= b" { right; assumption }
        { left
          cases "b + m <= lo" { assumption }
            { cases "b < lo"
              { have a1 "b <= lo" { arith }
                have a2 "lo < b + m" { arith }
                use dj "lo"
                have yes "lo <= lo /\ lo < hi" { split >> arith }
                absurd }
              { have a1 "b <= b" { arith }
                have a2 "b < b + m" { arith }
                use dj "b"
                have yes "lo <= b /\ b < hi" { split >> arith }
                absurd } } } }
    { left; arith }
qed

theorem loadq_skip_fn: !(h:num -> num) a v p. ~(p <= a /\ a < p + 8) ==> load 8 (\y. if y = a then v else h y) p = load 8 h p
proof
  intro
  have e "(\y. if y = a then v else h y) = UPDATE h a v" { unfold [UPDATE_def]; simp }
  rewrite [e]; apply loadq_skip; assumption
qed

theorem byte_small: !r h a. fine r h ==> h a < 256
proof
  intro; unfold_at h1 [fine_def]
  have b "!q. h q < 256" { assumption }
  apply b
qed

theorem byte_word: !r h a. fine r h ==> h a < WORD
proof
  intro
  have b "h a < 256" { apply byte_small "r"; assumption }
  unfold [WORD_def]; arith
qed

theorem div_word: !a b. 0 < b ==> a < WORD ==> DIV a b < WORD
proof
  intro
  have le "DIV a b <= a" { apply div_le; assumption }
  arith
qed

theorem pair_apart: !a m b n. (!i j. i < m ==> j < n ==> ~(a + i = b + j)) ==> m = 0 \/ n = 0 \/ a + m <= b \/ b + n <= a
proof
  intro
  have d "!i j. i < m ==> j < n ==> ~(a + i = b + j)" { assumption }
  cases "0 < m"
    { right
      cases "0 < n"
        { right
          cases "a + m <= b" { left; assumption }
            { right
              cases "b + n <= a" { assumption }
                { cases "a <= b"
                  { obtain "?k. b = a + k" { exists "DIFF b a"; diffs; arith }
                    have k1 "k < m" { arith }
                    have k2 "0 < n" { assumption }
                    use d "k" "0"
                    have yes "a + k = b + 0" { arith }
                    absurd }
                  { obtain "?k. a = b + k" { exists "DIFF a b"; diffs; arith }
                    have k1 "0 < m" { assumption }
                    have k2 "k < n" { arith }
                    use d "0" "k"
                    have yes "a + 0 = b + k" { arith }
                    absurd } } } }
        { left; arith } }
    { left; arith }
qed

theorem wide_apart: !a n b m i j. (n = 0 \/ m = 0 \/ a + n <= b \/ b + m <= a) ==> 8 * i + 8 <= m ==> b + 8 * i <= j ==> j < b + 8 * i + 8 ==> ~(a <= j /\ j < a + n)
proof
  intro
  have s "n = 0 \/ m = 0 \/ a + n <= b \/ b + m <= a" { assumption }
  cases s { arith } { arith } { arith } { arith }
qed

theorem func_frame_any: !f q n m body (M:(num -> num) -> num -> bool) v Z a.
  m = n + 96 + a /\ MOD a 16 = 0 /\ (!p. tame (f p)) /\ installed (afunc body v a) f q /\ q + size (afunc body v a) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. M r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m M Z
proof
  intro; unfold [meets_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have own0 "!U V r h Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q ==> !q. M r q ==> V q" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q" { assumption }
  have fn "fine r h" { assumption }
  have ow "!q. M r q ==> ~(r 31 <= q + m /\ q < r 31)"
    { intro1; intro1
      have sw "safe W r m q'" { apply own0 "safe R r m" "safe W r m" "r" "h" "Q" >> assumption }
      unfold_at sw [safe_def]; assumption }
  have big "m = n + 96 + a" { assumption }
  have st "stack R W r m" { assumption }
  unfold_at st [stack_def]
  have al "MOD (r 31) 16 = 0" { assumption }
  have enough "m <= r 31" { assumption }
  have area "!q. r 31 <= q + m /\ q < r 31 ==> (R:num -> bool) q /\ (W:num -> bool) q" { assumption }
  have words "!y. r y < WORD" { unfold_at fn [fine_def]; assumption }
  note top words "31"
  have le96 "96 + a <= r 31" { arith }
  note df diff_spec "r 31" "96 + a"
  obtain "?sp. r 31 = sp + 96 + a" { exists "DIFF (r 31) (96 + a)"; arith }
  have spd "r 31 = sp + 96 + a" { assumption }
  have al2 "MOD sp 16 = 0" { apply align_down2 "sp" "a" { assumption } { have t "MOD (r 31) 16 = 0" { assumption }; unfold_at t [spd]; assumption } }
  have sub "WSUB (r 31) (96 + a) = sp" { apply wsub_small { arith } { assumption } }
  have total "size (afunc body v a) = size body + 116" { apply afunc_size }
  have code0 "installed (afunc body v a) f q" { assumption }
  unfold_at code0 [afunc_def, installed_def]
  have i1 "f q = Subsp (96 + a)" { assumption }
  have c1 "installed (scode frame_regs 0 (Cons (Adr 29 (64 + size body)) (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))))))) f (q + 4)" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  obtain "?u. u = UPDATE (r:num -> num) 31 sp" { exists "UPDATE (r:num -> num) 31 sp"; simp }
  have ud "u = UPDATE (r:num -> num) 31 sp" { assumption }
  have back "UPDATE (r:num -> num) 31 sp = u" { rewrite [ud] }
  have u31 "u 31 = sp" { rewrite [ud, update_at] }
  have uo "!y. ~(y = 31) ==> u y = (r:num -> num) y" { intro; rewrite [ud]; apply update_same; assumption }
  have uw "!y. (u:num -> num) y < WORD"
    { intro; cases "y = 31" { have e "y = 31" { assumption }; rewrite [e, u31]; arith } { note e uo "y"; rewrite [e]; apply words } }
  note fl frame_lens
  have cl "clen frame_regs = 48" { simp [frame_lens] }
  have sl "slen frame_regs = 96" { simp [frame_lens] }
  have n31 "~has frame_regs 31" { simp [frame_lens] }
  have s1 "reaches f R W (Mach u z c (q + 4) h) (Mach u z c (q + 4 + clen frame_regs) (pushed frame_regs 0 u h)) /\ installed (Cons (Adr 29 (64 + size body)) (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp (96 + a)) (Cons Ret Nil)))))) f (q + 4 + clen frame_regs)"
    { apply spill_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [u31]; assumption }
      { rewrite [u31, sl]; arith }
      { rewrite [u31, sl]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s1 [cl, installed_def, installed_app]
  have i2 "f (q + 4 + 48) = Adr 29 (64 + size body)" { assumption }
  have c2 "installed body f (q + 4 + 48 + 4)" { assumption }
  have i3 "f (q + 4 + 48 + 4 + size body) = Mov 0 v" { assumption }
  have c3 "installed (lcode frame_regs 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))) f (q + 4 + 48 + 4 + size body + 4)" { assumption }
  have w2 "WADD (q + 4 + 48) 4 = q + 4 + 48 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (q + 4 + 48) (64 + size body) = q + size (afunc body v a)" { apply wadd_small { arith } { assumption } }
  have enter "reaches f R W (Mach r z c q h) (Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h))"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, sub, back]
      apply reaches_trans "f" "R" "W" "Mach u z c (q + 4) h" "Mach u z c (q + 4 + 48) (pushed frame_regs 0 u h)" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, w3]
      apply reaches_rule1 }
  have r31 "UPDATE u 29 (q + size (afunc body v a)) 31 = sp"
    { have e "UPDATE u 29 (q + size (afunc body v a)) 31 = u 31" { apply update_same; simp }
      rewrite [e, u31] }
  have r27 "UPDATE u 29 (q + size (afunc body v a)) 29 = q + size (afunc body v a)" { rewrite [update_at] }
  have ro "!y. ~(y = 29) /\ ~(y = 31) ==> UPDATE u 29 (q + size (afunc body v a)) y = r y"
    { intro; note e update_same "u" "29" "q + size (afunc body v a)" "y"; note g uo "y"; rewrite [e, g] }
  have held "slots frame_regs 0 u (pushed frame_regs 0 u h) (u 31)" { apply slots_pushed; assumption }
  unfold_at held [u31]
  have slot0 "slots frame_regs 0 u (pushed frame_regs 0 u h) sp" { assumption }
  have out "!x. x < sp \/ sp + 96 <= x ==> pushed frame_regs 0 u h x = h x"
    { intro1; intro1
      have side "x < sp \/ sp + 96 <= x" { assumption }
      apply pushed_outside; rewrite [u31, sl]
      cases side { left; arith } { right; arith } }
  have fk "fine (UPDATE u 29 (q + size (afunc body v a))) (pushed frame_regs 0 u h)"
    { apply reach_fine "f" "R" "W" "r" "z" "c" "q" "h" "UPDATE u 29 (q + size (afunc body v a))" "z" "c" "q + 4 + 48 + 4" "pushed frame_regs 0 u h" >> assumption }
  have sk "stack R W (UPDATE u 29 (q + size (afunc body v a))) n"
    { unfold [stack_def, r31]; conjs
      { assumption }
      { arith }
      { intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; split >> assumption } }
  have fk2 "fine (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) (pushed frame_regs 0 (UPDATE r 31 sp) h)" { rewrite [back]; assumption }
  have sk2 "stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) n" { rewrite [back]; assumption }
  have endw "q + 4 + 48 + 4 + size body < WORD" { arith }
  have out2 "!x. x < sp \/ sp + 96 <= x ==> pushed frame_regs 0 (UPDATE r 31 sp) h x = h x" { rewrite [back]; assumption }
  have arr "!x. sp + 96 <= x /\ x < sp + 96 + a ==> (R:num -> bool) x /\ (W:num -> bool) x"
    { intro1; intro1
      have x1 "r 31 <= x + m" { arith }
      have x2 "x < r 31" { arith }
      use area "x"; split >> assumption }
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)" { assumption }
  obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)"
    { apply h7 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
  have qq "Q (k v) h1" { assumption }
  have rb "reaches f R W (Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1)" { rewrite [ud]; assumption }
  have ko "!y. outer y ==> k y = UPDATE u 29 (q + size (afunc body v a)) y" { rewrite [ud]; assumption }
  have mem "!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed frame_regs 0 u h q" { rewrite [ud]; assumption }
  have k31 "k 31 = sp"
    { have e "k 31 = UPDATE u 29 (q + size (afunc body v a)) 31" { apply ko; simp [outer_sp] }
      rewrite [e, r31] }
  have slot1 "slots frame_regs 0 u h1 sp"
    { apply slots_same "frame_regs" "0" "u" "h1" "pushed frame_regs 0 u h" "sp" { assumption }
      { intro1; intro1; apply mem
        { intro; arith }
        { intro; note o ow "q'"
          have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
          absurd }
        { intro; arith } } }
  have v31 "UPDATE k 0 (k v) 31 = sp"
    { have e "UPDATE k 0 (k v) 31 = k 31" { apply update_same; simp }
      rewrite [e, k31] }
  have w4 "WADD (q + 4 + 48 + 4 + size body) 4 = q + 4 + 48 + 4 + size body + 4" { apply wadd_small { simp } { arith } }
  have s3 "reaches f R W (Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + 48 + 4 + size body + 4) h1) (Mach (popped frame_regs 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + 48 + 4 + size body + 4 + clen frame_regs) h1) /\ installed (Cons (Addsp (96 + a)) (Cons Ret Nil)) f (q + 4 + 48 + 4 + size body + 4 + clen frame_regs)"
    { apply reload_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [v31]; assumption }
      { assumption }
      { rewrite [v31, sl]; arith }
      { rewrite [v31, sl]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s3 [cl, installed_def]
  have i4 "f (q + 4 + 48 + 4 + size body + 4 + 48) = Addsp (96 + a)" { assumption }
  have i5 "f (q + 4 + 48 + 4 + size body + 4 + 48 + 4) = Ret" { assumption }
  have w5 "WADD (q + 4 + 48 + 4 + size body + 4 + 48) 4 = q + 4 + 48 + 4 + size body + 4 + 48 + 4" { apply wadd_small { simp } { arith } }
  have pop "!y. popped frame_regs 0 (UPDATE k 0 (k v)) h1 y = (if has frame_regs y then u y else UPDATE k 0 (k v) y)"
    { intro; apply popped_at { rewrite [v31]; assumption } { assumption } }
  have yes30 "has frame_regs 30 <=> T" { simp [frame_link] }
  have no31 "has frame_regs 31 <=> F" { simp [frame_lens] }
  have p31 "popped frame_regs 0 (UPDATE k 0 (k v)) h1 31 = sp" { rewrite [pop, no31, cond_false, v31] }
  have p30 "popped frame_regs 0 (UPDATE k 0 (k v)) h1 30 = r 30"
    { have e "u 30 = (r:num -> num) 30" { apply uo; simp }
      rewrite [pop, yes30, cond_true, e] }
  have w6 "WADD sp (96 + a) = r 31" { apply wadd_small { arith } { assumption } }
  have f30 "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = r 30"
    { have e "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = popped frame_regs 0 (UPDATE k 0 (k v)) h1 30" { apply update_same; simp }
      rewrite [e, p30] }
  exists "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31)" "z1" "w1" "h1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c q h" "Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" { assumption }
    apply reaches_trans "f" "R" "W" "Mach (UPDATE u 29 (q + size (afunc body v a))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" "Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i3, go_def, w4]
    apply reaches_trans "f" "R" "W" "Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + 48 + 4 + size body + 4) h1" "Mach (popped frame_regs 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + 48 + 4 + size body + 4 + 48) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i4, go_def, w5, p31, w6]
    apply reaches_rule2; rewrite [step_def, i5, go_def, f30]
    apply reaches_rule1 }
  { have e1 "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 0 = popped frame_regs 0 (UPDATE k 0 (k v)) h1 0" { apply update_same; simp }
    have no0 "has frame_regs 0 <=> F" { simp [frame_regs_def, has_def] }
    rewrite [e1, pop, no0, cond_false, update_at]; assumption }
  { unfold [abi_def]; intro1; intro1
    have range "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
    cases "y = 31"
    { have e "y = 31" { assumption }; rewrite [e, update_at] }
    { note e1 update_same "popped frame_regs 0 (UPDATE k 0 (k v)) h1" "31" "r 31" "y"
      rewrite [e1, pop]
      note ur uo "y"
      cases "has frame_regs y"
      { have yes "has frame_regs y <=> T" { split { intro; simp } { intro; assumption } }
        rewrite [yes, cond_true, ur] }
      { have no "has frame_regs y <=> F" { split { intro; absurd } { intro; absurd } }
        rewrite [no, cond_false]
        have n27 "~(y = 29)"
          { intro; have e "y = 29" { assumption }
            have hh "has frame_regs y" { apply frame_has >> arith }
            absurd }
        have nz "~(y = 0)" { intro; cases range >> arith }
        note e2 update_same "k" "0" "k v" "y"
        note e4 ro "y"
        have oo "outer y"
          { unfold [outer_def]
            cases "y < 19"
            { left; split { cases range >> arith } { assumption } }
            { right; cases "y < 30"
              { have hh "has frame_regs y" { apply frame_has >> arith }
                absurd }
              { right
                cases "y < 31"
                { have e "y = 30" { arith }
                  have hh "has frame_regs y" { rewrite [e]; apply frame_link }
                  absurd }
                { cases range { left; split >> arith } { right; assumption } } } } }
        note e3 ko "y"
        rewrite [e2, e3, e4] } } }
  { intro1; intro1
    have far "~(r 31 <= p + m /\ p < r 31)" { assumption }
    have e1 "h1 p = pushed frame_regs 0 u h p"
      { apply mem
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd }
        { assumption }
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd } }
    have e2 "pushed frame_regs 0 u h p = h p"
      { apply out; cases "p < sp"
        { left; assumption }
        { right; cases "sp + 96 <= p"
          { assumption }
          { have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
            absurd } } }
    rewrite [e1, e2] }
qed

theorem func_direct_any: !f q n m body (M:(num -> num) -> num -> bool) v Z.
  m = n + 96 /\ (!p. tame (f p)) /\ installed (dfunc body v) f q /\ q + size (dfunc body v) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. M r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m M Z
proof
  intro
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)" { assumption }
  have ins "installed (dfunc body v) f q" { assumption }
  have sz "q + size (dfunc body v) < WORD" { assumption }
  unfold_at ob [dfunc_same]; unfold_at ins [dfunc_same]; unfold_at sz [dfunc_same]
  apply func_frame_any "f" "q" "n" "m" "body" "M" "v" "Z" "0"
  { arith }
  { simp }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro
    have s0 "r 31 = sp + 96" { arith }
    obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v 0))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (afunc body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)"
      { apply h7 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
    exists "k" "z1" "w1" "h1"; conjs
    { assumption }
    { assumption }
    { assumption }
    { intro; have mm "!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q" { assumption }
      apply mm >> assumption } }
qed

define outs sv y = (19 <= y /\ y < 29 /\ ~has sv y) \/ outer y;

primrec tucked:
  (!(sv:spills). tucked Stay sv <=> T) /\
  (!d (n:num) m sv. tucked (Move d n m) sv <=> (d < 16 \/ 19 <= d /\ d < 29 /\ has sv d) /\ tucked m sv);

theorem tucked_head: !d (n:num) m sv. tucked (Move d n m) sv ==> d < 16 \/ 19 <= d /\ d < 29 /\ has sv d
proof intro; unfold_at h1 [tucked_def]; assumption qed

theorem tucked_tail: !d (n:num) m sv. tucked (Move d n m) sv ==> tucked m sv
proof intro; unfold_at h1 [tucked_def]; assumption qed

theorem tucked_avoids: !m sv y. tucked m sv ==> outs sv y ==> avoids m y
proof
  apply moves_induct
  { intro; rewrite [avoids_def] }
  { intro
    have o "outs sv y" { assumption }
    have dd "x0 < 16 \/ 19 <= x0 /\ x0 < 29 /\ has sv x0" { apply tucked_head "x0" "x1" "x2" "sv"; assumption }
    have tl "tucked x2 sv" { apply tucked_tail "x0" "x1" "x2" "sv"; assumption }
    have rest "avoids x2 y" { have ih "!sv y. tucked x2 sv ==> outs sv y ==> avoids x2 y" { assumption }; apply ih "sv" >> assumption }
    unfold_at o [outs_def, outer_def]
    have dis "19 <= y /\ y < 29 /\ ~has sv y \/ 16 <= y /\ y < 19 \/ 29 <= y /\ y < 30 \/ 31 <= y /\ y < 64 \/ 192 <= y" { assumption }
    unfold [avoids_def]; split
    { intro
      have e "y = x0" { assumption }
      cases dd
      { cases dis >> arith }
      { cases dis { have hh "has sv y" { rewrite [e]; assumption }; absurd } { arith } { arith } { arith } { arith } } }
    { assumption } }
qed

define moves_out sv n (D:num -> bool) (r:num -> num) (h:num -> num) (k:num -> num) (h1:num -> num) =
  (!y. outs sv y ==> k y = r y) /\ (!q. ~(r 31 <= q + n /\ q < r 31) /\ ~D q ==> h1 q = h q);

theorem call_into: !sv f R W n M Z pre post A (S:num -> bool) d r z c p h (Q:(num -> num) -> num -> (num -> num) -> bool) (P:mach -> bool).
  installed (mcode pre (Cons (Blr 29) (mcode post Nil))) f p /\ p + mlen pre + 4 + mlen post < WORD /\
  (!p. tame (f p)) /\ fine r h /\ stack R W r n /\ meets f (r 29) n M Z /\
  tucked pre sv /\ tucked post sv /\
  (!x j. j < 8 ==> moved pre x j = (x:num -> num) (A j)) /\
  (!x k. k 19 = moved pre x 19 /\ k 20 = moved pre x 20 /\ k 21 = moved pre x 21 /\ k 22 = moved pre x 22 /\ k 23 = moved pre x 23 /\ k 24 = moved pre x 24 /\ k 25 = moved pre x 25 /\ k 26 = moved pre x 26 /\ k 27 = moved pre x 27 /\ k 28 = moved pre x 28 ==>
     moved post k d = k 0 /\ (!y. y < 10 ==> ~(y = d) /\ S y ==> moved post k y = x y)) /\
  (!g. (!j. j < 8 ==> g j = r (A j)) ==> Z (safe R r n) (safe W r n) g h (Q g)) /\
  (!k z1 c1 h1 g. Q g (k d) h1 /\ (!y. y < 10 /\ ~(y = d) /\ S y ==> k y = r y) /\ (!j. j < 8 ==> g j = r (A j)) /\ moves_out sv n (M g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 ==>
     ?u. reaches f R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1) u /\ P u) ==>
  ?u. reaches f R W (Mach r z c p h) u /\ P u
proof
  intro
  have code "installed (mcode pre (Cons (Blr 29) (mcode post Nil))) f p" { assumption }
  have av "!y. outs sv y ==> avoids pre y" { intro; apply tucked_avoids "pre" "sv" "y" >> assumption }
  have aw "!y. outs sv y ==> avoids post y" { intro; apply tucked_avoids "post" "sv" "y" >> assumption }
  have pa "!x j. j < 8 ==> moved pre x j = (x:num -> num) ((A:num -> num) j)" { assumption }
  have s1 "reaches f R W (Mach r z c p h) (Mach (moved pre r) z c (p + mlen pre) h) /\ installed (Cons (Blr 29) (mcode post Nil)) f (p + mlen pre)"
    { apply moves_run { assumption } { arith } }
  unfold_at s1 [installed_def]
  have i1 "f (p + mlen pre) = Blr 29" { assumption }
  have c3 "installed (mcode post Nil) f (p + mlen pre + 4)" { assumption }
  have w1 "WADD (p + mlen pre) 4 = p + mlen pre + 4" { apply wadd_small { simp } { arith } }
  have o29 "outs sv 29" { unfold [outs_def]; right; simp [outer_def] }
  have o31 "outs sv 31" { unfold [outs_def]; right; simp [outer_def] }
  have preo "!y. outs sv y ==> moved pre r y = r y" { intro; apply moved_other; apply av; assumption }
  have posto "!k y. outs sv y ==> moved post k y = (k:num -> num) y" { intro; apply moved_other; apply aw; assumption }
  have b29 "moved pre r 29 = r 29" { apply preo; assumption }
  have b31 "moved pre r 31 = r 31" { apply preo; assumption }
  have enter "reaches f R W (Mach r z c p h) (Mach (UPDATE (moved pre r) 30 (p + mlen pre + 4)) z c (r 29) h)"
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach (moved pre r) z c (p + mlen pre) h" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, b29]; apply reaches_rule1 }
  obtain "?u. u = UPDATE (moved pre r) 30 (p + mlen pre + 4)"
    { exists "UPDATE (moved pre r) 30 (p + mlen pre + 4)"; simp }
  have ud "u = UPDATE (moved pre r) 30 (p + mlen pre + 4)" { assumption }
  have back "UPDATE (moved pre r) 30 (p + mlen pre + 4) = u" { rewrite [ud] }
  unfold_at enter [back]
  have u30 "u 30 = p + mlen pre + 4" { rewrite [ud, update_at] }
  have uo "!y. ~(y = 30) ==> u y = moved pre r y"
    { intro; rewrite [ud]
      note a update_same "moved pre r" "30" "p + mlen pre + 4" "y"
      rewrite [a] }
  have ua "!j. j < 8 ==> u j = r ((A:num -> num) j)"
    { intro
      have ne "~(j = 30)" { intro; arith }
      have e1 "u j = moved pre r j" { apply uo; assumption }
      have e2 "moved pre r j = r ((A:num -> num) j)" { apply pa; assumption }
      rewrite [e1, e2] }
  have u31 "u 31 = r 31"
    { have x1 "u 31 = moved pre r 31" { apply uo; simp }
      rewrite [x1, b31] }
  have fu "fine u h"
    { have t "fines (Mach u z c (r 29) h)"
        { apply reaches_fine "f" "R" "W" "Mach r z c p h" { assumption } { assumption } { rewrite [fines_def]; assumption } }
      unfold_at t [fines_def]; assumption }
  have su "stack R W u n"
    { have t "stack R W r n" { assumption }
      unfold_at t [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
  have sf "safe R u n = safe R r n" { unfold [safe_def, u31]; simp }
  have sw "safe W u n = safe W r n" { unfold [safe_def, u31]; simp }
  have zu "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R u n) (safe W u n) u h (Q u)"
    { rewrite [sf, sw]
      have t "!g. (!j. j < 8 ==> g j = r ((A:num -> num) j)) ==> (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) g h (Q g)" { assumption }
      apply t; assumption }
  have mt "meets f (r 29) n M Z" { assumption }
  unfold_at mt [meets_def]
  have call "!R W r' z c h (Q:num -> (num -> num) -> bool). fine r' h /\ stack R W r' n /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r' n) (safe W r' n) r' h Q ==> (?k z1 c1 h1. reaches f R W (Mach r' z c (r 29) h) (Mach k z1 c1 (r' 30) h1) /\ Q (k 0) h1 /\ abi k r' /\ (!p. ~(r' 31 <= p + n /\ p < r' 31) /\ ~(M:(num -> num) -> num -> bool) r' p ==> h1 p = h p))" { assumption }
  obtain "?k z1 c1 h1. reaches f R W (Mach u z c (r 29) h) (Mach k z1 c1 (u 30) h1) /\ Q u (k 0) h1 /\ abi k u /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> h1 p = h p)"
    { apply call >> assumption }
  have ab "abi k u" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = (u:num -> num) y" { assumption }
  have mem "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> (h1:num -> num) p = h p" { assumption }
  unfold_at mem [u31]
  have s3 "reaches f R W (Mach k z1 c1 (p + mlen pre + 4) h1) (Mach (moved post k) z1 c1 (p + mlen pre + 4 + mlen post) h1) /\ installed Nil f (p + mlen pre + 4 + mlen post)"
    { apply moves_run { assumption } { arith } }
  unfold_at s3 [installed_def]
  have ret "reaches f R W (Mach u z c (r 29) h) (Mach k z1 c1 (u 30) h1)" { assumption }
  unfold_at ret [u30]
  have kk "!y. 19 <= y /\ y < 29 ==> k y = moved pre r y"
    { intro
      have e1 "k y = (u:num -> num) y" { apply keep; left; split >> arith }
      have e2 "u y = moved pre r y" { apply uo; intro; arith }
      rewrite [e1, e2] }
  have pf "!x k. k 19 = moved pre x 19 /\ k 20 = moved pre x 20 /\ k 21 = moved pre x 21 /\ k 22 = moved pre x 22 /\ k 23 = moved pre x 23 /\ k 24 = moved pre x 24 /\ k 25 = moved pre x 25 /\ k 26 = moved pre x 26 /\ k 27 = moved pre x 27 /\ k 28 = moved pre x 28 ==> moved post k d = k 0 /\ (!y. y < 10 ==> ~(y = d) /\ (S:num -> bool) y ==> moved post k y = x y)" { assumption }
  obtain "?e. e = 0 /\ moved post k d = k 0 /\ (!y. y < 10 ==> ~(y = d) /\ (S:num -> bool) y ==> moved post k y = r y)"
    { exists "0"; split { simp } { apply pf; conjs >> { apply kk; simp } } }
  have total "reaches f R W (Mach r z c p h) (Mach (moved post k) z1 c1 (p + mlen pre + 4 + mlen post) h1)"
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach u z c (r 29) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach u z c (r 29) h" "Mach k z1 c1 (p + mlen pre + 4) h1" >> assumption }
  have ko "!y. outs sv y ==> moved post k y = r y"
    { intro
      have o "outs sv y" { assumption }
      have e1 "moved post k y = k y" { apply posto; assumption }
      have e4 "moved pre r y = r y" { apply preo; assumption }
      unfold_at o [outs_def, outer_def]
      have dis "19 <= y /\ y < 29 /\ ~has sv y \/ 16 <= y /\ y < 19 \/ 29 <= y /\ y < 30 \/ 31 <= y /\ y < 64 \/ 192 <= y" { assumption }
      have e2 "k y = (u:num -> num) y" { apply keep; cases dis { left; split >> arith } { left; split >> arith } { left; split >> arith } { left; split >> arith } { right; assumption } }
      have e3 "u y = moved pre r y" { apply uo; intro; cases dis >> arith }
      rewrite [e1, e2, e3, e4] }
  have f29 "moved post k 29 = r 29" { apply ko; assumption }
  have f31 "moved post k 31 = r 31" { apply ko; assumption }
  have fk "fine (moved post k) h1" { apply reach_fine "f" "R" "W" "r" "z" "c" "p" "h" "moved post k" "z1" "c1" "p + mlen pre + 4 + mlen post" "h1" >> assumption }
  have sk "stack R W (moved post k) n" { have st "stack R W r n" { assumption }; unfold_at st [stack_def]; unfold [stack_def, f31]; conjs >> assumption }
  have nx "!k z1 c1 h1 g. Q g (k d) h1 /\ (!y. y < 10 /\ ~(y = d) /\ (S:num -> bool) y ==> k y = r y) /\ (!j. j < 8 ==> g j = r ((A:num -> num) j)) /\ moves_out sv n (M g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 ==> ?u. reaches f R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1) u /\ (P:mach -> bool) u" { assumption }
  obtain "?v. reaches f R W (Mach (moved post k) z1 c1 (p + mlen pre + 4 + mlen post) h1) v /\ (P:mach -> bool) v"
    { apply nx "moved post k" "z1" "c1" "h1" "u" >> { assumption
      | { have e "moved post k d = k 0" { assumption }; rewrite [e]; assumption }
      | { intro; have t "!y. y < 10 ==> ~(y = d) /\ (S:num -> bool) y ==> moved post k y = r y" { assumption }; apply t >> assumption }
      | { unfold [moves_out_def]; split { assumption } { assumption } } } }
  exists "v"; split { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach (moved post k) z1 c1 (p + mlen pre + 4 + mlen post) h1" >> assumption } { assumption }
qed

define gfunc sv body v a =
  Cons (Subsp (96 + a)) (scode sv 0 (Cons (Adr 29 (16 + clen sv + size body))
    (app body (Cons (Mov 0 v) (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil)))))));

define hfunc sv body v =
  Cons (Subsp 96) (scode sv 0 (Cons (Adr 29 (16 + clen sv + size body))
    (app body (Cons (Mov 0 v) (lcode sv 0 (Cons (Addsp 96) (Cons Ret Nil)))))));

theorem gfunc_size: !sv body v a. size (gfunc sv body v a) = size body + 20 + 2 * clen sv
proof
  intro; unfold [gfunc_def]
  rewrite [size_def, size_scode, size_def, size_app, size_def, size_lcode, size_def]
  arith
qed

theorem hfunc_same: !sv body v. hfunc sv body v = gfunc sv body v 0
proof
  intro; unfold [hfunc_def, gfunc_def]
  have e "96 + 0 = 96" { arith }
  rewrite [e]
qed

theorem func_frame_g: !sv C f q n m body E v Z a.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 + a /\ MOD a 16 = 0 /\ (!p. tame (f p)) /\ installed (gfunc sv body v a) f q /\ q + size (gfunc sv body v a) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m (\r. owned E (lens r) r) Z
proof
  intro; unfold [meets_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have own0 "!U V r h Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q ==> !q. owned E (lens r) r q ==> V q" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q" { assumption }
  have fn "fine r h" { assumption }
  have ow "!q. owned E (lens r) r q ==> ~(r 31 <= q + m /\ q < r 31)"
    { intro1; intro1
      have sw "safe W r m q'" { apply own0 "safe R r m" "safe W r m" "r" "h" "Q" >> assumption }
      unfold_at sw [safe_def]; assumption }
  have big "m = n + 96 + a" { assumption }
  have st "stack R W r m" { assumption }
  unfold_at st [stack_def]
  have al "MOD (r 31) 16 = 0" { assumption }
  have enough "m <= r 31" { assumption }
  have area "!q. r 31 <= q + m /\ q < r 31 ==> (R:num -> bool) q /\ (W:num -> bool) q" { assumption }
  have words "!y. r y < WORD" { unfold_at fn [fine_def]; assumption }
  note top words "31"
  have le96 "96 + a <= r 31" { arith }
  note df diff_spec "r 31" "96 + a"
  obtain "?sp. r 31 = sp + 96 + a" { exists "DIFF (r 31) (96 + a)"; arith }
  have spd "r 31 = sp + 96 + a" { assumption }
  have al2 "MOD sp 16 = 0" { apply align_down2 "sp" "a" { assumption } { have t "MOD (r 31) 16 = 0" { assumption }; unfold_at t [spd]; assumption } }
  have sub "WSUB (r 31) (96 + a) = sp" { apply wsub_small { arith } { assumption } }
  have cl "clen sv = C" { assumption }
  have sl "slen sv <= 96" { assumption }
  have n31 "~has sv 31" { assumption }
  have total "size (gfunc sv body v a) = size body + 20 + 2 * C" { rewrite [gfunc_size, cl] }
  have code0 "installed (gfunc sv body v a) f q" { assumption }
  unfold_at code0 [gfunc_def, installed_def, cl]
  have i1 "f q = Subsp (96 + a)" { assumption }
  have c1 "installed (scode sv 0 (Cons (Adr 29 (16 + C + size body)) (app body (Cons (Mov 0 v) (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))))))) f (q + 4)" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  obtain "?u. u = UPDATE (r:num -> num) 31 sp" { exists "UPDATE (r:num -> num) 31 sp"; simp }
  have ud "u = UPDATE (r:num -> num) 31 sp" { assumption }
  have back "UPDATE (r:num -> num) 31 sp = u" { rewrite [ud] }
  have u31 "u 31 = sp" { rewrite [ud, update_at] }
  have uo "!y. ~(y = 31) ==> u y = (r:num -> num) y" { intro; rewrite [ud]; apply update_same; assumption }
  have uw "!y. (u:num -> num) y < WORD"
    { intro; cases "y = 31" { have e "y = 31" { assumption }; rewrite [e, u31]; arith } { note e uo "y"; rewrite [e]; apply words } }
  have s1 "reaches f R W (Mach u z c (q + 4) h) (Mach u z c (q + 4 + clen sv) (pushed sv 0 u h)) /\ installed (Cons (Adr 29 (16 + C + size body)) (app body (Cons (Mov 0 v) (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil)))))) f (q + 4 + clen sv)"
    { apply spill_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [u31]; assumption }
      { rewrite [u31]; arith }
      { rewrite [u31]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s1 [cl, installed_def, installed_app]
  have i2 "f (q + 4 + C) = Adr 29 (16 + C + size body)" { assumption }
  have c2 "installed body f (q + 4 + C + 4)" { assumption }
  have i3 "f (q + 4 + C + 4 + size body) = Mov 0 v" { assumption }
  have c3 "installed (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))) f (q + 4 + C + 4 + size body + 4)" { assumption }
  have w2 "WADD (q + 4 + C) 4 = q + 4 + C + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (q + 4 + C) (16 + C + size body) = q + size (gfunc sv body v a)" { apply wadd_small { arith } { assumption } }
  have enter "reaches f R W (Mach r z c q h) (Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h))"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, sub, back]
      apply reaches_trans "f" "R" "W" "Mach u z c (q + 4) h" "Mach u z c (q + 4 + C) (pushed sv 0 u h)" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, w3]
      apply reaches_rule1 }
  have r31 "UPDATE u 29 (q + size (gfunc sv body v a)) 31 = sp"
    { have e "UPDATE u 29 (q + size (gfunc sv body v a)) 31 = u 31" { apply update_same; simp }
      rewrite [e, u31] }
  have r27 "UPDATE u 29 (q + size (gfunc sv body v a)) 29 = q + size (gfunc sv body v a)" { rewrite [update_at] }
  have ro "!y. ~(y = 29) /\ ~(y = 31) ==> UPDATE u 29 (q + size (gfunc sv body v a)) y = r y"
    { intro; note e update_same "u" "29" "q + size (gfunc sv body v a)" "y"; note g uo "y"; rewrite [e, g] }
  have held "slots sv 0 u (pushed sv 0 u h) (u 31)" { apply slots_pushed; assumption }
  unfold_at held [u31]
  have slot0 "slots sv 0 u (pushed sv 0 u h) sp" { assumption }
  have out "!x. x < sp \/ sp + 96 <= x ==> pushed sv 0 u h x = h x"
    { intro1; intro1
      have side "x < sp \/ sp + 96 <= x" { assumption }
      apply pushed_outside; rewrite [u31]
      cases side { left; arith } { right; arith } }
  have fk "fine (UPDATE u 29 (q + size (gfunc sv body v a))) (pushed sv 0 u h)"
    { apply reach_fine "f" "R" "W" "r" "z" "c" "q" "h" "UPDATE u 29 (q + size (gfunc sv body v a))" "z" "c" "q + 4 + C + 4" "pushed sv 0 u h" >> assumption }
  have sk "stack R W (UPDATE u 29 (q + size (gfunc sv body v a))) n"
    { unfold [stack_def, r31]; conjs
      { assumption }
      { arith }
      { intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; split >> assumption } }
  have fk2 "fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h)" { rewrite [back]; assumption }
  have sk2 "stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n" { rewrite [back]; assumption }
  have endw "q + 4 + C + 4 + size body < WORD" { arith }
  have out2 "!x. x < sp \/ sp + 96 <= x ==> pushed sv 0 (UPDATE r 31 sp) h x = h x" { rewrite [back]; assumption }
  have arr "!x. sp + 96 <= x /\ x < sp + 96 + a ==> (R:num -> bool) x /\ (W:num -> bool) x"
    { intro1; intro1
      have x1 "r 31 <= x + m" { arith }
      have x2 "x < r 31" { arith }
      use area "x"; split >> assumption }
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)" { assumption }
  obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)"
    { apply h13 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
  have qq "Q (k v) h1" { assumption }
  have rb "reaches f R W (Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1)" { rewrite [ud]; assumption }
  have ko "!y. outs sv y ==> k y = UPDATE u 29 (q + size (gfunc sv body v a)) y" { rewrite [ud]; assumption }
  have mem "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 u h q" { rewrite [ud]; assumption }
  have k31 "k 31 = sp"
    { have e "k 31 = UPDATE u 29 (q + size (gfunc sv body v a)) 31" { apply ko; unfold [outs_def]; right; simp [outer_sp] }
      rewrite [e, r31] }
  have slot1 "slots sv 0 u h1 sp"
    { apply slots_same "sv" "0" "u" "h1" "pushed sv 0 u h" "sp" { assumption }
      { intro1; intro1; apply mem
        { intro; arith }
        { intro; note o ow "q'"
          have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
          absurd }
        { intro; arith } } }
  have v31 "UPDATE k 0 (k v) 31 = sp"
    { have e "UPDATE k 0 (k v) 31 = k 31" { apply update_same; simp }
      rewrite [e, k31] }
  have w4 "WADD (q + 4 + C + 4 + size body) 4 = q + 4 + C + 4 + size body + 4" { apply wadd_small { simp } { arith } }
  have s3 "reaches f R W (Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + C + 4 + size body + 4) h1) (Mach (popped sv 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + C + 4 + size body + 4 + clen sv) h1) /\ installed (Cons (Addsp (96 + a)) (Cons Ret Nil)) f (q + 4 + C + 4 + size body + 4 + clen sv)"
    { apply reload_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [v31]; assumption }
      { assumption }
      { rewrite [v31]; arith }
      { rewrite [v31]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s3 [cl, installed_def]
  have i4 "f (q + 4 + C + 4 + size body + 4 + C) = Addsp (96 + a)" { assumption }
  have i5 "f (q + 4 + C + 4 + size body + 4 + C + 4) = Ret" { assumption }
  have w5 "WADD (q + 4 + C + 4 + size body + 4 + C) 4 = q + 4 + C + 4 + size body + 4 + C + 4" { apply wadd_small { simp } { arith } }
  have pop "!y. popped sv 0 (UPDATE k 0 (k v)) h1 y = (if has sv y then u y else UPDATE k 0 (k v) y)"
    { intro; apply popped_at { rewrite [v31]; assumption } { assumption } }
  have yes30 "has sv 30 <=> T" { split { intro; simp } { intro; assumption } }
  have no31 "has sv 31 <=> F" { split { intro; absurd } { intro; absurd } }
  have p31 "popped sv 0 (UPDATE k 0 (k v)) h1 31 = sp" { rewrite [pop, no31, cond_false, v31] }
  have p30 "popped sv 0 (UPDATE k 0 (k v)) h1 30 = r 30"
    { have e "u 30 = (r:num -> num) 30" { apply uo; simp }
      rewrite [pop, yes30, cond_true, e] }
  have w6 "WADD sp (96 + a) = r 31" { apply wadd_small { arith } { assumption } }
  have f30 "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = r 30"
    { have e "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = popped sv 0 (UPDATE k 0 (k v)) h1 30" { apply update_same; simp }
      rewrite [e, p30] }
  exists "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31)" "z1" "w1" "h1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c q h" "Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h)" { assumption }
    apply reaches_trans "f" "R" "W" "Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h)" "Mach k z1 w1 (q + 4 + C + 4 + size body) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i3, go_def, w4]
    apply reaches_trans "f" "R" "W" "Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + C + 4 + size body + 4) h1" "Mach (popped sv 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + C + 4 + size body + 4 + C) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i4, go_def, w5, p31, w6]
    apply reaches_rule2; rewrite [step_def, i5, go_def, f30]
    apply reaches_rule1 }
  { have e1 "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 0 = popped sv 0 (UPDATE k 0 (k v)) h1 0" { apply update_same; simp }
    have no0 "has sv 0 <=> F" { split { intro; absurd } { intro; absurd } }
    rewrite [e1, pop, no0, cond_false, update_at]; assumption }
  { unfold [abi_def]; intro1; intro1
    have range "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
    cases "y = 31"
    { have e "y = 31" { assumption }; rewrite [e, update_at] }
    { note e1 update_same "popped sv 0 (UPDATE k 0 (k v)) h1" "31" "r 31" "y"
      rewrite [e1, pop]
      note ur uo "y"
      cases "has sv y"
      { have yes "has sv y <=> T" { split { intro; simp } { intro; assumption } }
        rewrite [yes, cond_true, ur] }
      { have no "has sv y <=> F" { split { intro; absurd } { intro; absurd } }
        rewrite [no, cond_false]
        have n27 "~(y = 29)"
          { intro; have e "y = 29" { assumption }
            have hh "has sv y" { rewrite [e]; assumption }
            absurd }
        have nz "~(y = 0)" { intro; cases range >> arith }
        note e2 update_same "k" "0" "k v" "y"
        note e4 ro "y"
        have oo "outs sv y"
          { unfold [outs_def, outer_def]
            cases "y < 19"
            { right; left; split { cases range >> arith } { assumption } }
            { cases "y < 29"
              { left; conjs { arith } { assumption } { assumption } }
              { right; right; cases "y < 30"
                { have e "y = 29" { arith }
                  absurd }
                { right
                  cases "y < 31"
                  { have e "y = 30" { arith }
                    have hh "has sv y" { rewrite [e]; assumption }
                    absurd }
                  { cases range { left; split >> arith } { right; assumption } } } } } }
        note e3 ko "y"
        rewrite [e2, e3, e4] } } }
  { intro1; intro1
    have far "~(r 31 <= p + m /\ p < r 31)" { assumption }
    have e1 "h1 p = pushed sv 0 u h p"
      { apply mem
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd }
        { assumption }
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd } }
    have e2 "pushed sv 0 u h p = h p"
      { apply out; cases "p < sp"
        { left; assumption }
        { right; cases "sp + 96 <= p"
          { assumption }
          { have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
            absurd } } }
    rewrite [e1, e2] }
qed

theorem func_direct_g: !sv C f q n m body E v Z.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 /\ (!p. tame (f p)) /\ installed (hfunc sv body v) f q /\ q + size (hfunc sv body v) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m (\r. owned E (lens r) r) Z
proof
  intro
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)" { assumption }
  have ins "installed (hfunc sv body v) f q" { assumption }
  have sz "q + size (hfunc sv body v) < WORD" { assumption }
  unfold_at ob [hfunc_same]; unfold_at ins [hfunc_same]; unfold_at sz [hfunc_same]
  apply func_frame_g "sv" "C" "f" "q" "n" "m" "body" "E" "v" "Z" "0"
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { arith }
  { simp }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro
    have s0 "r 31 = sp + 96" { arith }
    obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)"
      { apply h13 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
    exists "k" "z1" "w1" "h1"; conjs
    { assumption }
    { assumption }
    { assumption }
    { intro; have mm "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q" { assumption }
      apply mm >> assumption } }
qed

theorem func_frame_any_g: !sv C f q n m body (M:(num -> num) -> num -> bool) v Z a.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 + a /\ MOD a 16 = 0 /\ (!p. tame (f p)) /\ installed (gfunc sv body v a) f q /\ q + size (gfunc sv body v a) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. M r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m M Z
proof
  intro; unfold [meets_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have own0 "!U V r h Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q ==> !q. M r q ==> V q" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q" { assumption }
  have fn "fine r h" { assumption }
  have ow "!q. M r q ==> ~(r 31 <= q + m /\ q < r 31)"
    { intro1; intro1
      have sw "safe W r m q'" { apply own0 "safe R r m" "safe W r m" "r" "h" "Q" >> assumption }
      unfold_at sw [safe_def]; assumption }
  have big "m = n + 96 + a" { assumption }
  have st "stack R W r m" { assumption }
  unfold_at st [stack_def]
  have al "MOD (r 31) 16 = 0" { assumption }
  have enough "m <= r 31" { assumption }
  have area "!q. r 31 <= q + m /\ q < r 31 ==> (R:num -> bool) q /\ (W:num -> bool) q" { assumption }
  have words "!y. r y < WORD" { unfold_at fn [fine_def]; assumption }
  note top words "31"
  have le96 "96 + a <= r 31" { arith }
  note df diff_spec "r 31" "96 + a"
  obtain "?sp. r 31 = sp + 96 + a" { exists "DIFF (r 31) (96 + a)"; arith }
  have spd "r 31 = sp + 96 + a" { assumption }
  have al2 "MOD sp 16 = 0" { apply align_down2 "sp" "a" { assumption } { have t "MOD (r 31) 16 = 0" { assumption }; unfold_at t [spd]; assumption } }
  have sub "WSUB (r 31) (96 + a) = sp" { apply wsub_small { arith } { assumption } }
  have cl "clen sv = C" { assumption }
  have sl "slen sv <= 96" { assumption }
  have n31 "~has sv 31" { assumption }
  have total "size (gfunc sv body v a) = size body + 20 + 2 * C" { rewrite [gfunc_size, cl] }
  have code0 "installed (gfunc sv body v a) f q" { assumption }
  unfold_at code0 [gfunc_def, installed_def, cl]
  have i1 "f q = Subsp (96 + a)" { assumption }
  have c1 "installed (scode sv 0 (Cons (Adr 29 (16 + C + size body)) (app body (Cons (Mov 0 v) (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))))))) f (q + 4)" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  obtain "?u. u = UPDATE (r:num -> num) 31 sp" { exists "UPDATE (r:num -> num) 31 sp"; simp }
  have ud "u = UPDATE (r:num -> num) 31 sp" { assumption }
  have back "UPDATE (r:num -> num) 31 sp = u" { rewrite [ud] }
  have u31 "u 31 = sp" { rewrite [ud, update_at] }
  have uo "!y. ~(y = 31) ==> u y = (r:num -> num) y" { intro; rewrite [ud]; apply update_same; assumption }
  have uw "!y. (u:num -> num) y < WORD"
    { intro; cases "y = 31" { have e "y = 31" { assumption }; rewrite [e, u31]; arith } { note e uo "y"; rewrite [e]; apply words } }
  have s1 "reaches f R W (Mach u z c (q + 4) h) (Mach u z c (q + 4 + clen sv) (pushed sv 0 u h)) /\ installed (Cons (Adr 29 (16 + C + size body)) (app body (Cons (Mov 0 v) (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil)))))) f (q + 4 + clen sv)"
    { apply spill_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [u31]; assumption }
      { rewrite [u31]; arith }
      { rewrite [u31]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s1 [cl, installed_def, installed_app]
  have i2 "f (q + 4 + C) = Adr 29 (16 + C + size body)" { assumption }
  have c2 "installed body f (q + 4 + C + 4)" { assumption }
  have i3 "f (q + 4 + C + 4 + size body) = Mov 0 v" { assumption }
  have c3 "installed (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil))) f (q + 4 + C + 4 + size body + 4)" { assumption }
  have w2 "WADD (q + 4 + C) 4 = q + 4 + C + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (q + 4 + C) (16 + C + size body) = q + size (gfunc sv body v a)" { apply wadd_small { arith } { assumption } }
  have enter "reaches f R W (Mach r z c q h) (Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h))"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, sub, back]
      apply reaches_trans "f" "R" "W" "Mach u z c (q + 4) h" "Mach u z c (q + 4 + C) (pushed sv 0 u h)" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, w3]
      apply reaches_rule1 }
  have r31 "UPDATE u 29 (q + size (gfunc sv body v a)) 31 = sp"
    { have e "UPDATE u 29 (q + size (gfunc sv body v a)) 31 = u 31" { apply update_same; simp }
      rewrite [e, u31] }
  have r27 "UPDATE u 29 (q + size (gfunc sv body v a)) 29 = q + size (gfunc sv body v a)" { rewrite [update_at] }
  have ro "!y. ~(y = 29) /\ ~(y = 31) ==> UPDATE u 29 (q + size (gfunc sv body v a)) y = r y"
    { intro; note e update_same "u" "29" "q + size (gfunc sv body v a)" "y"; note g uo "y"; rewrite [e, g] }
  have held "slots sv 0 u (pushed sv 0 u h) (u 31)" { apply slots_pushed; assumption }
  unfold_at held [u31]
  have slot0 "slots sv 0 u (pushed sv 0 u h) sp" { assumption }
  have out "!x. x < sp \/ sp + 96 <= x ==> pushed sv 0 u h x = h x"
    { intro1; intro1
      have side "x < sp \/ sp + 96 <= x" { assumption }
      apply pushed_outside; rewrite [u31]
      cases side { left; arith } { right; arith } }
  have fk "fine (UPDATE u 29 (q + size (gfunc sv body v a))) (pushed sv 0 u h)"
    { apply reach_fine "f" "R" "W" "r" "z" "c" "q" "h" "UPDATE u 29 (q + size (gfunc sv body v a))" "z" "c" "q + 4 + C + 4" "pushed sv 0 u h" >> assumption }
  have sk "stack R W (UPDATE u 29 (q + size (gfunc sv body v a))) n"
    { unfold [stack_def, r31]; conjs
      { assumption }
      { arith }
      { intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; split >> assumption } }
  have fk2 "fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h)" { rewrite [back]; assumption }
  have sk2 "stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n" { rewrite [back]; assumption }
  have endw "q + 4 + C + 4 + size body < WORD" { arith }
  have out2 "!x. x < sp \/ sp + 96 <= x ==> pushed sv 0 (UPDATE r 31 sp) h x = h x" { rewrite [back]; assumption }
  have arr "!x. sp + 96 <= x /\ x < sp + 96 + a ==> (R:num -> bool) x /\ (W:num -> bool) x"
    { intro1; intro1
      have x1 "r 31 <= x + m" { arith }
      have x2 "x < r 31" { arith }
      use area "x"; split >> assumption }
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)" { assumption }
  obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)"
    { apply h13 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
  have qq "Q (k v) h1" { assumption }
  have rb "reaches f R W (Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1)" { rewrite [ud]; assumption }
  have ko "!y. outs sv y ==> k y = UPDATE u 29 (q + size (gfunc sv body v a)) y" { rewrite [ud]; assumption }
  have mem "!q. ~(sp <= q + n /\ q < sp) /\ ~M r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 u h q" { rewrite [ud]; assumption }
  have k31 "k 31 = sp"
    { have e "k 31 = UPDATE u 29 (q + size (gfunc sv body v a)) 31" { apply ko; unfold [outs_def]; right; simp [outer_sp] }
      rewrite [e, r31] }
  have slot1 "slots sv 0 u h1 sp"
    { apply slots_same "sv" "0" "u" "h1" "pushed sv 0 u h" "sp" { assumption }
      { intro1; intro1; apply mem
        { intro; arith }
        { intro; note o ow "q'"
          have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
          absurd }
        { intro; arith } } }
  have v31 "UPDATE k 0 (k v) 31 = sp"
    { have e "UPDATE k 0 (k v) 31 = k 31" { apply update_same; simp }
      rewrite [e, k31] }
  have w4 "WADD (q + 4 + C + 4 + size body) 4 = q + 4 + C + 4 + size body + 4" { apply wadd_small { simp } { arith } }
  have s3 "reaches f R W (Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + C + 4 + size body + 4) h1) (Mach (popped sv 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + C + 4 + size body + 4 + clen sv) h1) /\ installed (Cons (Addsp (96 + a)) (Cons Ret Nil)) f (q + 4 + C + 4 + size body + 4 + clen sv)"
    { apply reload_run
      { assumption }
      { rewrite [cl]; arith }
      { rewrite [v31]; assumption }
      { assumption }
      { rewrite [v31]; arith }
      { rewrite [v31]; intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; assumption } }
  unfold_at s3 [cl, installed_def]
  have i4 "f (q + 4 + C + 4 + size body + 4 + C) = Addsp (96 + a)" { assumption }
  have i5 "f (q + 4 + C + 4 + size body + 4 + C + 4) = Ret" { assumption }
  have w5 "WADD (q + 4 + C + 4 + size body + 4 + C) 4 = q + 4 + C + 4 + size body + 4 + C + 4" { apply wadd_small { simp } { arith } }
  have pop "!y. popped sv 0 (UPDATE k 0 (k v)) h1 y = (if has sv y then u y else UPDATE k 0 (k v) y)"
    { intro; apply popped_at { rewrite [v31]; assumption } { assumption } }
  have yes30 "has sv 30 <=> T" { split { intro; simp } { intro; assumption } }
  have no31 "has sv 31 <=> F" { split { intro; absurd } { intro; absurd } }
  have p31 "popped sv 0 (UPDATE k 0 (k v)) h1 31 = sp" { rewrite [pop, no31, cond_false, v31] }
  have p30 "popped sv 0 (UPDATE k 0 (k v)) h1 30 = r 30"
    { have e "u 30 = (r:num -> num) 30" { apply uo; simp }
      rewrite [pop, yes30, cond_true, e] }
  have w6 "WADD sp (96 + a) = r 31" { apply wadd_small { arith } { assumption } }
  have f30 "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = r 30"
    { have e "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = popped sv 0 (UPDATE k 0 (k v)) h1 30" { apply update_same; simp }
      rewrite [e, p30] }
  exists "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31)" "z1" "w1" "h1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c q h" "Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h)" { assumption }
    apply reaches_trans "f" "R" "W" "Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h)" "Mach k z1 w1 (q + 4 + C + 4 + size body) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i3, go_def, w4]
    apply reaches_trans "f" "R" "W" "Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + C + 4 + size body + 4) h1" "Mach (popped sv 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + C + 4 + size body + 4 + C) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i4, go_def, w5, p31, w6]
    apply reaches_rule2; rewrite [step_def, i5, go_def, f30]
    apply reaches_rule1 }
  { have e1 "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 0 = popped sv 0 (UPDATE k 0 (k v)) h1 0" { apply update_same; simp }
    have no0 "has sv 0 <=> F" { split { intro; absurd } { intro; absurd } }
    rewrite [e1, pop, no0, cond_false, update_at]; assumption }
  { unfold [abi_def]; intro1; intro1
    have range "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
    cases "y = 31"
    { have e "y = 31" { assumption }; rewrite [e, update_at] }
    { note e1 update_same "popped sv 0 (UPDATE k 0 (k v)) h1" "31" "r 31" "y"
      rewrite [e1, pop]
      note ur uo "y"
      cases "has sv y"
      { have yes "has sv y <=> T" { split { intro; simp } { intro; assumption } }
        rewrite [yes, cond_true, ur] }
      { have no "has sv y <=> F" { split { intro; absurd } { intro; absurd } }
        rewrite [no, cond_false]
        have n27 "~(y = 29)"
          { intro; have e "y = 29" { assumption }
            have hh "has sv y" { rewrite [e]; assumption }
            absurd }
        have nz "~(y = 0)" { intro; cases range >> arith }
        note e2 update_same "k" "0" "k v" "y"
        note e4 ro "y"
        have oo "outs sv y"
          { unfold [outs_def, outer_def]
            cases "y < 19"
            { right; left; split { cases range >> arith } { assumption } }
            { cases "y < 29"
              { left; conjs { arith } { assumption } { assumption } }
              { right; right; cases "y < 30"
                { have e "y = 29" { arith }
                  absurd }
                { right
                  cases "y < 31"
                  { have e "y = 30" { arith }
                    have hh "has sv y" { rewrite [e]; assumption }
                    absurd }
                  { cases range { left; split >> arith } { right; assumption } } } } } }
        note e3 ko "y"
        rewrite [e2, e3, e4] } } }
  { intro1; intro1
    have far "~(r 31 <= p + m /\ p < r 31)" { assumption }
    have e1 "h1 p = pushed sv 0 u h p"
      { apply mem
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd }
        { assumption }
        { intro
          have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
          absurd } }
    have e2 "pushed sv 0 u h p = h p"
      { apply out; cases "p < sp"
        { left; assumption }
        { right; cases "sp + 96 <= p"
          { assumption }
          { have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
            absurd } } }
    rewrite [e1, e2] }
qed

theorem func_direct_any_g: !sv C f q n m body (M:(num -> num) -> num -> bool) v Z.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 /\ (!p. tame (f p)) /\ installed (hfunc sv body v) f q /\ q + size (hfunc sv body v) < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==> !q. M r q ==> V q) /\
  (!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h))
        (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\
      (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\
      (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)) ==>
  meets f q m M Z
proof
  intro
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)" { assumption }
  have ins "installed (hfunc sv body v) f q" { assumption }
  have sz "q + size (hfunc sv body v) < WORD" { assumption }
  unfold_at ob [hfunc_same]; unfold_at ins [hfunc_same]; unfold_at sz [hfunc_same]
  apply func_frame_any_g "sv" "C" "f" "q" "n" "m" "body" "M" "v" "Z" "0"
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { arith }
  { simp }
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro
    have s0 "r 31 = sp + 96" { arith }
    obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)"
      { apply h13 "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
    exists "k" "z1" "w1" "h1"; conjs
    { assumption }
    { assumption }
    { assumption }
    { intro; have mm "!q. ~(sp <= q + n /\ q < sp) /\ ~M r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q" { assumption }
      apply mm >> assumption } }
qed

theorem hfunc_size: !sv body v. size (hfunc sv body v) = size body + 20 + 2 * clen sv
proof intro; rewrite [hfunc_same, gfunc_size] qed

theorem outs_trans: !(b:num -> num) (a:num -> num) c sv. (!y. outs sv y ==> a y = b y) /\ (!y. outs sv y ==> b y = c y) ==> !y. outs sv y ==> a y = c y
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have e1 "(a:num -> num) y = b y" { apply h1; assumption }
  have e2 "(b:num -> num) y = c y" { apply h2; assumption }
  rewrite [e1, e2]
qed

theorem outs_upd: !(b:num -> num) r i v sv. (!y. outs sv y ==> r y = b y) /\ ~outs sv i ==> !y. outs sv y ==> UPDATE r i v y = b y
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have ne "~(y = i)" { intro; have e "y = i" { assumption }; have ei "i = y" { rewrite [e] }; have o "outs sv i" { rewrite [ei]; assumption }; absurd }
  have e1 "UPDATE r i v y = (r:num -> num) y" { apply update_same; assumption }
  have e2 "(r:num -> num) y = b y" { apply h1; assumption }
  rewrite [e1, e2]
qed

theorem outs_refl: !(b:num -> num) sv. !y. outs sv y ==> b y = b y
proof intro; simp qed

theorem outs_low: !sv i. i < 16 ==> ~outs sv i
proof
  intro; intro
  have o "outs sv i" { assumption }
  unfold_at o [outs_def, outer_def]
  have dis "19 <= i /\ i < 29 /\ ~has sv i \/ 16 <= i /\ i < 19 \/ 29 <= i /\ i < 30 \/ 31 <= i /\ i < 64 \/ 192 <= i" { assumption }
  cases dis >> arith
qed

datatype areas = Open | Span num num areas;

primrec held:
  (!(p:num). held Open p <=> F) /\
  (!b n w p. held (Span b n w) p <=> (b <= p /\ p < b + n) \/ held w p);

define kept w (h1:num -> num) (h:num -> num) = !p. ~held w p ==> h1 p = h p;

define free w c m = !j. j < m ==> ~held w (c + j);

theorem held_here: !b n w p. b <= p ==> p < b + n ==> held (Span b n w) p
proof intro; rewrite [held_def]; left; split >> assumption qed

theorem held_next: !b n w p. held w p ==> held (Span b n w) p
proof intro; rewrite [held_def]; right; assumption qed

theorem kept_refl: !w (h:num -> num). kept w h h
proof intro; unfold [kept_def]; intro; simp qed

theorem kept_trans: !w (a:num -> num) (b:num -> num) (c:num -> num). kept w a b ==> kept w b c ==> kept w a c
proof
  intro; unfold_at h1 [kept_def]; unfold_at h2 [kept_def]; unfold [kept_def]; intro
  have x "a p = b p" { apply h1; assumption }
  have y "b p = c p" { apply h2; assumption }
  rewrite [x, y]
qed

theorem kept_upd: !w (h1:num -> num) (h:num -> num) a v. kept w h1 h ==> held w a ==> kept w (UPDATE h1 a v) h
proof
  intro; unfold_at h1 [kept_def]; unfold [kept_def]; intro
  have ne "~(p = a)" { intro; have x "held w p" { rewrite [h4]; assumption }; absurd }
  simp [update_same]; apply h1; assumption
qed

theorem kept_one: !b n (h1:num -> num) (h:num -> num). kept (Span b n Open) h1 h <=> (!p. ~(b <= p /\ p < b + n) ==> h1 p = h p)
proof intro; unfold [kept_def]; simp [held_def] qed

theorem kept_two: !b n b2 n2 (g:num -> num) (h:num -> num). kept (Span b n (Span b2 n2 Open)) g h <=> (!p. ~(b <= p /\ p < b + n) /\ ~(b2 <= p /\ p < b2 + n2) ==> g p = h p)
proof intro; unfold [kept_def]; simp [held_def, nnf_not_or] qed

theorem kept_none: !(h1:num -> num) (h:num -> num). kept Open h1 h <=> (!p. h1 p = h p)
proof intro; unfold [kept_def]; simp [held_def] qed

theorem free_open: !c m. free Open c m
proof intro; unfold [free_def]; intro1; intro1; simp [held_def] qed

theorem free_span: !b n w c m. (!i j. i < n ==> j < m ==> ~(b + i = c + j)) ==> free w c m ==> free (Span b n w) c m
proof
  intro; unfold_at h2 [free_def]; unfold [free_def]; intro1; intro1; rewrite [held_def]; intro
  have x "~held w (c + j)" { apply h2; assumption }
  cases h4
  { have e "c + j = b + DIFF (c + j) b" { apply diff_spec; arith }
    have d "~(b + DIFF (c + j) b = c + j)" { apply h1 >> arith }
    have e2 "b + DIFF (c + j) b = c + j" { arith }
    absurd }
  { absurd }
qed

theorem kept_read: !w (h1:num -> num) (h:num -> num) c m (v:num -> num).
  kept w h1 h ==> free w c m ==> (!i. i < m ==> h (c + i) = v i) ==> !i. i < m ==> h1 (c + i) = v i
proof
  intro; unfold_at h1 [kept_def]; unfold_at h2 [free_def]
  have s "h1 (c + i) = h (c + i)" { apply h1; apply h2; assumption }
  rewrite [s]; apply h3; assumption
qed

theorem store_load_bytes: !n (h:num -> num) (g:num -> num) a b j p pp.
  (!x. g x < 256) ==> j < n ==> p = a + j ==> pp = b + j ==> store n h a (load n g b) p = g pp
proof
  apply num_induct
  { intro; arith }
  { intro
    have sm "!x. (g:num -> num) x < 256" { assumption }
    have gb "(g:num -> num) b < 256" { apply sm }
    rewrite [load_def, store_def]
    have m "MOD (g b + 256 * load n g (b + 1)) 256 = g b"
      { apply arith_mod "g b + 256 * load n g (b + 1)" "256" "load n g (b + 1)" "g b" { arith } { assumption } }
    have d "DIV (g b + 256 * load n g (b + 1)) 256 = load n g (b + 1)"
      { apply arith_div "g b + 256 * load n g (b + 1)" "256" "load n g (b + 1)" "g b" { arith } { assumption } }
    rewrite [m, d]
    cases "j = 0"
    { have o "store n (UPDATE h a (g b)) (a + 1) (load n g (b + 1)) p = UPDATE h a (g b) p" { apply store_outside; left; arith }
      have e "p = (a:num)" { arith }
      have e2 "pp = (b:num)" { arith }
      rewrite [o]; rewrite [e, e2, update_at] }
    { have dj "j = 1 + DIFF j 1" { apply diff_spec; arith }
      apply h1 "UPDATE h a (g b)" "g" "a + 1" "b + 1" "DIFF j 1" "p" "pp" >> { assumption | arith } } }
qed

theorem store8_keep: !(h:num -> num) A val a x j. A = a + x ==> ~(x <= j /\ j < x + 8) ==> store 8 h A val (a + j) = h (a + j)
proof
  intro
  apply store_outside
  cases "j < x" { left; arith } { right; cases "j < x + 8" { have both "x <= j /\ j < x + 8" { split >> arith }; absurd } { arith } }
qed

theorem store8_frame: !(hh:num -> num) (g:num -> num) b n A val.
  (!p. ~(b <= p /\ p < b + n) ==> hh p = g p) ==> b <= A ==> A + 8 <= b + n ==>
  !p. ~(b <= p /\ p < b + n) ==> store 8 hh A val p = g p
proof
  intro
  have o "store 8 hh A val p = hh p"
    { apply store_outside; cases "p < A" { left; assumption } { right; cases "p < A + 8" { have both "b <= p /\ p < b + n" { split >> arith }; absurd } { arith } } }
  rewrite [o]; apply h1; assumption
qed

theorem wsub_back: !x y d. x = y + d ==> x < WORD ==> WSUB x d = y
proof
  intro
  have w "WSUB x d = DIFF x d" { apply wsub_diff >> arith }
  have ds "x = d + DIFF x d" { apply diff_spec; arith }
  rewrite [w]; arith
qed

theorem wsub_wrap: !x d. x < d ==> d <= WORD ==> WSUB x d = x + DIFF WORD d
proof
  intro
  have ds "WORD = d + DIFF WORD d" { apply diff_spec; assumption }
  unfold [WSUB_def]
  apply arith_mod "x + DIFF WORD d" "WORD" "0" "x + DIFF WORD d" { arith } { arith }
qed
