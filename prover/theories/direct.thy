theorem reach_go: !f R W r z c p h (P:mach -> bool).
  (?u. reaches f R W (go (f p) R W r z c p h) u /\ P u) ==> ?u. reaches f R W (Mach r z c p h) u /\ P u
proof
  intro
  exists "u"
  split
  { apply reaches_rule2; simp [step_def]; assumption }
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
  intro; unfold [meets_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have own0 "!U V r h Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q ==> !q. owned E (lens r) r q ==> V q" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q" { assumption }
  have fn "fine r h" { assumption }
  have ow "!q. owned E (lens r) r q ==> ~(r 31 <= q + m /\ q < r 31)"
    { intro1; intro1
      have sw "safe W r m q'" { apply own0 "safe R r m" "safe W r m" "r" "h" "Q" >> assumption }
      unfold_at sw [safe_def]; assumption }
  have big "m = n + 96" { assumption }
  have st "stack R W r m" { assumption }
  unfold_at st [stack_def]
  have al "MOD (r 31) 16 = 0" { assumption }
  have enough "m <= r 31" { assumption }
  have area "!q. r 31 <= q + m /\ q < r 31 ==> (R:num -> bool) q /\ (W:num -> bool) q" { assumption }
  have words "!y. r y < WORD" { unfold_at fn [fine_def]; assumption }
  note top words "31"
  have le96 "96 <= r 31" { arith }
  note df diff_spec "r 31" "96"
  obtain "?sp. r 31 = sp + 96" { exists "DIFF (r 31) 96"; arith }
  have spd "r 31 = sp + 96" { assumption }
  have al2 "MOD sp 16 = 0" { apply align_down; have t "MOD (r 31) 16 = 0" { assumption }; unfold_at t [spd]; assumption }
  have sub "WSUB (r 31) 96 = sp" { apply wsub_small >> assumption }
  have total "size (dfunc body v) = size body + 116" { apply dfunc_size }
  have code0 "installed (dfunc body v) f q" { assumption }
  unfold_at code0 [dfunc_def, installed_def]
  have i1 "f q = Subsp 96" { assumption }
  have c1 "installed (scode frame_regs 0 (Cons (Adr 29 (64 + size body)) (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil))))))) f (q + 4)" { assumption }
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
  have s1 "reaches f R W (Mach u z c (q + 4) h) (Mach u z c (q + 4 + clen frame_regs) (pushed frame_regs 0 u h)) /\ installed (Cons (Adr 29 (64 + size body)) (app body (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil)))))) f (q + 4 + clen frame_regs)"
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
  have c3 "installed (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil))) f (q + 4 + 48 + 4 + size body + 4)" { assumption }
  have w2 "WADD (q + 4 + 48) 4 = q + 4 + 48 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (q + 4 + 48) (64 + size body) = q + size (dfunc body v)" { apply wadd_small { arith } { assumption } }
  have enter "reaches f R W (Mach r z c q h) (Mach (UPDATE u 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h))"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, sub, back]
      apply reaches_trans "f" "R" "W" "Mach u z c (q + 4) h" "Mach u z c (q + 4 + 48) (pushed frame_regs 0 u h)" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, w3]
      apply reaches_rule1 }
  have r31 "UPDATE u 29 (q + size (dfunc body v)) 31 = sp"
    { have e "UPDATE u 29 (q + size (dfunc body v)) 31 = u 31" { apply update_same; simp }
      rewrite [e, u31] }
  have r27 "UPDATE u 29 (q + size (dfunc body v)) 29 = q + size (dfunc body v)" { rewrite [update_at] }
  have ro "!y. ~(y = 29) /\ ~(y = 31) ==> UPDATE u 29 (q + size (dfunc body v)) y = r y"
    { intro; note e update_same "u" "29" "q + size (dfunc body v)" "y"; note g uo "y"; rewrite [e, g] }
  have held "slots frame_regs 0 u (pushed frame_regs 0 u h) (u 31)" { apply slots_pushed; assumption }
  unfold_at held [u31]
  have slot0 "slots frame_regs 0 u (pushed frame_regs 0 u h) sp" { assumption }
  have out "!x. x < sp \/ sp + 96 <= x ==> pushed frame_regs 0 u h x = h x"
    { intro1; intro1
      have side "x < sp \/ sp + 96 <= x" { assumption }
      apply pushed_outside; rewrite [u31, sl]
      cases side { left; arith } { right; arith } }
  have fk "fine (UPDATE u 29 (q + size (dfunc body v))) (pushed frame_regs 0 u h)"
    { apply reach_fine "f" "R" "W" "r" "z" "c" "q" "h" "UPDATE u 29 (q + size (dfunc body v))" "z" "c" "q + 4 + 48 + 4" "pushed frame_regs 0 u h" >> assumption }
  have sk "stack R W (UPDATE u 29 (q + size (dfunc body v))) n"
    { unfold [stack_def, r31]; conjs
      { assumption }
      { arith }
      { intro1; intro1
        have x1 "r 31 <= q' + m" { arith }
        have x2 "q' < r 31" { arith }
        use area "q'"; split >> assumption } }
  have fk2 "fine (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) (pushed frame_regs 0 (UPDATE r 31 sp) h)" { rewrite [back]; assumption }
  have sk2 "stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) n" { rewrite [back]; assumption }
  have endw "q + 4 + 48 + 4 + size body < WORD" { arith }
  have out2 "!x. x < sp \/ sp + 96 <= x ==> pushed frame_regs 0 (UPDATE r 31 sp) h x = h x" { rewrite [back]; assumption }
  have ob "!R W r z c h (Q:num -> (num -> num) -> bool) sp. fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) (pushed frame_regs 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed frame_regs 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + 48 + 4) /\ q + 4 + 48 + 4 + size body < WORD ==> ?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)" { assumption }
  obtain "?k z1 w1 h1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 (UPDATE r 31 sp) h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1) /\ Q (k v) h1 /\ (!y. outer y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (dfunc body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 (UPDATE r 31 sp) h q)"
    { apply ob "R" "W" "r" "z" "c" "h" "Q" "sp" >> assumption }
  have qq "Q (k v) h1" { assumption }
  have rb "reaches f R W (Mach (UPDATE u 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1)" { rewrite [ud]; assumption }
  have ko "!y. outer y ==> k y = UPDATE u 29 (q + size (dfunc body v)) y" { rewrite [ud]; assumption }
  have mem "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 u h q" { rewrite [ud]; assumption }
  have k31 "k 31 = sp"
    { have e "k 31 = UPDATE u 29 (q + size (dfunc body v)) 31" { apply ko; simp [outer_sp] }
      rewrite [e, r31] }
  have slot1 "slots frame_regs 0 u h1 sp"
    { apply slots_same "frame_regs" "0" "u" "h1" "pushed frame_regs 0 u h" "sp" { assumption }
      { intro1; intro1; apply mem
        { intro; arith }
        { intro; note o ow "q'"
          have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
          absurd } } }
  have v31 "UPDATE k 0 (k v) 31 = sp"
    { have e "UPDATE k 0 (k v) 31 = k 31" { apply update_same; simp }
      rewrite [e, k31] }
  have w4 "WADD (q + 4 + 48 + 4 + size body) 4 = q + 4 + 48 + 4 + size body + 4" { apply wadd_small { simp } { arith } }
  have s3 "reaches f R W (Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + 48 + 4 + size body + 4) h1) (Mach (popped frame_regs 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + 48 + 4 + size body + 4 + clen frame_regs) h1) /\ installed (Cons (Addsp 96) (Cons Ret Nil)) f (q + 4 + 48 + 4 + size body + 4 + clen frame_regs)"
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
  have i4 "f (q + 4 + 48 + 4 + size body + 4 + 48) = Addsp 96" { assumption }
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
  have w6 "WADD sp 96 = r 31" { apply wadd_small { arith } { assumption } }
  have f30 "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = r 30"
    { have e "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 30 = popped frame_regs 0 (UPDATE k 0 (k v)) h1 30" { apply update_same; simp }
      rewrite [e, p30] }
  exists "UPDATE (popped frame_regs 0 (UPDATE k 0 (k v)) h1) 31 (r 31)" "z1" "w1" "h1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c q h" "Mach (UPDATE u 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" { assumption }
    apply reaches_trans "f" "R" "W" "Mach (UPDATE u 29 (q + size (dfunc body v))) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" "Mach k z1 w1 (q + 4 + 48 + 4 + size body) h1" { assumption }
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
        { assumption } }
    have e2 "pushed frame_regs 0 u h p = h p"
      { apply out; cases "p < sp"
        { left; assumption }
        { right; cases "sp + 96 <= p"
          { assumption }
          { have yes "r 31 <= p + m /\ p < r 31" { split >> arith }
            absurd } } }
    rewrite [e1, e2] }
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
