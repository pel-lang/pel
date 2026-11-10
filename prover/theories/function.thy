define frame_regs = (Spill 19 (Spill 20 (Spill 21 (Spill 22 (Spill 23 (Spill 24 (Spill 25 (Spill 26 (Spill 27 (Spill 28 (Spill 29 (Spill 30 Kept))))))))))));

define pfunc c v =
  Cons (Subsp 96) (scode frame_regs 0 (Cons (Adr 29 (64 + size (pcomp c)))
    (app (pcomp c) (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil)))))));

theorem size_scode: !m i rest. size (scode m i rest) = clen m + size rest
proof
  apply spills_induct
  { intro; simp [scode_def, clen_def] }
  { intro; rewrite [scode_def, clen_def, size_def, h1]; arith }
qed

theorem size_lcode: !m i rest. size (lcode m i rest) = clen m + size rest
proof
  apply spills_induct
  { intro; simp [lcode_def, clen_def] }
  { intro; rewrite [lcode_def, clen_def, size_def, h1]; arith }
qed

theorem frame_lens: clen frame_regs = 48 /\ slen frame_regs = 96 /\ ~has frame_regs 31
proof simp [frame_regs_def, clen_def, slen_def, has_def] qed

theorem pfunc_size: !c v. size (pfunc c v) = size (pcomp c) + 116
proof
  intro; unfold [pfunc_def]
  rewrite [size_def, size_scode, size_def, size_app, size_def, size_lcode, size_def, frame_lens]
  arith
qed

theorem frame_has: !y. 19 <= y /\ y < 30 ==> has frame_regs y
proof
  intro
  { cases "y < 20"
    { have e "y = 19" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 21"
    { have e "y = 20" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 22"
    { have e "y = 21" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 23"
    { have e "y = 22" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 24"
    { have e "y = 23" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 25"
    { have e "y = 24" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 26"
    { have e "y = 25" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 27"
    { have e "y = 26" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 28"
    { have e "y = 27" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 29"
    { have e "y = 28" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 30"
    { have e "y = 29" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { arith } } } } } } } } } } } }
qed

theorem frame_link: has frame_regs 30
proof simp [frame_regs_def, has_def] qed

theorem wsub_small: !a b s. a = s + b ==> a < WORD ==> WSUB a b = s
proof
  intro; unfold [WSUB_def]
  have le "b <= WORD" { arith [arith_zero_le] }
  note d diff_spec "WORD" "b"
  apply arith_mod "a + DIFF WORD b" "WORD" "1" "s" { arith } { arith }
qed

theorem align_down: !s. MOD (s + 96) 16 = 0 ==> MOD s 16 = 0
proof
  intro
  have pos "0 < 16" { simp }
  note d div_mod "s + 96" "16"
  have six "6 <= DIV (s + 96) 16" { arith }
  note e diff_spec "DIV (s + 96) 16" "6"
  apply arith_mod "s" "16" "DIFF (DIV (s + 96) 16) 6" "0" { arith } { simp }
qed

theorem stub_meets: !f q off t n M Z. f q = Branch off /\ WADD q off = t /\ meets f t n M Z ==>
  meets f q n M Z
proof
  intro
  have i1 "f q = Branch off" { assumption }
  have w "WADD q off = t" { assumption }
  have mt "meets f t n M Z" { assumption }
  unfold_at mt [meets_def]
  unfold [meets_def]; intro
  obtain "?k z1 c1 h1. reaches f R W (Mach r z c t h) (Mach k z1 c1 (r 30) h1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = h p)"
    { apply h4 >> assumption }
  exists "k" "z1" "c1" "h1"; conjs
  { apply reaches_rule2; rewrite [step_def, i1, go_def, w]; assumption }
  { assumption }
  { assumption }
  { assumption }
qed

theorem views_mono: !U V U1 V1 b l h g E a. views U V b l h E a /\
  (!q. U q ==> U1 q /\ g q = h q) /\ (!q. V q ==> V1 q) ==> views U1 V1 b l g E a
proof
  intro; unfold_at h1 [views_def, allowed_def, matches_def]
  have up "!q. U q ==> U1 q /\ (g:num -> num) q = h q" { assumption }
  have vp "!q. (V:num -> bool) q ==> V1 q" { assumption }
  have rds "!x i. readable E x /\ i < l x ==> (U:num -> bool) (b x + i)" { assumption }
  have wrs "!x i. E x = Unique /\ i < l x ==> (V:num -> bool) (b x + i)" { assumption }
  have mt "!x i. readable E x /\ i < l x ==> (a:num -> num -> num) x i = h (b x + i)" { assumption }
  unfold [views_def, allowed_def, matches_def]; conjs
  { assumption }
  { intro1; intro1; intro1
    have u "(U:num -> bool) (b x + i)" { apply rds; assumption }
    use up "b x + i"; assumption }
  { intro1; intro1; intro1
    have u "(V:num -> bool) (b x + i)" { apply wrs; assumption }
    apply vp; assumption }
  { intro1; intro1; intro1
    have u "(U:num -> bool) (b x + i)" { apply rds; assumption }
    have m "(a:num -> num -> num) x i = h (b x + i)" { apply mt; assumption }
    use up "b x + i"
    have e "(g:num -> num) (b x + i) = h (b x + i)" { simp }
    rewrite [m, e] }
  { assumption }
qed

theorem owned_safe: !U V b l h E a q. views U V b l h E a /\ owned E l b q ==> V q
proof
  intro; unfold_at h1 [views_def, allowed_def]; unfold_at h2 [owned_def]
  have wrs "!x i. E x = Unique /\ i < l x ==> (V:num -> bool) (b x + i)" { assumption }
  have e "q = (b:num -> num) x + i" { assumption }
  rewrite [e]; apply wrs >> assumption
qed

define after E (r:num -> num) (Q:num -> (num -> num) -> bool) v d = !h1. matches E (lens r) d r h1 ==> Q v h1;

theorem func_meets: !f q n m code E S v N Z Y.
  m = n + 96 /\ (!p. tame (f p)) /\ layout S /\ scalar S v /\ (!x. S x ==> ~(E x = Dead)) /\
  installed code f q /\ q + size code < WORD /\ meets f (q + size code) n N Y /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==>
    ?c a. pfunc c v = code /\ pcheck c E /\ pfits c S /\ linked c N Y S E /\
      wpp c (\s l d. after E r Q ((s:num -> num) v) d) r (lens r) a /\ views U V r (lens r) h E a) ==>
  meets f q m (\r. owned E (lens r) r) Z
proof
  intro; unfold [meets_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have give "!U V r h Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q ==> ?c a. pfunc c v = code /\ pcheck c E /\ pfits c S /\ linked c N Y S E /\ wpp c (\s l d. after E r Q ((s:num -> num) v) d) r (lens r) a /\ views U V r (lens r) h E a" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r m) (safe W r m) r h Q" { assumption }
  have fn "fine r h" { assumption }
  obtain "?c a. pfunc c v = code /\ pcheck c E /\ pfits c S /\ linked c N Y S E /\ wpp c (\s l d. after E r Q ((s:num -> num) v) d) r (lens r) a /\ views (safe R r m) (safe W r m) r (lens r) h E a"
    { apply give >> assumption }
  clear give zz
  have vw0 "views (safe R r m) (safe W r m) r (lens r) h E a" { assumption }
  have ow "!q. owned E (lens r) r q ==> ~(r 31 <= q + m /\ q < r 31)"
    { intro1; intro1
      have sw "safe W r m q'" { apply owned_safe "safe R r m" "safe W r m" "r" "lens r" "h" "E" "a" >> assumption }
      unfold_at sw [safe_def]; assumption }
  have fc "pfunc c' v = code" { assumption }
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
  have total "size code = size (pcomp c') + 116" { note t pfunc_size "c'" "v"; unfold_at t [fc]; assumption }
  have code0 "installed (pfunc c' v) f q" { rewrite [fc]; assumption }
  unfold_at code0 [pfunc_def, installed_def]
  have i1 "f q = Subsp 96" { assumption }
  have c1 "installed (scode frame_regs 0 (Cons (Adr 29 (64 + size (pcomp c'))) (app (pcomp c') (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil))))))) f (q + 4)" { assumption }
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
  have s1 "reaches f R W (Mach u z c (q + 4) h) (Mach u z c (q + 4 + clen frame_regs) (pushed frame_regs 0 u h)) /\ installed (Cons (Adr 29 (64 + size (pcomp c'))) (app (pcomp c') (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil)))))) f (q + 4 + clen frame_regs)"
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
  have i2 "f (q + 4 + 48) = Adr 29 (64 + size (pcomp c'))" { assumption }
  have c2 "installed (pcomp c') f (q + 4 + 48 + 4)" { assumption }
  have i3 "f (q + 4 + 48 + 4 + size (pcomp c')) = Mov 0 v" { assumption }
  have c3 "installed (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil))) f (q + 4 + 48 + 4 + size (pcomp c') + 4)" { assumption }
  have w2 "WADD (q + 4 + 48) 4 = q + 4 + 48 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (q + 4 + 48) (64 + size (pcomp c')) = q + size code" { apply wadd_small { arith } { assumption } }
  have enter "reaches f R W (Mach r z c q h) (Mach (UPDATE u 29 (q + size code)) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h))"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, sub, back]
      apply reaches_trans "f" "R" "W" "Mach u z c (q + 4) h" "Mach u z c (q + 4 + 48) (pushed frame_regs 0 u h)" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, w3]
      apply reaches_rule1 }
  have r31 "UPDATE u 29 (q + size code) 31 = sp"
    { have e "UPDATE u 29 (q + size code) 31 = u 31" { apply update_same; simp }
      rewrite [e, u31] }
  have r27 "UPDATE u 29 (q + size code) 29 = q + size code" { rewrite [update_at] }
  have ro "!y. ~(y = 29) /\ ~(y = 31) ==> UPDATE u 29 (q + size code) y = r y"
    { intro; note e update_same "u" "29" "q + size code" "y"; note g uo "y"; rewrite [e, g] }
  have held "slots frame_regs 0 u (pushed frame_regs 0 u h) (u 31)" { apply slots_pushed; assumption }
  unfold_at held [u31]
  have slot0 "slots frame_regs 0 u (pushed frame_regs 0 u h) sp" { assumption }
  have out "!x. x < sp \/ sp + 96 <= x ==> pushed frame_regs 0 u h x = h x"
    { intro1; intro1
      have side "x < sp \/ sp + 96 <= x" { assumption }
      apply pushed_outside; rewrite [u31, sl]
      cases side { left; arith } { right; arith } }
  note fin reach_fine "f" "R" "W" "r" "z" "c" "q" "h" "UPDATE u 29 (q + size code)" "z" "c" "q + 4 + 48 + 4" "pushed frame_regs 0 u h"
  have start "ready f R W n N Y S E (lens r) a r (UPDATE u 29 (q + size code)) r (pushed frame_regs 0 u h)"
    { unfold [ready_def]; conjs
      { assumption }
      { unfold [stack_def, r31]; conjs
        { assumption }
        { arith }
        { intro1; intro1
          have x1 "r 31 <= q' + m" { arith }
          have x2 "q' < r 31" { arith }
          use area "q'"; split >> assumption } }
      { rewrite [r27]; assumption }
      { apply agree_low "S" "UPDATE u 29 (q + size code)" "r"
        { intro; apply ro { intro; arith } { intro; arith } }
        { apply agree_start; assumption } }
      { apply views_mono "safe R r m" "safe W r m" "safe R (UPDATE u 29 (q + size code)) n" "safe W (UPDATE u 29 (q + size code)) n" "r" "lens r" "h" "pushed frame_regs 0 u h" { assumption }
        { intro1; unfold [safe_def, r31]; intro1
          have rq "(R:num -> bool) q'" { assumption }
          have far "~(r 31 <= q' + m /\ q' < r 31)" { assumption }
          conjs
          { assumption }
          { intro
            have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
            absurd }
          { apply out; cases "q' < sp"
            { left; assumption }
            { right; cases "sp + 96 <= q'"
              { assumption }
              { have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
                absurd } } } }
        { intro1; unfold [safe_def, r31]; intro1
          have far "~(r 31 <= q' + m /\ q' < r 31)" { assumption }
          split
          { assumption }
          { intro
            have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
            absurd } } } }
  note body prog_correct "c'" "f" "R" "W" "n" "N" "Y" "S" "E" "lens r" "a" "r" "(\s l d. after E r Q ((s:num -> num) v) d)" "r" "q + 4 + 48 + 4" "q + 4 + 48 + 4 + size (pcomp c')" "UPDATE u 29 (q + size code)" "z" "c" "pushed frame_regs 0 u h"
  obtain "?k z1 w1 h1 t a1. reaches f R W (Mach (UPDATE u 29 (q + size code)) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)) (Mach k z1 w1 (q + 4 + 48 + 4 + size (pcomp c')) h1) /\ after E r Q ((t:num -> num) v) a1 /\ ready f R W n N Y S E (lens r) a1 r k t h1 /\ moves_on n (owned E (lens r) r) (UPDATE u 29 (q + size code)) (pushed frame_regs 0 u h) k h1"
    { apply body >> assumption | simp | arith }
  have pq "!h2. matches E (lens r) a1 r h2 ==> Q ((t:num -> num) v) h2"
    { have aq "after E r Q ((t:num -> num) v) a1" { assumption }; unfold_at aq [after_def]; assumption }
  have rk "ready f R W n N Y S E (lens r) a1 r k t h1" { assumption }
  unfold_at rk [ready_def]
  have vk "views (safe R k n) (safe W k n) r (lens r) h1 E a1" { assumption }
  unfold_at vk [views_def]
  have qq "Q ((t:num -> num) v) h1" { apply pq; assumption }
  note kv agree_var "S" "k" "t" "lens r" "r" "v"
  have on "moves_on n (owned E (lens r) r) (UPDATE u 29 (q + size code)) (pushed frame_regs 0 u h) k h1" { assumption }
  unfold_at on [moves_on_def, r31]
  have ko "!y. outer y ==> k y = UPDATE u 29 (q + size code) y" { assumption }
  have mem "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed frame_regs 0 u h q" { assumption }
  have k31 "k 31 = sp"
    { have e "k 31 = UPDATE u 29 (q + size code) 31" { apply ko; simp [outer_sp] }
      rewrite [e, r31] }
  have slot1 "slots frame_regs 0 u h1 sp"
    { apply slots_same "frame_regs" "0" "u" "h1" "pushed frame_regs 0 u h" "sp" { assumption }
      { intro1; intro1; apply mem
        { intro; arith }
        { intro; note o ow "q'"
          have yes "r 31 <= q' + m /\ q' < r 31" { split >> arith }
          absurd } } }
  have v31 "UPDATE k 0 (t v) 31 = sp"
    { have e "UPDATE k 0 ((t:num -> num) v) 31 = k 31" { apply update_same; simp }
      rewrite [e, k31] }
  have w4 "WADD (q + 4 + 48 + 4 + size (pcomp c')) 4 = q + 4 + 48 + 4 + size (pcomp c') + 4" { apply wadd_small { simp } { arith } }
  have s3 "reaches f R W (Mach (UPDATE k 0 (t v)) z1 w1 (q + 4 + 48 + 4 + size (pcomp c') + 4) h1) (Mach (popped frame_regs 0 (UPDATE k 0 (t v)) h1) z1 w1 (q + 4 + 48 + 4 + size (pcomp c') + 4 + clen frame_regs) h1) /\ installed (Cons (Addsp 96) (Cons Ret Nil)) f (q + 4 + 48 + 4 + size (pcomp c') + 4 + clen frame_regs)"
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
  have i4 "f (q + 4 + 48 + 4 + size (pcomp c') + 4 + 48) = Addsp 96" { assumption }
  have i5 "f (q + 4 + 48 + 4 + size (pcomp c') + 4 + 48 + 4) = Ret" { assumption }
  have w5 "WADD (q + 4 + 48 + 4 + size (pcomp c') + 4 + 48) 4 = q + 4 + 48 + 4 + size (pcomp c') + 4 + 48 + 4" { apply wadd_small { simp } { arith } }
  have pop "!y. popped frame_regs 0 (UPDATE k 0 (t v)) h1 y = (if has frame_regs y then u y else UPDATE k 0 (t v) y)"
    { intro; apply popped_at { rewrite [v31]; assumption } { assumption } }
  have yes30 "has frame_regs 30 <=> T" { simp [frame_link] }
  have no31 "has frame_regs 31 <=> F" { simp [frame_lens] }
  have p31 "popped frame_regs 0 (UPDATE k 0 (t v)) h1 31 = sp" { rewrite [pop, no31, cond_false, v31] }
  have p30 "popped frame_regs 0 (UPDATE k 0 (t v)) h1 30 = r 30"
    { have e "u 30 = (r:num -> num) 30" { apply uo; simp }
      rewrite [pop, yes30, cond_true, e] }
  have w6 "WADD sp 96 = r 31" { apply wadd_small { arith } { assumption } }
  have f30 "UPDATE (popped frame_regs 0 (UPDATE k 0 (t v)) h1) 31 (r 31) 30 = r 30"
    { have e "UPDATE (popped frame_regs 0 (UPDATE k 0 (t v)) h1) 31 (r 31) 30 = popped frame_regs 0 (UPDATE k 0 (t v)) h1 30" { apply update_same; simp }
      rewrite [e, p30] }
  exists "UPDATE (popped frame_regs 0 (UPDATE k 0 (t v)) h1) 31 (r 31)" "z1" "w1" "h1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c q h" "Mach (UPDATE u 29 (q + size code)) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" { assumption }
    apply reaches_trans "f" "R" "W" "Mach (UPDATE u 29 (q + size code)) z c (q + 4 + 48 + 4) (pushed frame_regs 0 u h)" "Mach k z1 w1 (q + 4 + 48 + 4 + size (pcomp c')) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i3, go_def, w4, kv]
    apply reaches_trans "f" "R" "W" "Mach (UPDATE k 0 (t v)) z1 w1 (q + 4 + 48 + 4 + size (pcomp c') + 4) h1" "Mach (popped frame_regs 0 (UPDATE k 0 (t v)) h1) z1 w1 (q + 4 + 48 + 4 + size (pcomp c') + 4 + 48) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i4, go_def, w5, p31, w6]
    apply reaches_rule2; rewrite [step_def, i5, go_def, f30]
    apply reaches_rule1 }
  { have e1 "UPDATE (popped frame_regs 0 (UPDATE k 0 (t v)) h1) 31 (r 31) 0 = popped frame_regs 0 (UPDATE k 0 (t v)) h1 0" { apply update_same; simp }
    have no0 "has frame_regs 0 <=> F" { simp [frame_regs_def, has_def] }
    rewrite [e1, pop, no0, cond_false, update_at]; assumption }
  { unfold [abi_def]; intro1; intro1
    have range "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
    cases "y = 31"
    { have e "y = 31" { assumption }; rewrite [e, update_at] }
    { note e1 update_same "popped frame_regs 0 (UPDATE k 0 (t v)) h1" "31" "r 31" "y"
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
        note e2 update_same "k" "0" "(t:num -> num) v" "y"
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
