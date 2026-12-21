theorem treaches_more: !R W a b s t. treaches R W a b s t ==> !s1 t1. tnext s R W t s1 t1 ==> treaches R W a b s1 t1
proof
  apply treaches_induct
  { intro; apply treaches_rule2 "R" "W" "s" "t" "s1" "t1" "s1" "t1" >> { assumption | { apply treaches_rule1 } } }
  { intro; apply treaches_rule2 "R" "W" "s" "t" "s1" "t1" "s1'" "t1'" >> { assumption | { apply h2; assumption } } }
qed

theorem runs_then_traces: !R W s u (Ok:trace -> bool) t0.
  runs R W s u ==> Ok t0 ==> (!s2 t2. treaches R W u t0 s2 t2 ==> Ok t2) ==>
  !s2 t2. treaches R W s t0 s2 t2 ==> Ok t2
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro
  have ru "runs R W s u" { assumption }
  have ok0 "(Ok:trace -> bool) t0" { assumption }
  have rest "!s2 t2. treaches R W u t0 s2 t2 ==> (Ok:trace -> bool) t2" { assumption }
  have keep "!a b a2 b2. treaches R W a b a2 b2 ==> ((b = t0 /\ runs R W a u) \/ treaches R W u t0 a b) ==> ((b2 = t0 /\ runs R W a2 u) \/ treaches R W u t0 a2 b2)"
    { apply treaches_keeps "R" "W" "\a b. (b = t0 /\ runs R W a u) \/ treaches R W u t0 a b"
      intro
      have tn "tnext s' R W t s1 t1" { assumption }
      have d "(t = t0 /\ runs R W s' u) \/ treaches R W u t0 s' t" { assumption }
      cases d
      { have te "t = t0" { assumption }
        have r1 "runs R W s' u" { assumption }
        use mach_cases "s'"
        have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
        unfold_at r1 [se]
        have bk "u = Mach x0 x1 x2 x3 x4 x5 x6 \/ runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { apply runs_back; assumption }
        have here "u = Mach x0 x1 x2 x3 x4 x5 x6 ==> treaches R W u t0 s1 t1"
          { intro; have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
            have t2 "tnext s' R W t s1 t1" { assumption }
            unfold_at t2 [se, te]
            rewrite [ue]
            apply treaches_rule2 "R" "W" "Mach x0 x1 x2 x3 x4 x5 x6" "t0" "s1" "t1" "s1" "t1" >> { assumption | { apply treaches_rule1 } } }
        cases "svc x4 x3"
        { have st "dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W = Mach x0 x1 x2 x3 x4 x5 x6" { apply svc_stuck; assumption }
          have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { apply runs_stuck "R" "W" >> assumption }
          right; apply here; assumption }
        { cases bk
          { right; apply here; assumption }
          { have r2 "runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { assumption }
            unfold_at r2 [dstep_def]
            have t2 "tnext s' R W t s1 t1" { assumption }
            unfold_at t2 [se]
            have nx "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t1 = t"
              { note w tnext_nosvc "x0" "x1" "x2" "x3" "x4" "R" "W" "t" "s1" "t1" "x5" "x6"
                have w2 "tnext (Mach x0 x1 x2 x3 x4 x5 x6) R W t s1 t1 <=> s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t1 = t" { apply w; assumption }
                have tt "tnext (Mach x0 x1 x2 x3 x4 x5 x6) R W t s1 t1" { assumption }
                unfold_at tt [w2]; split >> assumption }
            cases nx
            have e1 "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6" { assumption }
            have e2 "t1 = t" { assumption }
            left; rewrite [e1, e2]; split >> assumption } } }
      { right; apply treaches_more "R" "W" "u" "t0" "s'" "t" >> assumption } }
  intro
  have fin "(t2 = t0 /\ runs R W s2 u) \/ treaches R W u t0 s2 t2"
    { apply keep "s" "t0" "s2" "t2" { assumption } { left; split { simp } { assumption } } }
  cases fin
  { have e "t2 = t0" { assumption }; rewrite [e]; assumption }
  { apply rest "s2"; assumption }
qed

theorem exit2_traces: !R W (Ok:trace -> bool) k z c pc h nf vf.
  svc h pc /\ k 8 = 93 /\ k 0 = 2 /\ Ok Quiet /\ Ok (Exit 2 Quiet) ==>
  !s2 t2. treaches R W (Mach k z c pc h nf vf) Quiet s2 t2 ==> Ok t2
proof
  intro
  have keep "!a b a2 b2. treaches R W a b a2 b2 ==> (a = Mach k z c pc h nf vf /\ (b = Quiet \/ b = Exit 2 Quiet)) ==> (a2 = Mach k z c pc h nf vf /\ (b2 = Quiet \/ b2 = Exit 2 Quiet))"
    { apply treaches_keeps "R" "W" "\a b. a = Mach k z c pc h nf vf /\ (b = Quiet \/ b = Exit 2 Quiet)"
      intro
      have se "s = Mach k z c pc h nf vf" { assumption }
      have tc "t = Quiet \/ t = Exit 2 Quiet" { assumption }
      have tn "tnext s R W t s1 t1" { assumption }
      unfold_at tn [se, tnext_def]
      have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
      cases way
      { absurd }
      { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
      { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
      { have d "k 8 = 63 \/ k 8 = 64" { assumption }; cases d { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd } { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd } }
      { have s1e "s1 = Mach k z c pc h nf vf" { assumption }
        have t1e "t1 = Exit (k 0) t" { assumption }
        have nc "~closed t" { assumption }
        have k0 "k 0 = 2" { assumption }
        cases tc
        { have te "t = Quiet" { assumption }; split { assumption } { right; rewrite [t1e, te, k0] } }
        { have te "t = Exit 2 Quiet" { assumption }; have cl "closed t" { rewrite [te]; simp [closed_def] }; absurd } }
      { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; absurd } }
  intro
  have fin "s2 = Mach k z c pc h nf vf /\ (t2 = Quiet \/ t2 = Exit 2 Quiet)"
    { apply keep "Mach k z c pc h nf vf" "Quiet" "s2" "t2" >> { assumption | simp | { left; simp } } }
  cases fin
  have tc "t2 = Quiet \/ t2 = Exit 2 Quiet" { assumption }
  cases tc
  { have e "t2 = Quiet" { assumption }; rewrite [e]; assumption }
  { have e "t2 = Exit 2 Quiet" { assumption }; rewrite [e]; assumption }
qed

theorem argsize_exists: ?g. (!(len:num -> num). g 0 len = 0) /\ (!n len. g (SUC n) len = g n len + (len n + 1))
proof
  use num_rec "\(len:num -> num). 0" "\(g:(num -> num) -> num) (n:num) len. g len + (len n + 1)"
  exists "g"; split >> intro >> simp
qed

specify argsize_def argsize argsize_exists;

theorem argsize_next: !k (len:num -> num). argsize (k + 1) len = argsize k len + (len k + 1)
proof
  intro; have e "k + 1 = SUC k" { arith }; rewrite [e, argsize_def]
qed

theorem argsize_mono: !d k (len:num -> num). argsize k len <= argsize (k + d) len
proof
  apply num_induct
  { intro; have e "k + 0 = k" { arith }; rewrite [e]; arith }
  { intro; have e "k + SUC n = SUC (k + n)" { arith }; rewrite [e, argsize_def]; have i "argsize k len <= argsize (k + n) len" { apply h1 }; arith }
qed

theorem argsize_below: !k m (len:num -> num). k < m ==> argsize k len + len k + 1 <= argsize m len
proof
  intro
  note ds diff_spec "m" "k + 1"
  have me "m = k + 1 + DIFF m (k + 1)" { apply ds; arith }
  have mo "argsize (k + 1) len <= argsize (k + 1 + DIFF m (k + 1)) len" { apply argsize_mono }
  have nx "argsize (k + 1) len = argsize k len + (len k + 1)" { apply argsize_next }
  have fin "argsize k len + len k + 1 <= argsize (k + 1 + DIFF m (k + 1)) len" { arith }
  have back "argsize (k + 1 + DIFF m (k + 1)) len = argsize m len" { have e2 "k + 1 + DIFF m (k + 1) = m" { arith }; rewrite [e2] }
  arith
qed

theorem updb_small: !(h:num -> num) a v. v < 256 ==> (!q. h q < 256) ==> !q. UPDATE h a v q < 256
proof intro; unfold [UPDATE_def]; cases "q = (a:num)" >> simp qed

theorem updb_frame: !(g:num -> num) (h:num -> num) (W:num -> bool) a v. W a ==> (!q. ~W q ==> g q = h q) ==> !q. ~W q ==> UPDATE g a v q = h q
proof
  intro
  have ne "~(q = a)" { intro; have e "q = (a:num)" { assumption }; have w "(W:num -> bool) q" { rewrite [e]; assumption }; absurd }
  simp [update_same]; apply h2; assumption
qed

theorem fill_old: !(g:num -> num) (h:num -> num) A (len:num -> num) (ptr:num -> num) kk a v.
  (!i. i < kk ==> !j. j <= len i ==> g (A + (argsize i len + j)) = h (ptr i + j)) ==> argsize kk len <= a ==>
  !i. i < kk ==> !j. j <= len i ==> UPDATE g (A + a) v (A + (argsize i len + j)) = h (ptr i + j)
proof
  intro
  have b "argsize i len + len i + 1 <= argsize kk len" { apply argsize_below; assumption }
  have ne "~(A + (argsize i len + j) = A + a)" { intro; arith }
  simp [update_same]; apply h1 >> assumption
qed

theorem fill_cur: !(g:num -> num) (h:num -> num) A base pt j0 v.
  (!j. j < j0 ==> g (A + (base + j)) = h (pt + j)) ==> v = h (pt + j0) ==>
  !j. j < j0 + 1 ==> UPDATE g (A + (base + j0)) v (A + (base + j)) = h (pt + j)
proof
  intro
  cases "j < j0"
  { have ne "~(A + (base + j) = A + (base + j0))" { intro; arith }
    simp [update_same]; apply h1; assumption }
  { have e "j = j0" { arith }
    rewrite [e, update_at]; assumption }
qed

theorem fill_done: !(g:num -> num) (h:num -> num) A (len:num -> num) (ptr:num -> num) kk.
  (!i. i < kk ==> !j. j <= len i ==> g (A + (argsize i len + j)) = h (ptr i + j)) ==>
  (!j. j < len kk + 1 ==> g (A + (argsize kk len + j)) = h (ptr kk + j)) ==>
  !i. i < kk + 1 ==> !j. j <= len i ==> g (A + (argsize i len + j)) = h (ptr i + j)
proof
  intro
  cases "i < kk"
  { apply h1 >> assumption }
  { have e "i = kk" { arith }
    rewrite [e]; apply h2; have jj "j <= len kk" { have x "j <= len i" { assumption }; unfold_at x [e]; assumption }; arith }
qed

define cstr (h:num -> num) a l = ((!j. j < l ==> ~(h (a + j) = 0)) /\ h (a + l) = 0);

define entry_args (R:num -> bool) (W:num -> bool) (h:num -> num) sp argc (ptr:num -> num) (len:num -> num) =
  (MOD sp 16 = 0 /\ sp + 8 * argc + 16 < WORD /\ load 8 h sp = argc /\
   (!j. j < 8 * argc + 8 ==> R (sp + j) /\ ~W (sp + j)) /\
   (!i. i < argc ==> load 8 h (sp + 8 + 8 * i) = ptr i /\ ptr i + len i < WORD /\ cstr h (ptr i) (len i) /\
      (!j. j <= len i ==> R (ptr i + j) /\ ~W (ptr i + j))));

define start_argv offa =
  Cons (Movz 21 1024) (Cons (Mul 21 21 21) (Cons (Adr 2 offa) (Cons (Add 2 2 21) (Cons (Ldrx 25 0) (Cons (Spadd 26 8) (Cons (Movz 3 0) (Cons (Movz 27 0)
  (Cons (Cmp 27 25) (Cons (Bhs 64) (Cons (Ldrq 9 26 27) (Cons (Movz 10 0)
  (Cons (Cmp 3 21) (Cons (Bhs 36) (Cons (Ldrb 11 9 10) (Cons (Strb 11 2 3) (Cons (Addi 3 3 1) (Cons (Addi 10 10 1)
  (Cons (Cbz 11 8) (Cons (Branch 18446744073709551588)
  (Cons (Addi 27 27 1) (Cons (Branch 18446744073709551564)
  (Cons (Movz 0 2) (Cons (Movz 8 93) (Cons Undefined Nil))))))))))))))))))))))));

theorem argv_first: !f R W p offa B A (r:num -> num) z c h nf vf argc (ptr:num -> num) (len:num -> num).
  installed (start_argv offa) f p /\ p + 104 < WORD /\ (!y. r y < WORD) /\ (!q. h q < 256) /\ WADD (p + 8) offa = B /\ B + 1048576 = A /\ A + 1048576 < WORD /\
  (!i. i < 1048576 ==> W (A + i)) /\
  entry_args R W h (r 31) argc ptr len ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\ at u (\k z1 c1 p1 h1. (!y. k y < WORD) /\ (!q. h1 q < 256) /\ k 31 = r 31 /\ (!q. ~W q ==> h1 q = h q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h q) /\ ((p1 = p + 100 /\ k 2 = A /\ k 3 = argsize argc len /\ k 3 <= 1048576 /\ (!i. i < argc ==> !j. j <= len i ==> h1 (A + (argsize i len + j)) = h (ptr i + j))) \/ (p1 = p + 96 /\ k 8 = 93 /\ k 0 = 2)))

proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_argv offa) f p" { assumption }
  unfold_at t [start_argv_def, installed_def, add_assoc]
  have ea "entry_args R W h (r 31) argc ptr len" { assumption }
  unfold_at ea [entry_args_def]
  have eargs "!i. i < argc ==> load 8 h (r 31 + 8 + 8 * i) = ptr i /\ ptr i + len i < WORD /\ cstr h (ptr i) (len i) /\ (!j. j <= len i ==> R (ptr i + j) /\ ~W (ptr i + j))" { assumption }
  have estk "!j. j < 8 * argc + 8 ==> R (r 31 + j) /\ ~W (r 31 + j)" { assumption }
  have big "1048576 < WORD" { arith [WORD_def] }
  at_state {
  have lp "!t. at t (\k z1 c1 p1 h1. p1 = p + 48 /\ (!y. k y < WORD) /\ (!q. h1 q < 256) /\ k 31 = r 31 /\ k 21 = 1048576 /\ k 2 = A /\ k 25 = argc /\ k 26 = r 31 + 8 /\ (!q. ~W q ==> h1 q = h q) /\ k 27 < argc /\ k 10 <= len (k 27) /\ k 9 = ptr (k 27) /\ k 3 = argsize (k 27) len + k 10 /\ (!i. i < k 27 ==> !j. j <= len i ==> h1 (A + (argsize i len + j)) = h (ptr i + j)) /\ (!j. j < k 10 ==> h1 (A + (argsize (k 27) len + j)) = h (ptr (k 27) + j)) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h q)) ==> ?u. reaches f R W t u /\ (($G) u)"
    { apply mloop "f" "R" "W" "\u. at u (\k z1 c1 p1 h1. p1 = p + 48 /\ (!y. k y < WORD) /\ (!q. h1 q < 256) /\ k 31 = r 31 /\ k 21 = 1048576 /\ k 2 = A /\ k 25 = argc /\ k 26 = r 31 + 8 /\ (!q. ~W q ==> h1 q = h q) /\ k 27 < argc /\ k 10 <= len (k 27) /\ k 9 = ptr (k 27) /\ k 3 = argsize (k 27) len + k 10 /\ (!i. i < k 27 ==> !j. j <= len i ==> h1 (A + (argsize i len + j)) = h (ptr i + j)) /\ (!j. j < k 10 ==> h1 (A + (argsize (k 27) len + j)) = h (ptr (k 27) + j)) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h q))" "\u. DIFF (argsize argc len) ((regs u) 3)" "$G"
      apply at_all
      intro_as "k2" "zz2" "cc2" "pp2" "h2" "nf2" "vf2"
      intro_role inv
      rewrite [inv_0]
      repeat { unfold [regs_def] }
      repeat { unfold [mheap_def] }
      have ak "load 8 h (r 31 + 8 + 8 * k2 27) = ptr (k2 27) /\ ptr (k2 27) + len (k2 27) < WORD /\ cstr h (ptr (k2 27)) (len (k2 27)) /\ (!j. j <= len (k2 27) ==> R (ptr (k2 27) + j) /\ ~W (ptr (k2 27) + j))" { apply eargs; assumption }
      cases ak
      have cs "cstr h (ptr (k2 27)) (len (k2 27))" { assumption }
      unfold_at cs [cstr_def]
      have aj "!j. j <= len (k2 27) ==> R (ptr (k2 27) + j) /\ ~W (ptr (k2 27) + j)" { assumption }
      have rj "R (ptr (k2 27) + k2 10) /\ ~W (ptr (k2 27) + k2 10)" { apply aj; assumption }
      cases rj
      have hb "h2 (ptr (k2 27) + k2 10) = h (ptr (k2 27) + k2 10)" { apply inv_8; assumption }
      have bs "h (ptr (k2 27) + k2 10) < 256" { apply pre_3 }
      have nb "k2 9 + k2 10 < WORD" { rewrite [inv_11]; arith }
      have rb "R (k2 9 + k2 10)" { rewrite [inv_11]; assumption }
      run_to "p + 56" "p + 96" [] >> {
        { at_pc "p + 96"; at_state { words []; apply reach_here; left; simp [at_def, update_at, update_same]
            conjs >> { { repeat { apply upd_small { arith } }; assumption } | assumption | arith | { right; simp [update_at, update_same] } } } }
      | { at_pc "p + 56"; at_state { words []
            have lim "k2 3 < 1048576" { arith }
            have wb "W (k2 2 + k2 3)" { rewrite [inv_5]; apply pre_7; assumption }
            run_to "p + 76" "p + 80" [] >> {
              { at_pc "p + 76"; at_state { words []
                  have bn "~(h (ptr (k2 27) + k2 10) = 0)" { assumption }
                  have jl "k2 10 < len (k2 27)" { cases "k2 10 < len (k2 27)" { assumption } { have je "k2 10 = len (k2 27)" { arith }; have z1 "h (ptr (k2 27) + k2 10) = 0" { rewrite [je]; assumption }; absurd } }
                  have sm "MOD (h (ptr (k2 27) + k2 10)) 256 = h (ptr (k2 27) + k2 10)" { apply arith_mod "h (ptr (k2 27) + k2 10)" "256" "0" "h (ptr (k2 27) + k2 10)" { arith } { assumption } }
                  have below "argsize (k2 27) len + len (k2 27) + 1 <= argsize argc len" { apply argsize_below; assumption }
                  run_to "p + 48" [] >> { at_pc "p + 48"; at_state { words []; apply reach_here; right; simp [at_def, regs_def, mheap_def, update_at, update_same, sm]
                    conjs >> { { repeat { apply upd_small { arith } }; assumption } | { apply updb_small { assumption } { assumption } } | { apply updb_frame >> assumption } | { apply upd_inside >> { assumption | arith } } | assumption | arith
                    | { apply fill_old "h2" "h" "A" "len" "ptr" "k2 27" "argsize (k2 27) len + k2 10" "h (ptr (k2 27) + k2 10)" { assumption } { arith } }
                    | { apply fill_cur "h2" "h" "A" "argsize (k2 27) len" "ptr (k2 27)" "k2 10" "h (ptr (k2 27) + k2 10)" { assumption } { simp } }
                    | { apply diff_down; arith } } } } } }
            | { at_pc "p + 80"; at_state { words []
                  have nz "!j. j < len (k2 27) ==> ~(h (ptr (k2 27) + j) = 0)" { assumption }
                  have je "k2 10 = len (k2 27)" { cases "k2 10 < len (k2 27)" { have x "~(h (ptr (k2 27) + k2 10) = 0)" { apply nz; assumption }; absurd } { arith } }
                  have below "argsize (k2 27) len + len (k2 27) + 1 <= argsize argc len" { apply argsize_below; assumption }
                  have nx "argsize (k2 27 + 1) len = argsize (k2 27) len + (len (k2 27) + 1)" { apply argsize_next }
                  have wl "W (A + (argsize (k2 27) len + len (k2 27)))" { apply pre_7; arith }
                  run_to "p + 40" "p + 100" [] >> {
                    { at_pc "p + 100"; at_state { words []; apply reach_here; left; simp [at_def, regs_def, mheap_def, update_at, update_same]
                        conjs >> { { repeat { apply upd_small { arith } }; assumption } | { apply updb_small { arith } { assumption } } | { apply updb_frame >> assumption } | { apply upd_inside >> { assumption | arith } } | assumption
                        | { have ae "argc = k2 27 + 1" { arith }; rewrite [ae, nx]; arith } | arith
                        | { have ae "argc = k2 27 + 1" { arith }; rewrite [ae]; apply fill_done "UPDATE h2 (A + (argsize (k2 27) len + len (k2 27))) 0" "h" "A" "len" "ptr" "k2 27"
                            { apply fill_old "h2" "h" "A" "len" "ptr" "k2 27" "argsize (k2 27) len + len (k2 27)" "0" { assumption } { arith } }
                            { apply fill_cur "h2" "h" "A" "argsize (k2 27) len" "ptr (k2 27)" "len (k2 27)" "0" { intro; apply inv_14; arith } { arith } } } } } }
                  | { at_pc "p + 40"; at_state { words []
                        have more "k2 27 + 1 < argc" { arith }
                        have a1 "load 8 h (r 31 + 8 + 8 * (k2 27 + 1)) = ptr (k2 27 + 1) /\ ptr (k2 27 + 1) + len (k2 27 + 1) < WORD /\ cstr h (ptr (k2 27 + 1)) (len (k2 27 + 1)) /\ (!j. j <= len (k2 27 + 1) ==> R (ptr (k2 27 + 1) + j) /\ ~W (ptr (k2 27 + 1) + j))" { apply eargs; assumption }
                        cases a1
                        have qb "r 31 + 8 + 8 * (k2 27 + 1) + 8 < WORD" { arith }
                        have qr "!j. j < 8 ==> R (r 31 + 8 + 8 * (k2 27 + 1) + j)" { intro; have e "r 31 + 8 + 8 * (k2 27 + 1) + j = r 31 + (8 + 8 * (k2 27 + 1) + j)" { arith }; rewrite [e]; have x "R (r 31 + (8 + 8 * (k2 27 + 1) + j)) /\ ~W (r 31 + (8 + 8 * (k2 27 + 1) + j))" { apply estk; arith }; cases x; assumption }
                        have ld "load 8 (UPDATE h2 (A + (argsize (k2 27) len + len (k2 27))) 0) (r 31 + 8 + 8 * (k2 27 + 1)) = ptr (k2 27 + 1)"
                          { have s "load 8 (UPDATE h2 (A + (argsize (k2 27) len + len (k2 27))) 0) (r 31 + 8 + 8 * (k2 27 + 1)) = load 8 h (r 31 + 8 + 8 * (k2 27 + 1))"
                              { apply load_same; intro
                                note ds diff_spec "j" "r 31"
                                have je2 "j = r 31 + DIFF j (r 31)" { apply ds; arith }
                                have x "R (r 31 + DIFF j (r 31)) /\ ~W (r 31 + DIFF j (r 31))" { apply estk; arith }
                                cases x
                                have nw "~W j" { have y "~W (r 31 + DIFF j (r 31))" { assumption }; have back "r 31 + DIFF j (r 31) = j" { arith }; unfold_at y [back]; assumption }
                                apply updb_frame "h2" "h" "W" >> assumption }
                            rewrite [s]; assumption }
                        run_to "p + 48" [] >> { at_pc "p + 48"; at_state { words []; apply reach_here; right; simp [at_def, regs_def, mheap_def, update_at, update_same, ld]
                          conjs >> { { repeat { apply upd_small { arith } }; assumption } | { apply updb_small { arith } { assumption } } | { apply updb_frame >> assumption } | { apply upd_inside >> { assumption | arith } } | assumption | arith
                          | { rewrite [nx]; arith }
                          | { apply fill_done "UPDATE h2 (A + (argsize (k2 27) len + len (k2 27))) 0" "h" "A" "len" "ptr" "k2 27"
                              { apply fill_old "h2" "h" "A" "len" "ptr" "k2 27" "argsize (k2 27) len + len (k2 27)" "0" { assumption } { arith } }
                              { apply fill_cur "h2" "h" "A" "argsize (k2 27) len" "ptr (k2 27)" "len (k2 27)" "0" { intro; apply inv_14; arith } { arith } } }
                          | { intro; arith }
                          | { apply diff_down; arith } } } } } } } } } } } } }
    }
  have sb "r 31 + 0 + 8 < WORD" { arith }
  have sr "!j. j < 8 ==> R (r 31 + 0 + j)" { intro; have e "r 31 + 0 + j = r 31 + j" { arith }; rewrite [e]; have x "R (r 31 + j) /\ ~W (r 31 + j)" { apply estk; arith }; cases x; assumption }
  have l0 "load 8 h (r 31 + 0) = argc" { have e "r 31 + 0 = r 31" { arith }; rewrite [e]; assumption }
  run_to "p + 40" "p + 100" [] >> {
    { at_pc "p + 100"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same, l0]
        conjs >> { { repeat { apply upd_small { arith } }; assumption } | assumption | arith | { intro; simp } | { have a0 "argc = 0" { arith }; rewrite [a0, argsize_def] } | { have a0 "argc = 0" { arith }; rewrite [a0, argsize_def]; arith } | { intro; arith } } } }
  | { at_pc "p + 40"; at_state { words []
        have pos "0 < argc" { arith }
        have a1 "load 8 h (r 31 + 8 + 8 * 0) = ptr 0 /\ ptr 0 + len 0 < WORD /\ cstr h (ptr 0) (len 0) /\ (!j. j <= len 0 ==> R (ptr 0 + j) /\ ~W (ptr 0 + j))" { apply eargs; assumption }
        cases a1
        have qb "r 31 + 8 + 8 * 0 + 8 < WORD" { arith }
        have qr "!j. j < 8 ==> R (r 31 + 8 + 8 * 0 + j)" { intro; have x "R (r 31 + (8 + j)) /\ ~W (r 31 + (8 + j))" { apply estk; arith }; cases x; have e2 "r 31 + 8 + 8 * 0 + j = r 31 + (8 + j)" { arith }; unfold [e2]; have e3 "r 31 + 8 + 0 + j = r 31 + (8 + j)" { arith }; unfold [e3]; assumption }
        have l1 "load 8 h (r 31 + 8) = ptr 0" { auto }
        run_to "p + 48" [] >> { at_pc "p + 48"; at_state { words []; apply lp; simp [at_def, update_at, update_same, l0, l1, argsize_def]
          conjs >> { { repeat { apply upd_small { arith } }; assumption } | assumption | arith | { intro; simp } | { intro; arith } | { intro; intro; arith } } } } } } }

  }
qed

theorem argseq_exists: ?g. (!(h:num -> num) (ptr:num -> num) (len:num -> num). g 0 h ptr len = SNil) /\
  (!n h ptr len. g (SUC n) h ptr len = sq_cat (g n h ptr len) (sq_of (len n + 1) (\j. h (ptr n + j))))
proof
  use num_rec "\(h:num -> num) (ptr:num -> num) (len:num -> num). SNil" "\(g:(num -> num) -> (num -> num) -> (num -> num) -> seq) (n:num) h ptr len. sq_cat (g h ptr len) (sq_of (len n + 1) (\j. h (ptr n + j)))"
  exists "g"; split >> intro >> simp
qed

specify argseq_def argseq argseq_exists;

theorem argseq_len: !k (h:num -> num) (ptr:num -> num) (len:num -> num). sq_len (argseq k h ptr len) = argsize k len
proof
  apply num_induct
  { intro; simp [argseq_def, argsize_def] }
  { intro; simp [argseq_def, argsize_def]; rewrite [h1] }
qed

theorem argseq_fill: !k (g:num -> num) (h:num -> num) (ptr:num -> num) (len:num -> num).
  (!i. i < k ==> !j. j <= len i ==> g (argsize i len + j) = h (ptr i + j)) ==>
  !x. x < argsize k len ==> g x = sq_at (argseq k h ptr len) x
proof
  apply num_induct
  { intro; have z "argsize 0 len = 0" { rewrite [argsize_def] }; arith }
  { intro
    have fill "!i. i < SUC n ==> !j. j <= len i ==> (g:num -> num) (argsize i len + j) = h (ptr i + j)" { assumption }
    have sz "argsize (SUC n) len = argsize n len + (len n + 1)" { rewrite [argsize_def] }
    have ln "sq_len (argseq n h ptr len) = argsize n len" { apply argseq_len }
    rewrite [argseq_def, sq_at_cat, ln]
    cases "x < argsize n len"
    { simp []; apply h1 "g" "h" "ptr" "len" { intro; apply fill >> { assumption | arith } } { assumption } }
    { simp []
      note ds diff_spec "x" "argsize n len"
      have xe "x = argsize n len + DIFF x (argsize n len)" { apply ds; arith }
      have dl "DIFF x (argsize n len) < len n + 1" { arith }
      have gv "(g:num -> num) (argsize n len + DIFF x (argsize n len)) = h (ptr n + DIFF x (argsize n len))" { apply fill >> arith }
      have gx "(g:num -> num) x = g (argsize n len + DIFF x (argsize n len))" { have back "argsize n len + DIFF x (argsize n len) = x" { arith }; rewrite [back] }
      rewrite [gx, gv]; simp [dl] } }
qed

theorem argv_traces: !R W p e offa A off B sp A0 E0 h0 r z c nf vf argc (ptr:num -> num) (len:num -> num).
  installed (start_argv offa) (within p e (fetch h0)) p /\ svc h0 (p + 96) /\
  untouched W p e /\ p + 216 <= e /\ e < WORD /\ WADD (p + 8) offa = B /\ B + 1048576 = A /\ A + 1048576 < WORD /\ (!i. i < 1048576 ==> W (A + i)) /\
  fine r h0 /\ r 31 = sp /\ entry_args R W h0 sp argc ptr len /\ A0 Enil /\
  (!h1. (!q. ~W q ==> h1 q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h0 q) /\ (!q. h1 q < 256) /\ argsize argc len <= 1048576 /\
     sq_of (argsize argc len) (\i. h1 (A + i)) = argseq argc h0 ptr len ==>
     stream_env R W (p + 100) e off B sp A0 E0 h1 A (argsize argc len)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told A0 E0 t2
proof
  intro
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  have spe "r 31 = sp" { assumption }
  have ea "entry_args R W h0 (r 31) argc ptr len" { rewrite [spe]; assumption }
  have envh "!h1. (!q. ~W q ==> h1 q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h0 q) /\ (!q. h1 q < 256) /\ argsize argc len <= 1048576 /\ sq_of (argsize argc len) (\i. h1 (A + i)) = argseq argc h0 ptr len ==> stream_env R W (p + 100) e off B sp A0 E0 h1 A (argsize argc len)" { assumption }
  obtain "?u. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) u /\ at u (\k z1 c1 p1 h1. (!y. k y < WORD) /\ (!q. h1 q < 256) /\ k 31 = r 31 /\ (!q. ~W q ==> h1 q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h0 q) /\ ((p1 = p + 100 /\ k 2 = A /\ k 3 = argsize argc len /\ k 3 <= 1048576 /\ (!i. i < argc ==> !j. j <= len i ==> h1 (A + (argsize i len + j)) = h0 (ptr i + j))) \/ (p1 = p + 96 /\ k 8 = 93 /\ k 0 = 2)))"
    { apply argv_first "within p e (fetch h0)" "R" "W" "p" "offa" "B" "A" "r" "z" "c" "h0" "nf" "vf" "argc" "ptr" "len" >> { assumption | arith } }
  obtain "?kk zz cc pp hh nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp hh nff vff) /\ (!y. kk y < WORD) /\ (!q. hh q < 256) /\ kk 31 = r 31 /\ (!q. ~W q ==> hh q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> hh q = h0 q) /\ ((pp = p + 100 /\ kk 2 = A /\ kk 3 = argsize argc len /\ kk 3 <= 1048576 /\ (!i. i < argc ==> !j. j <= len i ==> hh (A + (argsize i len + j)) = h0 (ptr i + j))) \/ (pp = p + 96 /\ kk 8 = 93 /\ kk 0 = 2))"
    { apply at_reach "within p e (fetch h0)" "R" "W" "Mach r z c p h0 nf vf" "u" >> assumption }
  have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp hh nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
  have live "stream_live A0 E0 Quiet" { unfold [stream_live_def]; left; rewrite [elog_of_def]; assumption }
  have gt "stream_told A0 E0 Quiet" { apply stream_open; assumption }
  have way "(pp = p + 100 /\ kk 2 = A /\ kk 3 = argsize argc len /\ kk 3 <= 1048576 /\ (!i. i < argc ==> !j. j <= len i ==> hh (A + (argsize i len + j)) = h0 (ptr i + j))) \/ (pp = p + 96 /\ kk 8 = 93 /\ kk 0 = 2)" { assumption }
  have fin "!s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told A0 E0 t2"
    { cases way
      { have pe "pp = p + 100" { assumption }
        have fill "!i. i < argc ==> !j. j <= len i ==> hh (A + (argsize i len + j)) = h0 (ptr i + j)" { assumption }
        have img "sq_of (argsize argc len) (\i. hh (A + i)) = argseq argc h0 ptr len"
          { apply sq_of_eq >> { { apply argseq_len } |
            { intro; apply argseq_fill "argc" "\x. (hh:num -> num) (A + x)" "h0" "ptr" "len" { intro; simp []; apply fill >> assumption } { assumption } } } }
        have env "stream_env R W (p + 100) e off B sp A0 E0 hh A (argsize argc len)" { apply envh >> { assumption | arith } }
        have tail "!s2 t2. treaches R W (Mach kk zz cc (p + 100) hh nff vff) Quiet s2 t2 ==> stream_told A0 E0 t2"
          { apply stream_traces "R" "W" "p + 100" "e" "off" "B" "sp" "A0" "E0" "hh" "A" "argsize argc len" "kk" "zz" "cc" "nff" "vff" >> { assumption | { unfold [fine_def]; split >> assumption } | arith } }
        unfold_at ru [pe]
        apply runs_then_traces "R" "W" "Mach r z c p h0 nf vf" "Mach kk zz cc (p + 100) hh nff vff" "stream_told A0 E0" "Quiet" >> assumption }
      { have pe "pp = p + 96" { assumption }
        have sv "svc hh (p + 96)" { apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
        have t2x "stream_told A0 E0 (Exit 2 Quiet)" { unfold [stream_told_def]; right; left; exists "Quiet"; split { simp } { left; simp } }
        have tail "!s2 t2. treaches R W (Mach kk zz cc (p + 96) hh nff vff) Quiet s2 t2 ==> stream_told A0 E0 t2"
          { apply exit2_traces "R" "W" "stream_told A0 E0" "kk" "zz" "cc" "p + 96" "hh" "nff" "vff" >> assumption }
        unfold_at ru [pe]
        apply runs_then_traces "R" "W" "Mach r z c p h0 nf vf" "Mach kk zz cc (p + 96) hh nff vff" "stream_told A0 E0" "Quiet" >> assumption } }
  apply fin "s2" "t2"; assumption
qed

theorem argv_tracesx: !R W p e offa A off B sp A0 E0 h0 r z c nf vf argc (ptr:num -> num) (len:num -> num).
  installed (start_argv offa) (within p e (fetch h0)) p /\ svc h0 (p + 96) /\
  untouched W p e /\ p + 216 <= e /\ e < WORD /\ WADD (p + 8) offa = B /\ B + 1048576 = A /\ A + 1048576 < WORD /\ (!i. i < 1048576 ==> W (A + i)) /\
  fine r h0 /\ r 31 = sp /\ entry_args R W h0 sp argc ptr len /\ A0 Enil /\
  (!h1. (!q. ~W q ==> h1 q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h0 q) /\ (!q. h1 q < 256) /\ argsize argc len <= 1048576 /\
     sq_of (argsize argc len) (\i. h1 (A + i)) = argseq argc h0 ptr len ==>
     stream_envx R W (p + 100) e off B sp A0 E0 h1 A (argsize argc len)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told A0 E0 t2
proof
  intro
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  have spe "r 31 = sp" { assumption }
  have ea "entry_args R W h0 (r 31) argc ptr len" { rewrite [spe]; assumption }
  have envh "!h1. (!q. ~W q ==> h1 q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h0 q) /\ (!q. h1 q < 256) /\ argsize argc len <= 1048576 /\ sq_of (argsize argc len) (\i. h1 (A + i)) = argseq argc h0 ptr len ==> stream_envx R W (p + 100) e off B sp A0 E0 h1 A (argsize argc len)" { assumption }
  obtain "?u. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) u /\ at u (\k z1 c1 p1 h1. (!y. k y < WORD) /\ (!q. h1 q < 256) /\ k 31 = r 31 /\ (!q. ~W q ==> h1 q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> h1 q = h0 q) /\ ((p1 = p + 100 /\ k 2 = A /\ k 3 = argsize argc len /\ k 3 <= 1048576 /\ (!i. i < argc ==> !j. j <= len i ==> h1 (A + (argsize i len + j)) = h0 (ptr i + j))) \/ (p1 = p + 96 /\ k 8 = 93 /\ k 0 = 2)))"
    { apply argv_first "within p e (fetch h0)" "R" "W" "p" "offa" "B" "A" "r" "z" "c" "h0" "nf" "vf" "argc" "ptr" "len" >> { assumption | arith } }
  obtain "?kk zz cc pp hh nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp hh nff vff) /\ (!y. kk y < WORD) /\ (!q. hh q < 256) /\ kk 31 = r 31 /\ (!q. ~W q ==> hh q = h0 q) /\ (!q. ~(A <= q /\ q < A + 1048576) ==> hh q = h0 q) /\ ((pp = p + 100 /\ kk 2 = A /\ kk 3 = argsize argc len /\ kk 3 <= 1048576 /\ (!i. i < argc ==> !j. j <= len i ==> hh (A + (argsize i len + j)) = h0 (ptr i + j))) \/ (pp = p + 96 /\ kk 8 = 93 /\ kk 0 = 2))"
    { apply at_reach "within p e (fetch h0)" "R" "W" "Mach r z c p h0 nf vf" "u" >> assumption }
  have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp hh nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
  have live "stream_live A0 E0 Quiet" { unfold [stream_live_def]; left; rewrite [elog_of_def]; assumption }
  have gt "stream_told A0 E0 Quiet" { apply stream_open; assumption }
  have way "(pp = p + 100 /\ kk 2 = A /\ kk 3 = argsize argc len /\ kk 3 <= 1048576 /\ (!i. i < argc ==> !j. j <= len i ==> hh (A + (argsize i len + j)) = h0 (ptr i + j))) \/ (pp = p + 96 /\ kk 8 = 93 /\ kk 0 = 2)" { assumption }
  have fin "!s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told A0 E0 t2"
    { cases way
      { have pe "pp = p + 100" { assumption }
        have fill "!i. i < argc ==> !j. j <= len i ==> hh (A + (argsize i len + j)) = h0 (ptr i + j)" { assumption }
        have img "sq_of (argsize argc len) (\i. hh (A + i)) = argseq argc h0 ptr len"
          { apply sq_of_eq >> { { apply argseq_len } |
            { intro; apply argseq_fill "argc" "\x. (hh:num -> num) (A + x)" "h0" "ptr" "len" { intro; simp []; apply fill >> assumption } { assumption } } } }
        have env "stream_envx R W (p + 100) e off B sp A0 E0 hh A (argsize argc len)" { apply envh >> { assumption | arith } }
        have tail "!s2 t2. treaches R W (Mach kk zz cc (p + 100) hh nff vff) Quiet s2 t2 ==> stream_told A0 E0 t2"
          { apply stream_tracesx "R" "W" "p + 100" "e" "off" "B" "sp" "A0" "E0" "hh" "A" "argsize argc len" "kk" "zz" "cc" "nff" "vff" >> { assumption | { unfold [fine_def]; split >> assumption } | arith } }
        unfold_at ru [pe]
        apply runs_then_traces "R" "W" "Mach r z c p h0 nf vf" "Mach kk zz cc (p + 100) hh nff vff" "stream_told A0 E0" "Quiet" >> assumption }
      { have pe "pp = p + 96" { assumption }
        have sv "svc hh (p + 96)" { apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
        have t2x "stream_told A0 E0 (Exit 2 Quiet)" { unfold [stream_told_def]; right; left; exists "Quiet"; split { simp } { left; simp } }
        have tail "!s2 t2. treaches R W (Mach kk zz cc (p + 96) hh nff vff) Quiet s2 t2 ==> stream_told A0 E0 t2"
          { apply exit2_traces "R" "W" "stream_told A0 E0" "kk" "zz" "cc" "p + 96" "hh" "nff" "vff" >> assumption }
        unfold_at ru [pe]
        apply runs_then_traces "R" "W" "Mach r z c p h0 nf vf" "Mach kk zz cc (p + 96) hh nff vff" "stream_told A0 E0" "Quiet" >> assumption } }
  apply fin "s2" "t2"; assumption
qed

define command_status (E:elog -> num -> (num -> num) -> bool) z =
  (!c t. z = Exit c t ==>
    (c = 2 /\ (t = Quiet \/ stream_short E t)) \/
    (?t1 k y. c = 0 /\ k <= 1048576 /\ E (elog_of t1) k y /\ puts t t1 k y /\ positive_puts t t1 /\ (k = 0 ==> t = t1)) \/
    (?k y. c = exit_code k /\ 1048576 < k /\ E (elog_of t) k y));

theorem command_told_status: !A E z.
  stream_told A E z /\ (!x. A x ==> sys_only x) /\ (!x k y. E x k y ==> A x) ==> command_status E z
proof
  intro
  have live "stream_told A E z" { assumption }
  have active "!x. (A:elog -> bool) x ==> sys_only x" { assumption }
  have permitted "!x k y. (E:elog -> num -> (num -> num) -> bool) x k y ==> (A:elog -> bool) x" { assumption }
  unfold [command_status_def]; intro
  have eq "z = Exit c t" { assumption }
  have no "~(A:elog -> bool) (elog_of (Exit c t))"
    { intro; have s "sys_only (elog_of (Exit c t))" { apply active; assumption }
      unfold_at s [elog_of_def, sys_only_def]; arith }
  apply stream_told_exit "A" "E" "c" "t"
  { unfold_at live [eq]; assumption }
  { assumption }
  { intro; have a "(A:elog -> bool) (elog_of (Exit c t))" { apply permitted "elog_of (Exit c t)" "k" "y"; assumption }; absurd }
qed
