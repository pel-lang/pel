primrec reads_only:
  (reads_only Enil <=> T) /\
  (!k n (b:num -> num) e. reads_only (Ev k n b e) <=> k = 0 /\ reads_only e);

primrec ecount:
  ecount Enil = 0 /\
  (!k n (b:num -> num) e. ecount (Ev k n b e) = ecount e + (if k = 0 then 1 else 0));

primrec elen:
  elen Enil = 0 /\
  (!k n (b:num -> num) e. elen (Ev k n b e) = elen e + (if k = 0 then n else 0));

primrec gat:
  (!i. gat Enil i = 0) /\
  (!k n (b:num -> num) e i. gat (Ev k n b e) i = (if k = 0 then (if i < elen e then gat e i else b (DIFF i (elen e))) else gat e i));

define gread (e:elog) = sq_of (elen e) (gat e);

define rd_ok K N (t:elog) (t1:elog) = ?e. t1 = eapp e t /\ reads_only e /\ ecount e <= K /\ elen e <= N;

theorem rd_ok_refl: !K N t. rd_ok K N t t
proof
  intro; unfold [rd_ok_def]; exists "Enil"; conjs { rewrite [eapp_def] } { simp [reads_only_def] } { rewrite [ecount_def]; arith } { rewrite [elen_def]; arith }
qed

theorem rd_ok_one: !K N t n (b:num -> num). 1 <= K /\ n <= N ==> rd_ok K N t (Ev 0 n b t)
proof
  intro; unfold [rd_ok_def]; exists "Ev 0 n b Enil"; conjs
  { rewrite [eapp_def] }
  { simp [reads_only_def] }
  { simp [ecount_def]; arith }
  { simp [elen_def]; arith }
qed

theorem gread_one: !n (b:num -> num). sq_len (gread (Ev 0 n b Enil)) = n /\ (!i. i < n ==> sq_at (gread (Ev 0 n b Enil)) i = b i)
proof
  intro; split
  { unfold [gread_def, sq_len_of]; simp [elen_def] }
  { intro; have d "DIFF i 0 = i" { note e diff_cancel "0" "i"; simp_at e []; assumption }; unfold [gread_def]; simp [sq_at_of_if, elen_def, gat_def, h1, d] }
qed

theorem ecount_one: !n (b:num -> num). ecount (Ev 0 n b Enil) = 1
proof intro; simp [ecount_def] qed

theorem elen_one: !n (b:num -> num). elen (Ev 0 n b Enil) = n
proof intro; simp [elen_def] qed

theorem gread_nil: sq_len (gread Enil) = 0
proof unfold [gread_def, sq_len_of]; simp [elen_def] qed

theorem tstep: !R W G k P r z c p h e nf vf. ~svc h p ==> G (elog_of e) ==> ends (tlog R W) G k P (go (fetch h p) R W r z c p h nf vf) (elog_of e) ==> ends (tlog R W) G (k + 1) P (Mach r z c p h nf vf) (elog_of e)
proof
  intro
  have fx "fixed_at (fetch h) (Mach r z c p h nf vf)" { unfold [fixed_at_def, memory_def, mpc_def]; split { simp } { assumption } }
  have q "!s1 e1. tlog R W (Mach r z c p h nf vf) (elog_of e) s1 e1 <=> s1 = step (Mach r z c p h nf vf) (fetch h) R W /\ e1 = elog_of e" { intro; apply tlog_fixed; assumption }
  have st "step (Mach r z c p h nf vf) (fetch h) R W = go (fetch h p) R W r z c p h nf vf" { rewrite [step_def] }
  apply ends_rule2 >> { assumption
    | { unfold [canstep_def]; exists "go (fetch h p) R W r z c p h nf vf" "elog_of e"; rewrite [q, st]; simp }
    | { intro; have tn "tlog R W (Mach r z c p h nf vf) (elog_of e) s1 t1" { assumption }; unfold_at tn [q, st]
        have q1 "s1 = go (fetch h p) R W r z c p h nf vf" { assumption }
        have q2 "t1 = elog_of e" { assumption }
        rewrite [q1, q2]; assumption } }
qed

theorem runs_tlog: !R W s u. runs R W s u ==> !(G:elog -> bool) e. G (elog_of e) ==> ?k. ends (tlog R W) G k (\s1 e1. s1 = u /\ e1 = elog_of e) s (elog_of e)
proof
  apply runs_induct
  { intro; exists "0"; apply ends_rule1; simp }
  { intro
    obtain "?k. ends (tlog R W) G k (\s1 e1. s1 = t /\ e1 = elog_of e) (dstep s R W) (elog_of e)" { apply h1; assumption }
    use mach_cases "s"
    have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    cases "svc x4 x3"
    { have d "dstep s R W = s" { rewrite [se]; apply svc_stuck; assumption }
      exists "k"; have a "ends (tlog R W) G k (\s1 e1. s1 = t /\ e1 = elog_of e) (dstep s R W) (elog_of e)" { assumption }; unfold_at a [d]; assumption }
    { exists "k + 1"; rewrite [se]; apply tstep >> { assumption | { have a "ends (tlog R W) G k (\s1 e1. s1 = t /\ e1 = elog_of e) (dstep s R W) (elog_of e)" { assumption }; unfold_at a [se, dstep_def]; assumption } } } }
qed

theorem sysrun_keeps: !c r h R W z cy p nf vf t s1 t1. sysrun c r h R W z cy p nf vf t s1 t1 ==>
  (!q. ~W q ==> memory s1 q = h q) /\ (fine r h ==> fines s1)
proof
  intro; unfold_at h1 [sysrun_def]; cases h1
  { have e1 "s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf" { assumption }
    have kp "(!q. ~W q ==> (m1:num -> num) q = h q) /\ ((!q. (h:num -> num) q < 256) ==> (!q. (m1:num -> num) q < 256)) /\ ((!y. (r:num -> num) y < WORD) ==> v < WORD)" { apply sysop_keeps "c" "r" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
    cases kp
    have fr "!q. ~W q ==> (m1:num -> num) q = h q" { assumption }
    have by "(!q. (h:num -> num) q < 256) ==> (!q. (m1:num -> num) q < 256)" { assumption }
    have vq "(!y. (r:num -> num) y < WORD) ==> v < WORD" { assumption }
    rewrite [e1, memory_def, fines_def]; split
    { assumption }
    { intro; have fn "fine r h" { assumption }; unfold_at fn [fine_def]
      have wd "!y. (r:num -> num) y < WORD" { assumption }
      have vl "v < WORD" { apply vq; assumption }
      unfold [fine_def]; split
      { apply upd_small >> assumption }
      { apply by; assumption } } }
  { have e1 "s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf" { assumption }
    have vl "v < WORD" { assumption }
    rewrite [e1, memory_def, fines_def]; split
    { intro; simp [] }
    { intro; have fn "fine r h" { assumption }; unfold_at fn [fine_def]
      have wd "!y. (r:num -> num) y < WORD" { assumption }
      unfold [fine_def]; split
      { apply upd_small >> assumption }
      { assumption } } }
  { have e1 "s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf" { assumption }
    have vl "v < WORD" { assumption }
    rewrite [e1, memory_def, fines_def]; split
    { intro; simp [] }
    { intro; have fn "fine r h" { assumption }; unfold_at fn [fine_def]
      have wd "!y. (r:num -> num) y < WORD" { assumption }
      unfold [fine_def]; split
      { apply upd_small >> assumption }
      { assumption } } }
qed

theorem tlog_keeps: !R W s e s1 e1. tlog R W s e s1 e1 ==> (!q. ~W q ==> memory s1 q = memory s q) /\ (fines s ==> fines s1)
proof
  intro; have tl "tlog R W s e s1 e1" { assumption }; unfold_at tl [tlog_def]
  have tn "tnext s R W t s1 t1" { assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  unfold_at tn [se, tnext_def]
  have way "(~svc x4 x3 /\ s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t1 = t) \/ (svc x4 x3 /\ x0 8 = 63 /\ x0 0 = 0 /\ (?n b. n <= x0 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (x0 1 + i)) /\ s1 = Mach (UPDATE x0 0 n) x1 x2 (x3 + 4) (\q. if x0 1 <= q /\ q < x0 1 + n then b (DIFF q (x0 1)) else x4 q) x5 x6 /\ t1 = Got n b t)) \/ (svc x4 x3 /\ x0 8 = 64 /\ x0 0 = 1 /\ (?n. n <= x0 2 /\ (!i. i < n ==> R (x0 1 + i)) /\ s1 = Mach (UPDATE x0 0 n) x1 x2 (x3 + 4) x4 x5 x6 /\ t1 = Put n (\i. x4 (x0 1 + i)) t)) \/ (svc x4 x3 /\ (x0 8 = 63 \/ x0 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE x0 0 v) x1 x2 (x3 + 4) x4 x5 x6 /\ t1 = t)) \/ (svc x4 x3 /\ x0 8 = 93 /\ ~closed t /\ s1 = Mach x0 x1 x2 x3 x4 x5 x6 /\ t1 = Exit (x0 0) t) \/ (svc x4 x3 /\ sysrun (x0 8) x0 x4 R W x1 x2 x3 x5 x6 t s1 t1)" { assumption }
  rewrite [se, memory_def, fines_def]
  cases way
  { have e1 "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6" { assumption }
    rewrite [e1]; split
    { intro; apply go_memory; assumption }
    { intro; apply go_fine { apply tame_fetch } { assumption } } }
  { have e1 "s1 = Mach (UPDATE x0 0 n) x1 x2 (x3 + 4) (\q. if x0 1 <= q /\ q < x0 1 + n then b (DIFF q (x0 1)) else x4 q) x5 x6" { assumption }
    have ww "!i. i < n ==> W (x0 1 + i)" { assumption }
    have bb "!i. (b:num -> num) i < 256" { assumption }
    have nl "n <= x0 2" { assumption }
    simp [e1, memory_def, fines_def]; split
    { intro; have no "~(x0 1 <= q /\ q < x0 1 + n)"
        { intro; have d "q = x0 1 + DIFF q (x0 1)" { apply diff_spec; arith }; have w "W (x0 1 + DIFF q (x0 1))" { apply ww; arith }; have e2 "x0 1 + DIFF q (x0 1) = q" { arith }; unfold_at w [e2]; absurd }
      simp [no] }
    { intro; have fn "fine x0 x4" { assumption }; unfold_at fn [fine_def]
      have wd "!y. x0 y < WORD" { assumption }
      have hb "!q. x4 q < 256" { assumption }
      unfold [fine_def]; split
      { apply upd_small { have a "x0 2 < WORD" { apply wd }; arith } { assumption } }
      { intro; cases "x0 1 <= q /\ q < x0 1 + n" { have c "x0 1 <= q /\ q < x0 1 + n" { split >> assumption }; simp [c]; apply bb } { have c "~(x0 1 <= q /\ q < x0 1 + n)" { assumption }; simp [c]; apply hb } } } }
  { have e1 "s1 = Mach (UPDATE x0 0 n) x1 x2 (x3 + 4) x4 x5 x6" { assumption }
    have nl "n <= x0 2" { assumption }
    simp [e1, memory_def, fines_def]
    intro; have fn "fine x0 x4" { assumption }; unfold_at fn [fine_def]
    have wd "!y. x0 y < WORD" { assumption }
    unfold [fine_def]; split
    { apply upd_small { have a "x0 2 < WORD" { apply wd }; arith } { assumption } }
    { assumption } }
  { have e1 "s1 = Mach (UPDATE x0 0 v) x1 x2 (x3 + 4) x4 x5 x6" { assumption }
    simp [e1, memory_def, fines_def]
    intro; have fn "fine x0 x4" { assumption }; unfold_at fn [fine_def]; unfold [fine_def]; split { apply upd_small >> assumption } { assumption } }
  { have e1 "s1 = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    simp [e1, memory_def, fines_def] }
  { apply sysrun_keeps "x0 8" "x0" "x4" "R" "W" "x1" "x2" "x3" "x5" "x6" "t" "s1" "t1"; assumption }
qed

theorem ends_keep: !N G (P:'s -> 't -> bool) (I:'s -> bool) k s t. ends N G k P s t ==> (!s t s1 t1. N s t s1 t1 ==> I s ==> I s1) ==> I s ==> ends N G k (\u e. P u e /\ I u) s t
proof
  intro1; intro1; intro1; intro1
  apply ends_induct "N" "G" "P" "\k s t. (!s t s1 t1. N s t s1 t1 ==> (I:'s -> bool) s ==> I s1) ==> I s ==> ends N G k (\u e. P u e /\ I u) s t"
  { intro; apply ends_rule1; simp []; split >> assumption }
  { intro
    have nx "!s1 t1. N s t s1 t1 ==> (!s t s1 t1. N s t s1 t1 ==> (I:'s -> bool) s ==> I s1) ==> I s1 ==> ends N G k (\u e. P u e /\ I u) s1 t1" { assumption }
    have pr "!s t s1 t1. N s t s1 t1 ==> (I:'s -> bool) s ==> I s1" { assumption }
    have is "(I:'s -> bool) s" { assumption }
    apply ends_rule2 >> { assumption | { intro; apply nx >> { assumption | { apply pr "s" "t" "s1" "t1" >> assumption } } } } }
qed


theorem tnext_grow: !s R W t s1 t1. tnext s R W t s1 t1 ==> elog_of t1 = elog_of t \/ ?k m (c:num -> num). elog_of t1 = Ev k m c (elog_of t)
proof
  intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have tn "tnext s R W t s1 t1" { assumption }
  unfold_at tn [se, tnext_def]
  have dj "(~svc x4 x3 /\ s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t1 = t) \/ (svc x4 x3 /\ x0 8 = 63 /\ x0 0 = 0 /\ (?n b. n <= x0 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (x0 1 + i)) /\ s1 = Mach (UPDATE x0 0 n) x1 x2 (x3 + 4) (\q. if x0 1 <= q /\ q < x0 1 + n then b (DIFF q (x0 1)) else x4 q) x5 x6 /\ t1 = Got n b t)) \/ (svc x4 x3 /\ x0 8 = 64 /\ x0 0 = 1 /\ (?n. n <= x0 2 /\ (!i. i < n ==> R (x0 1 + i)) /\ s1 = Mach (UPDATE x0 0 n) x1 x2 (x3 + 4) x4 x5 x6 /\ t1 = Put n (\i. x4 (x0 1 + i)) t)) \/ (svc x4 x3 /\ (x0 8 = 63 \/ x0 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE x0 0 v) x1 x2 (x3 + 4) x4 x5 x6 /\ t1 = t)) \/ (svc x4 x3 /\ x0 8 = 93 /\ ~closed t /\ s1 = Mach x0 x1 x2 x3 x4 x5 x6 /\ t1 = Exit (x0 0) t) \/ (svc x4 x3 /\ sysrun (x0 8) x0 x4 R W x1 x2 x3 x5 x6 t s1 t1)" { assumption }
  cases dj
  { left; have e "t1 = t" { assumption }; rewrite [e] }
  { right; have e "t1 = Got n b t" { assumption }; exists "0" "n" "b"; rewrite [e, elog_of_def] }
  { right; have e "t1 = Put n (\i. x4 (x0 1 + i)) t" { assumption }; exists "1" "n" "\i. x4 (x0 1 + i)"; rewrite [e, elog_of_def] }
  { left; have e "t1 = t" { assumption }; rewrite [e] }
  { right; have e "t1 = Exit (x0 0) t" { assumption }; exists "2" "x0 0" "\i:num. 0"; rewrite [e, elog_of_def] }
  { have so "sysrun (x0 8) x0 x4 R W x1 x2 x3 x5 x6 t s1 t1" { assumption }
    have lg "t1 = t \/ (?d n b. t1 = Sys d n b t)" { apply sysrun_log "x0 8" "x0" "x4" "R" "W" "x1" "x2" "x3" "x5" "x6" "t" "s1" "t1"; assumption }
    cases lg
    { left; have e "t1 = t" { assumption }; rewrite [e] }
    { right; have e "t1 = Sys d n b t" { assumption }; exists "d + 3" "n" "b"; rewrite [e, elog_of_def] } }
qed

theorem tlog_grow: !R W s x s1 x1. tlog R W s x s1 x1 ==> x1 = x \/ ?k m (c:num -> num). x1 = Ev k m c x
proof
  intro; unfold_at h1 [tlog_def]
  have a "x = elog_of t" { assumption }
  have b "x1 = elog_of t1" { assumption }
  rewrite [a, b]; apply tnext_grow "s" "R" "W" "t" "s1" "t1"; assumption
qed

theorem ecount_len: !a t. ecount (eapp a t) = ecount a + ecount t
proof apply elog_induct { intro; rewrite [eapp_def, ecount_def]; arith } { intro; rewrite [eapp_def, ecount_def, h1]; arith } qed

primrec esize:
  esize Enil = 0 /\
  (!k n (b:num -> num) e. esize (Ev k n b e) = esize e + 1);

theorem esize_len: !a t. esize (eapp a t) = esize a + esize t
proof apply elog_induct { intro; rewrite [eapp_def, esize_def]; arith } { intro; rewrite [eapp_def, esize_def, h1]; arith } qed

theorem eapp_cancel: !a b t. eapp a t = eapp b t ==> a = b
proof
  apply elog_induct
  { apply elog_induct
    { intro; simp [] }
    { intro
      have e "eapp Enil t = eapp (Ev x0 x1 x2 x3) t" { assumption }
      have c "esize (eapp Enil t) = esize (eapp (Ev x0 x1 x2 x3) t)" { rewrite [e] }
      unfold_at c [esize_len, esize_def]; arith } }
  { intro1; intro1; intro1; intro1; intro1; apply elog_induct
    { intro
      have e "eapp (Ev x0 x1 x2 x3) t = eapp Enil t" { assumption }
      have c "esize (eapp (Ev x0 x1 x2 x3) t) = esize (eapp Enil t)" { rewrite [e] }
      unfold_at c [esize_len, esize_def]; arith }
    { intro
      have e "eapp (Ev x0 x1 x2 x3) t = eapp (Ev x0' x1' x2' x3') t" { assumption }
      simp_at e [eapp_def]
      have d "x3 = x3'" { apply h1 "x3'" "t"; assumption }
      have a0 "x0 = x0'" { assumption }
      have a1 "x1 = x1'" { assumption }
      have a2 "x2 = x2'" { assumption }
      rewrite [d, a0, a1, a2] } }
qed

theorem rd_ok_back: !K N t0 e k m (c:num -> num). rd_ok K N t0 (Ev k m c (eapp e t0)) ==> rd_ok K N t0 (eapp e t0)
proof
  intro; unfold_at h1 [rd_ok_def]
  have eq "Ev k m c (eapp e t0) = eapp e' t0" { assumption }
  have eq2 "eapp (Ev k m c e) t0 = eapp e' t0" { rewrite [eapp_def, eq] }
  have ee "Ev k m c e = e'" { apply eapp_cancel "Ev k m c e" "e'" "t0"; assumption }
  have ro "reads_only e'" { assumption }
  have ec "ecount e' <= K" { assumption }
  have el "elen e' <= N" { assumption }
  have ee2 "e' = Ev k m c e" { rewrite [ee] }
  unfold_at ro [ee2, reads_only_def]
  unfold_at ec [ee2, ecount_def]
  unfold_at el [ee2, elen_def]
  unfold [rd_ok_def]; exists "e"; conjs >> { simp [] | assumption | arith }
qed

theorem evs_bound: !N G (P:'s -> 't -> bool) B I. (!u x. P u x ==> I x ==> B x) ==> (!s x s1 x1. N s x s1 x1 ==> I x ==> I x1 /\ (B x1 ==> B x)) ==>
  !s t. evs N G P s t ==> I t ==> evs N (\x. G x /\ B x) P s t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have pb "!u x. (P:'s -> 't -> bool) u x ==> I x ==> B x" { assumption }
  have cl "!s x s1 x1. N s x s1 x1 ==> I x ==> I x1 /\ (B x1 ==> B x)" { assumption }
  have k "!s t. evs N G P s t ==> I t ==> evs N (\x. G x /\ B x) P s t /\ B t"
    { apply evs_induct "N" "G" "P" "\s t. I t ==> evs N (\x. G x /\ B x) (P:'s -> 't -> bool) s t /\ B t"
      { intro; split { apply evs_rule1; assumption } { apply pb "s" "t" >> assumption } }
      { intro
        have nx "!s1 t1. N s t s1 t1 ==> I t1 ==> evs N (\x. G x /\ B x) (P:'s -> 't -> bool) s1 t1 /\ B t1" { assumption }
        have cs "canstep N s t" { assumption }
        have it "I t" { assumption }
        have bt "B t"
          { have cs2 "canstep N s t" { assumption }
            unfold_at cs2 [canstep_def]
            have st "N s t s1 t1" { assumption }
            have c "I t1 /\ (B t1 ==> B t)" { apply cl "s" "t" "s1" "t1" >> assumption }
            have i1 "I t1" { cases c; assumption }
            have bb "B t1 ==> B t" { cases c; assumption }
            have b1 "B t1" { have r "evs N (\x. G x /\ B x) (P:'s -> 't -> bool) s1 t1 /\ B t1" { apply nx >> assumption }; cases r; assumption }
            apply bb; assumption }
        split
        { apply evs_rule2 >> { { split >> assumption } | assumption | {
            intro
            have i1 "I t1" { have c "I t1 /\ (B t1 ==> B t)" { apply cl "s" "t" "s1" "t1" >> assumption }; cases c; assumption }
            have r "evs N (\x. G x /\ B x) (P:'s -> 't -> bool) s1 t1 /\ B t1" { apply nx >> assumption }
            cases r; assumption } } }
        { assumption } } }
  intro
  have r "evs N (\x. G x /\ B x) (P:'s -> 't -> bool) s t /\ B t" { apply k >> assumption }
  cases r; assumption
qed

theorem evs_elog0: !R W G (P:mach -> elog -> bool) s x. evs (tlog R W) G P s x ==> !t. x = elog_of t ==> evs (tlog R W) G (\u y. P u y /\ ?t1. y = elog_of t1) s x
proof
  intro1; intro1; intro1; intro1
  apply evs_induct "tlog R W" "G" "P" "\s x. !t. x = elog_of t ==> evs (tlog R W) G (\u y. (P:mach -> elog -> bool) u y /\ ?t1. y = elog_of t1) s x"
  { intro; apply evs_rule1 >> { assumption | { exists "t'"; assumption } } }
  { intro
    have nx "!s1 t1. tlog R W s t s1 t1 ==> !t. t1 = elog_of t ==> evs (tlog R W) G (\u y. (P:mach -> elog -> bool) u y /\ ?t1. y = elog_of t1) s1 t1" { assumption }
    apply evs_rule2 >> { assumption | {
      intro
      have tl "tlog R W s t s1 t1" { assumption }
      unfold_at tl [tlog_def]
      have m "tlog R W s t s1 t1 ==> !t. t1 = elog_of t ==> evs (tlog R W) G (\u y. (P:mach -> elog -> bool) u y /\ ?t1. y = elog_of t1) s1 t1" { apply nx }
      have m2 "!t. t1 = elog_of t ==> evs (tlog R W) G (\u y. (P:mach -> elog -> bool) u y /\ ?t1. y = elog_of t1) s1 t1" { apply m; assumption }
      apply m2 "t1'"; assumption } } }
qed

define evi R W (At:mach -> trace -> bool) (Ok:trace -> bool) s t =
  (waits R W At s t \/ (?G. (!x. G x ==> ?t1. x = elog_of t1 /\ Ok t1) /\ evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s (elog_of t)));

theorem waits_step: !R W (At:mach -> trace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  !s t s1 t1. waits R W At s t /\ tnext s R W t s1 t1 ==> At s t \/ waits R W At s1 t1
proof
  intro1; intro1; intro1; intro1
  have stop "!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p" { assumption }
  intro1; intro1; intro1; intro1; intro
  have wt "waits R W At s t" { assumption }
  unfold_at wt [waits_def]
  have ru "runs R W s u" { assumption }
  have tn "tnext s R W t s1 t1" { assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  cases "svc x4 x3"
  { have sv "svc x4 x3" { assumption }
    have st "dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W = Mach x0 x1 x2 x3 x4 x5 x6" { apply svc_stuck; assumption }
    unfold_at ru [se]
    have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { apply runs_stuck "R" "W" >> assumption }
    left; rewrite [se]; have a2 "(At:mach -> trace -> bool) u t" { assumption }; unfold_at a2 [ue]; assumption }
  { have ns "~svc x4 x3" { assumption }
    unfold_at ru [se]
    have bk "u = Mach x0 x1 x2 x3 x4 x5 x6 \/ runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { apply runs_back; assumption }
    cases bk
    { have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
      have a2 "(At:mach -> trace -> bool) u t" { assumption }
      unfold_at a2 [ue]
      have sv "svc x4 x3" { apply stop "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6"; assumption }
      absurd }
    { have r1 "runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { assumption }
      unfold_at r1 [dstep_def]
      have q "tnext (Mach x0 x1 x2 x3 x4 x5 x6) R W t s1 t1 <=> s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t1 = t" { apply tnext_nosvc; assumption }
      have tn2 "tnext (Mach x0 x1 x2 x3 x4 x5 x6) R W t s1 t1" { have a "tnext s R W t s1 t1" { assumption }; unfold_at a [se]; assumption }
      unfold_at tn2 [q]
      have e1 "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6" { assumption }
      have e2 "t1 = t" { assumption }
      right; rewrite [e1, e2]; unfold [waits_def]; exists "u"; split >> assumption } }
qed

theorem evi_step: !R W (At:mach -> trace -> bool) (Ok:trace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1) ==>
  !s t s1 t1. evi R W At Ok s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have stop "!r z c p h t nf vf. (At:mach -> trace -> bool) (Mach r z c p h nf vf) t ==> svc h p" { assumption }
  have move "!s t s1 t1. (At:mach -> trace -> bool) s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1" { assumption }
  have tn "tnext s R W t s1 t1" { assumption }
  have wk "!s t. waits R W At s t ==> evi R W At Ok s1 t1 \/ ~tnext s R W t s1 t1" { intro; cases "tnext s' R W t' s1 t1"
      { left; have b "(At:mach -> trace -> bool) s' t' \/ waits R W At s1 t1" { apply waits_step "R" "W" "At" >> { assumption | { split >> assumption } } }
        cases b { apply move "s'" "t'" "s1" "t1" >> assumption } { unfold [evi_def]; left; assumption } }
      { right; assumption } }
  have ev "evi R W At Ok s t" { assumption }
  unfold_at ev [evi_def]
  have dj "waits R W At s t \/ (?G. (!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1) /\ evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s (elog_of t))" { assumption }
  cases dj
  { have w "evi R W At Ok s1 t1 \/ ~tnext s R W t s1 t1" { apply wk; assumption }; cases w { assumption } { absurd } }
  { have en "evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s (elog_of t)" { assumption }
    have gg "!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1" { assumption }
    have cs "(?t1. elog_of t = elog_of t1 /\ waits R W At s t1) \/ (G (elog_of t) /\ canstep (tlog R W) s (elog_of t) /\ (!s2 t2. tlog R W s (elog_of t) s2 t2 ==> evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s2 t2))"
      { apply evs_cases "tlog R W" "G" "\u x. ?t1. x = elog_of t1 /\ waits R W At u t1" "s" "elog_of t"; assumption }
    cases cs
    { have te "t = t1'" { apply elog_of_inj; assumption }
      have w0 "waits R W At s t1'" { assumption }
      have w1 "waits R W At s t" { rewrite [te]; assumption }
      have w "evi R W At Ok s1 t1 \/ ~tnext s R W t s1 t1" { apply wk; assumption }; cases w { assumption } { absurd } }
    { have nx "!s2 t2. tlog R W s (elog_of t) s2 t2 ==> evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s2 t2" { assumption }
      unfold [evi_def]; right; exists "G"; split { assumption } { apply nx; apply tlog_tnext; assumption } } }
qed

theorem evi_ok: !R W (At:mach -> trace -> bool) (Ok:trace -> bool) s t. (!s t. At s t ==> Ok t) ==> evi R W At Ok s t ==> Ok t
proof
  intro
  have at "!s t. (At:mach -> trace -> bool) s t ==> (Ok:trace -> bool) t" { assumption }
  have ev "evi R W At Ok s t" { assumption }
  unfold_at ev [evi_def]
  have dj "waits R W At s t \/ (?G. (!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1) /\ evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s (elog_of t))" { assumption }
  cases dj
  { have w "waits R W At s t" { assumption }; unfold_at w [waits_def]; apply at "u"; assumption }
  { have gg "!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1" { assumption }
    have cs "(?t1. elog_of t = elog_of t1 /\ waits R W At s t1) \/ (G (elog_of t) /\ canstep (tlog R W) s (elog_of t) /\ (!s2 t2. tlog R W s (elog_of t) s2 t2 ==> evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s2 t2))"
      { apply evs_cases "tlog R W" "G" "\u x. ?t1. x = elog_of t1 /\ waits R W At u t1" "s" "elog_of t"; assumption }
    cases cs
    { have te "t = t1" { apply elog_of_inj; assumption }
      have w "waits R W At s t1" { assumption }; unfold_at w [waits_def]; rewrite [te]; apply at "u"; assumption }
    { obtain "?t1. elog_of t = elog_of t1 /\ (Ok:trace -> bool) t1" { apply gg; assumption }
      have te "t = t1" { apply elog_of_inj; assumption }
      rewrite [te]; assumption } }
qed

theorem evi_traces: !R W (At:mach -> trace -> bool) (Ok:trace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1) ==>
  (!s t. At s t ==> Ok t) ==>
  !s t s2 t2. treaches R W s t s2 t2 ==> evi R W At Ok s t ==> Ok t2
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have m "!s t s1 t1. evi R W At Ok s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1" { apply evi_step "R" "W" "At" "Ok" >> assumption }
  have k "!s t s2 t2. treaches R W s t s2 t2 ==> evi R W At Ok s t ==> evi R W At Ok s2 t2"
    { apply treaches_keeps "R" "W" "evi R W At Ok"; intro; apply m "s'" "t'" "s1" "t1" >> assumption }
  apply evi_ok "R" "W" "At" "Ok" "s2" "t2" >> { assumption | { apply k "s" "t" >> assumption } }
qed

primrec puts:
  (!t1 j (y:num -> num). puts Quiet t1 j y <=> t1 = Quiet /\ j = 0) /\
  (!k (x:num -> num) t t1 j (y:num -> num). puts (Got k x t) t1 j y <=> t1 = Got k x t /\ j = 0) /\
  (!k (x:num -> num) t t1 j (y:num -> num). puts (Put k x t) t1 j y <=> (t1 = Put k x t /\ j = 0) \/ (?m. j = m + k /\ (!i. i < k ==> y (m + i) = x i) /\ puts t t1 m y)) /\
  (!c t t1 j (y:num -> num). puts (Exit c t) t1 j y <=> t1 = Exit c t /\ j = 0) /\
  (!k m (x:num -> num) t t1 j (y:num -> num). puts (Sys k m x t) t1 j y <=> t1 = Sys k m x t /\ j = 0);

theorem puts_refl: !t (y:num -> num). puts t t 0 y
proof
  apply trace_induct >> { intro; unfold [puts_def]; simp }
qed

theorem puts_put: !t t1 j (y:num -> num) n (x:num -> num). puts t t1 j y /\ (!i. i < n ==> y (j + i) = x i) ==> puts (Put n x t) t1 (j + n) y
proof
  intro; unfold [puts_def]; right; exists "j"; conjs >> { simp | assumption }
qed

define ev_open (A0:num -> (num -> num) -> elog -> elog -> bool) (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) t =
  ((?n b. heard t n b) \/
   (?n b t0. heard t0 n b /\ A0 n b (elog_of t0) (elog_of t)) \/
   (?n b t0 t1 j y k. heard t0 n b /\ E0 n b (elog_of t0) (elog_of t1) k y /\ puts t t1 j y /\ j <= k));

define ev_told (A0:num -> (num -> num) -> elog -> elog -> bool) (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) t =
  (ev_open A0 E0 t \/
   (?c t1. t = Exit c t1 /\ ~(c = 0) /\ ev_open A0 E0 t1) \/
   (?n b t0 t1 t2 y k. t = Exit 0 t2 /\ heard t0 n b /\ E0 n b (elog_of t0) (elog_of t1) k y /\ puts t2 t1 k y));

theorem eo_heard: !A0 E0 t n (b:num -> num). heard t n b ==> ev_open A0 E0 t
proof intro; unfold [ev_open_def]; left; exists "n" "b"; assumption qed

theorem eo_put: !A0 E0 t n (b:num -> num) t0 t1 j y k. heard t0 n b /\ E0 n b (elog_of t0) (elog_of t1) k y /\ puts t t1 j y /\ j <= k ==> ev_open A0 E0 t
proof intro; unfold [ev_open_def]; right; right; exists "n" "b" "t0" "t1" "j" "y" "k"; conjs >> assumption qed

theorem eo_main: !A0 E0 t n (b:num -> num) t0. heard t0 n b /\ A0 n b (elog_of t0) (elog_of t) ==> ev_open A0 E0 t
proof intro; unfold [ev_open_def]; right; left; exists "n" "b" "t0"; conjs >> assumption qed

theorem et_open: !A0 E0 t. ev_open A0 E0 t ==> ev_told A0 E0 t
proof intro; unfold [ev_told_def]; left; assumption qed

theorem et_fail: !A0 E0 t c. ev_open A0 E0 t /\ ~(c = 0) ==> ev_told A0 E0 (Exit c t)
proof intro; unfold [ev_told_def]; right; left; exists "c" "t"; conjs >> { simp | assumption } qed

theorem et_done: !A0 E0 t n (b:num -> num) t0 t1 y k. heard t0 n b /\ E0 n b (elog_of t0) (elog_of t1) k y /\ puts t t1 k y ==> ev_told A0 E0 (Exit 0 t)
proof intro; unfold [ev_told_def]; right; right; exists "n" "b" "t0" "t1" "t" "y" "k"; conjs >> { simp | assumption } qed

define ev_write p B (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc (h:num -> num) =
  (pc = p + 140 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 23 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22 /\
   (?n0 b0 t0 t1. heard t0 n0 b0 /\ E0 n0 b0 (elog_of t0) (elog_of t1) (k 22) (\i. h (B + 1048576 + i)) /\ puts t t1 (k 23) (\i. h (B + 1048576 + i))));

define ev_exit p (A0:num -> (num -> num) -> elog -> elog -> bool) (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc =
  ((pc = p + 68 \/ pc = p + 168) /\ k 8 = 93 /\ ev_told A0 E0 t /\ (~closed t ==> ev_told A0 E0 (Exit (k 0) t)));

define ev_at p B sp (A0:num -> (num -> num) -> elog -> elog -> bool) (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (W:num -> bool) (h0:num -> num) s t =
  at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\
    (at_read p B t k pc h \/ ev_write p B E0 t k pc h \/ ev_exit p A0 E0 t k pc));

define ev_env R W p e off B sp (A0:num -> (num -> num) -> elog -> elog -> bool) (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (h0:num -> num) =
  (installed (start_split off) (within p e (fetch h0)) p /\
   svc h0 (p + 32) /\ svc h0 (p + 68) /\ svc h0 (p + 140) /\ svc h0 (p + 168) /\
   untouched W p e /\ p + 176 <= e /\ e < WORD /\ WADD p off = B /\ B + 2097152 < WORD /\
   (!i. i < 2097152 ==> R (B + i) /\ W (B + i)) /\
   (!h r z w t nf vf. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\ r 30 = p + 100 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ heard t (r 1) (\i. h (B + i)) ==>
     ?G. (!x. G x ==> ?t1. x = elog_of t1 /\ A0 (r 1) (\i. h (B + i)) (elog_of t) (elog_of t1)) /\
       evs (tlog R W) G (\u x. ?k2 z2 w2 g2 t1 nf2 vf2. u = Mach k2 z2 w2 (p + 100) g2 nf2 vf2 /\ x = elog_of t1 /\
          E0 (r 1) (\i. h (B + i)) (elog_of t) (elog_of t1) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 r /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h q))
         (Mach r z w (p + 172) h nf vf) (elog_of t)));

theorem ev_stop: !R W p e off B sp A0 E0 h0 r z c pc h t nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==> ev_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro
  have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
  unfold_at env [ev_env_def]
  have sa "ev_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at sa [ev_at_def, at_def]
  have st "at_read p B t r pc h \/ ev_write p B E0 t r pc h \/ ev_exit p A0 E0 t r pc" { assumption }
  cases st
  { have x "at_read p B t r pc h" { assumption }; unfold_at x [at_read_def]
    have pe "pc = p + 32" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "ev_write p B E0 t r pc h" { assumption }; unfold_at x [ev_write_def]
    have pe "pc = p + 140" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "ev_exit p A0 E0 t r pc" { assumption }; unfold_at x [ev_exit_def]
    have pd "pc = p + 68 \/ pc = p + 168" { assumption }
    cases pd
    { have pe "pc = p + 68" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 168" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } } }
qed

theorem ev_wait: !R W p B sp A0 E0 h0 s k z c pc h t nf vf.
  runs R W s (Mach k z c pc h nf vf) /\ (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\
  (at_read p B t k pc h \/ ev_write p B E0 t k pc h \/ ev_exit p A0 E0 t k pc) ==> waits R W (ev_at p B sp A0 E0 W h0) s t
proof
  intro; unfold [waits_def]; exists "Mach k z c pc h nf vf"; split { assumption } { unfold [ev_at_def, at_def]; conjs >> assumption }
qed

theorem ev_ok: !p B sp A0 E0 W h0 s t. ev_at p B sp A0 E0 W h0 s t ==> ev_told A0 E0 t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t. at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ (at_read p B t k pc h \/ ev_write p B E0 t k pc h \/ ev_exit p A0 E0 t k pc)) ==> ev_told A0 E0 t"
    { apply mach_induct; intro
      have sa "at (Mach x0 x1 x2 x3 x4 x5 x6) (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ (at_read p B t k pc h \/ ev_write p B E0 t k pc h \/ ev_exit p A0 E0 t k pc))" { assumption }
      unfold_at sa [at_def]
      have st "at_read p B t x0 x3 x4 \/ ev_write p B E0 t x0 x3 x4 \/ ev_exit p A0 E0 t x0 x3" { assumption }
      cases st
      { have x "at_read p B t x0 x3 x4" { assumption }; unfold_at x [at_read_def]
        apply et_open; apply eo_heard "A0" "E0" "t" "x0 20" "\i. x4 (B + i)"; assumption }
      { have x "ev_write p B E0 t x0 x3 x4" { assumption }; unfold_at x [ev_write_def]
        apply et_open; apply eo_put "A0" "E0" "t" "n0" "b0" "t0" "t1" "x0 23" "\i. x4 (B + 1048576 + i)" "x0 22" >> { assumption | arith } }
      { have x "ev_exit p A0 E0 t x0 x3" { assumption }; unfold_at x [ev_exit_def]; assumption } }
  intro; apply all "s" "t"; have sa "ev_at p B sp A0 E0 W h0 s t" { assumption }; unfold_at sa [ev_at_def]; assumption
qed

theorem ev_xfail: !p A0 E0 t (k:num -> num) pc. pc = p + 68 /\ k 8 = 93 /\ k 0 = 2 /\ ev_open A0 E0 t ==> ev_exit p A0 E0 t k pc
proof
  intro
  have e2 "(k:num -> num) 0 = 2" { assumption }
  unfold [ev_exit_def]; conjs
  { left; assumption }
  { assumption }
  { apply et_open; assumption }
  { intro; rewrite [e2]; apply et_fail >> { assumption | arith } }
qed

theorem ev_wrote_on: !R W p e off B sp A0 E0 h0 r z c h t nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\
  r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 /\
  (?n b t0 t1. heard t0 n b /\ E0 n b (elog_of t0) (elog_of t1) (r 22) (\i. h (B + 1048576 + i)) /\ puts t t1 (r 23 + r 0) (\i. h (B + 1048576 + i))) ==>
  waits R W (ev_at p B sp A0 E0 W h0) (Mach r z c (p + 144) h nf vf) t
proof
  intro
  have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
  unfold_at env [ev_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 23 + r 0 = r 22) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))"
    { apply start_wrote_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have way "(pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 23 + r 0 = r 22) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22)" { assumption }
  have sd "puts t t1 (r 23 + r 0) (\i. (h:num -> num) (B + 1048576 + i))" { assumption }
  have hd "heard t0 n (b:num -> num)" { assumption }
  have ee "(E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) n b (elog_of t0) (elog_of t1) (r 22) (\i. (h:num -> num) (B + 1048576 + i))" { assumption }
  apply ev_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c (p + 144) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { cases way
      { right; right; have e0 "kk 0 = 0" { assumption }; have eq "r 23 + r 0 = r 22" { assumption }
        unfold_at sd [eq]
        unfold [ev_exit_def]; conjs
        { right; assumption } { assumption }
        { apply et_open; apply eo_put "A0" "E0" "t" "n" "b" "t0" "t1" "r 22" "\i. (h:num -> num) (B + 1048576 + i)" "r 22" >> { assumption | arith } }
        { intro; rewrite [e0]; apply et_done "A0" "E0" "t" "n" "b" "t0" "t1" "\i. (h:num -> num) (B + 1048576 + i)" "r 22" >> assumption } }
      { right; left; have e23 "kk 23 = r 23 + r 0" { assumption }; have e22 "kk 22 = r 22" { assumption }
        unfold [ev_write_def]; conjs >> { assumption | arith | { exists "n" "b" "t0" "t1"; rewrite [e23, e22]; conjs >> assumption } } } } }
qed

theorem ev_back: !R W p e off B sp A0 E0 h0 kk k2 z2 w2 g2 t t1 n (b:num -> num) nf2 vf2.
  ev_env R W p e off B sp A0 E0 h0 ==>
  kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 31 = sp /\ abi k2 kk /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h0 q) /\
  heard t n b /\ E0 n b (elog_of t) (elog_of t1) (k2 0) (\i. g2 (B + 1048576 + i)) ==>
  waits R W (ev_at p B sp A0 E0 W h0) (Mach k2 z2 w2 (p + 100) g2 nf2 vf2) t1
proof
  intro
  have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
  unfold_at env [ev_env_def]
  have fs "fine k2 g2" { assumption }
  unfold_at fs [fine_def]
  have ab "abi k2 kk" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k2 y = kk y" { assumption }
  have a21 "k2 21 = kk 21" { apply keep; left; split >> arith }
  have a24 "k2 24 = kk 24" { apply keep; left; split >> arith }
  have a31 "k2 31 = kk 31" { apply keep; left; split >> arith }
  have same2 "!q. ~W q ==> (g2:num -> num) q = h0 q" { assumption }
  obtain "?k3 z3 c3 p3 nf3 vf3. reaches (within p e (fetch h0)) R W (Mach k2 z2 w2 (p + 100) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3) /\ (!y. k3 y < WORD) /\ k3 31 = k2 31 /\ k3 32 = k2 32 /\ ((p3 = p + 68 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 168 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 140 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22))"
    { apply start_back_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "k2" "z2" "w2" "g2" "nf2" "vf2" >> { assumption | arith } }
  have ru3 "runs R W (Mach k2 z2 w2 (p + 100) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same2; assumption } }
  have way "(p3 = p + 68 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 168 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 140 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22)" { assumption }
  have hd "heard t n (b:num -> num)" { assumption }
  have ev "(E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) n b (elog_of t) (elog_of t1) (k2 0) (\i. (g2:num -> num) (B + 1048576 + i))" { assumption }
  apply ev_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach k2 z2 w2 (p + 100) g2 nf2 vf2" "k3" "z3" "c3" "p3" "g2" "t1" "nf3" "vf3" >> { assumption | arith |
    { cases way
      { right; right; apply ev_xfail >> { assumption | { apply eo_put "A0" "E0" "t1" "n" "b" "t" "t1" "0" "\i. (g2:num -> num) (B + 1048576 + i)" "k2 0" >> { assumption | arith | apply puts_refl } } } }
      { right; right; have e0 "k3 0 = 0" { assumption }; have r0 "k2 0 = 0" { assumption }
        unfold_at ev [r0]
        unfold [ev_exit_def]; conjs
        { right; assumption } { assumption }
        { apply et_open; apply eo_put "A0" "E0" "t1" "n" "b" "t" "t1" "0" "\i. (g2:num -> num) (B + 1048576 + i)" "0" >> { assumption | arith | apply puts_refl } }
        { intro; rewrite [e0]; apply et_done "A0" "E0" "t1" "n" "b" "t" "t1" "\i. (g2:num -> num) (B + 1048576 + i)" "0" >> { assumption | apply puts_refl } } }
      { right; left; have e23 "k3 23 = 0" { assumption }; have e22 "k3 22 = k2 0" { assumption }
        unfold [ev_write_def]; conjs >> { assumption | arith | { exists "n" "b" "t" "t1"; rewrite [e23, e22]; conjs >> { assumption | apply puts_refl } } } } } }
qed

theorem ev_fail36: !R W p e off B sp A0 E0 h0 r z c h t nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 2 < r 0 /\ ev_open A0 E0 t ==>
  waits R W (ev_at p B sp A0 E0 W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
  unfold_at env [ev_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply start_bad_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply ev_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c (p + 36) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply ev_xfail >> assumption } }
qed

theorem ev_fail144: !R W p e off B sp A0 E0 h0 r z c h t nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 2 < r 0 /\ ev_open A0 E0 t ==>
  waits R W (ev_at p B sp A0 E0 W h0) (Mach r z c (p + 144) h nf vf) t
proof
  intro
  have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
  unfold_at env [ev_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply start_bad2_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply ev_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c (p + 144) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply ev_xfail >> assumption } }
qed

theorem ev_again: !R W p e off B sp A0 E0 h0 r z c h t nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 2 + r 20 = 1048576 /\ r 0 <= r 2 /\ 0 < r 0 /\ heard t (r 20 + r 0) (\i. h (B + i)) ==>
  waits R W (ev_at p B sp A0 E0 W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
  unfold_at env [ev_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = r 20 + r 0 /\ kk 20 < 1048576 /\ kk 1 = B + kk 20 /\ kk 2 + kk 20 = 1048576) \/ (pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2))"
    { apply start_more_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have way "(pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = r 20 + r 0 /\ kk 20 < 1048576 /\ kk 1 = B + kk 20 /\ kk 2 + kk 20 = 1048576) \/ (pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2)" { assumption }
  apply ev_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c (p + 36) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { cases way
      { left; have e "kk 20 = r 20 + r 0" { assumption }; unfold [at_read_def]; conjs >> { assumption | { rewrite [e]; assumption } } }
      { right; right; obtain "?x. x = 0 /\ ~closed t /\ ~ended t" { exists "0"; split { simp } { apply heard_open "t" "r 20 + r 0" "\i. (h:num -> num) (B + i)"; assumption } }
        apply ev_xfail >> { assumption | { apply eo_heard "A0" "E0" "t" "r 20 + r 0" "\i. (h:num -> num) (B + i)"; assumption } } } } }
qed

theorem ev_main: !R W p e off B sp A0 E0 h0 r z c h t nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 0 = 0 /\ heard t (r 20) (\i. h (B + i)) ==>
  evi R W (ev_at p B sp A0 E0 W h0) (ev_told A0 E0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
  unfold_at env [ev_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have main "!h r z w t nf vf. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\ r 30 = p + 100 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ heard t (r 1) (\i. h (B + i)) ==> ?G. (!x. G x ==> ?t1. x = elog_of t1 /\ (A0:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) (elog_of t1)) /\ evs (tlog R W) G (\u x. ?k2 z2 w2 g2 t1 nf2 vf2. u = Mach k2 z2 w2 (p + 100) g2 nf2 vf2 /\ x = elog_of t1 /\ (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) (elog_of t1) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 r /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h q)) (Mach r z w (p + 172) h nf vf) (elog_of t)" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 172 /\ kk 30 = p + 100 /\ kk 0 = B /\ kk 1 = r 20 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576"
    { apply start_call_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have pe "pp = p + 172" { assumption }
  have ru0 "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  unfold_at ru0 [pe]
  have ru1 "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc (p + 172) h nff vff)" { assumption }
  have e1 "kk 1 = r 20" { assumption }
  have hd "heard t (r 20) (\i. (h:num -> num) (B + i))" { assumption }
  have hk "heard t (kk 1) (\i. (h:num -> num) (B + i))" { rewrite [e1]; assumption }
  obtain "?G. (!x. G x ==> ?t1. x = elog_of t1 /\ (A0:num -> (num -> num) -> elog -> elog -> bool) (kk 1) (\i. h (B + i)) (elog_of t) (elog_of t1)) /\ evs (tlog R W) G (\u x. ?k2 z2 w2 g2 t1 nf2 vf2. u = Mach k2 z2 w2 (p + 100) g2 nf2 vf2 /\ x = elog_of t1 /\ E0 (kk 1) (\i. h (B + i)) (elog_of t) (elog_of t1) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 kk /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h q)) (Mach kk zz cc (p + 172) h nff vff) (elog_of t)"
    { apply main "h" "kk" "zz" "cc" "t" >> { assumption | arith | { unfold [fine_def]; split >> assumption } } }
  have gg "!x. G x ==> ?t1. x = elog_of t1 /\ (A0:num -> (num -> num) -> elog -> elog -> bool) (kk 1) (\i. h (B + i)) (elog_of t) (elog_of t1)" { assumption }
  have gt "ev_told A0 E0 t" { apply et_open; apply eo_heard "A0" "E0" "t" "r 20" "\i. (h:num -> num) (B + i)"; assumption }
  obtain "?k1. ends (tlog R W) (\x. ?t1. x = elog_of t1 /\ ev_told A0 E0 t1) k1 (\s1 e1. s1 = Mach kk zz cc (p + 172) h nff vff /\ e1 = elog_of t) (Mach r z c (p + 36) h nf vf) (elog_of t)"
    { apply runs_tlog "R" "W" "Mach r z c (p + 36) h nf vf" "Mach kk zz cc (p + 172) h nff vff" >> { assumption | { exists "t"; split { simp } { assumption } } } }
  have ev1 "evs (tlog R W) (\x. ?t1. x = elog_of t1 /\ ev_told A0 E0 t1) (\s1 e1. s1 = Mach kk zz cc (p + 172) h nff vff /\ e1 = elog_of t) (Mach r z c (p + 36) h nf vf) (elog_of t)"
    { apply ends_evs "tlog R W" "\x. ?t1. x = elog_of t1 /\ ev_told A0 E0 t1" "\s1 e1. s1 = Mach kk zz cc (p + 172) h nff vff /\ e1 = elog_of t" "k1"; assumption }
  unfold [evi_def]; right
  exists "\x. ?t1. x = elog_of t1 /\ ev_told A0 E0 t1"
  split
  { intro; exists "t1"; split { simp } { assumption } }
  { apply evs_seq "tlog R W" "\x. ?t1. x = elog_of t1 /\ ev_told A0 E0 t1" "\s1 e1. s1 = Mach kk zz cc (p + 172) h nff vff /\ e1 = elog_of t" >> { assumption | {
      intro_as "s1" "e1"; intro
      have q1 "s1 = Mach kk zz cc (p + 172) h nff vff" { assumption }
      have q2 "e1 = elog_of t" { assumption }
      rewrite [q1, q2]
      have gw "!x. G x ==> ?t1. x = elog_of t1 /\ ev_told A0 E0 t1"
        { intro; obtain "?t1. x = elog_of t1 /\ (A0:num -> (num -> num) -> elog -> elog -> bool) (kk 1) (\i. h (B + i)) (elog_of t) (elog_of t1)" { apply gg; assumption }
          exists "t1"; split { assumption } { apply et_open; apply eo_main "A0" "E0" "t1" "kk 1" "\i. (h:num -> num) (B + i)" "t" >> assumption } }
      have pw "!u x. (?k2 z2 w2 g2 t1 nf2 vf2. u = Mach k2 z2 w2 (p + 100) g2 nf2 vf2 /\ x = elog_of t1 /\ (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) (elog_of t) (elog_of t1) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 kk /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h q)) ==> ?t1. x = elog_of t1 /\ waits R W (ev_at p B sp A0 E0 W h0) u t1"
        { intro
          have ue "u = Mach k2 z2 w2 (p + 100) g2 nf2 vf2" { assumption }
          have m2 "!q. ~W q ==> (g2:num -> num) q = h q" { assumption }
          exists "t1"; split { assumption }
          { rewrite [ue]
            apply ev_back "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "kk" "k2" "z2" "w2" "g2" "t" "t1" "kk 1" "\i. (h:num -> num) (B + i)" "nf2" "vf2" >> { assumption | arith |
              { intro; have a "(g2:num -> num) q = h q" { apply m2; assumption }; rewrite [a]; apply same; assumption } } } }
      apply evs_weak "tlog R W" "G" "\x. ?t1. x = elog_of t1 /\ ev_told A0 E0 t1" "\u x. ?k2 z2 w2 g2 t1 nf2 vf2. u = Mach k2 z2 w2 (p + 100) g2 nf2 vf2 /\ x = elog_of t1 /\ (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) (elog_of t) (elog_of t1) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 kk /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h q)" "\u x. ?t1. x = elog_of t1 /\ waits R W (ev_at p B sp A0 E0 W h0) u t1" >> assumption } } }
qed
theorem ev_got: !R W p e off B sp A0 E0 h0 k z c h t n (b:num -> num) (g:num -> num) nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\
  k 19 = B /\ k 21 = 1048576 /\ k 20 < 1048576 /\ B + k 20 = k 1 /\ k 2 + k 20 = 1048576 /\ heard t (k 20) (\i. h (B + i)) /\
  n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\
  (!q. g q = (if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q)) ==>
  evi R W (ev_at p B sp A0 E0 W h0) (ev_told A0 E0) (Mach (UPDATE k 0 n) z c (p + 36) g nf vf) (Got n b t)
proof
  intro
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have hb "!q. (h:num -> num) q < 256" { assumption }
  have bb "!i. (b:num -> num) i < 256" { assumption }
  have ww "!i. i < n ==> W (k 1 + i)" { assumption }
  have gv "!q. (g:num -> num) q = (if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q)" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have gs "!q. (g:num -> num) q < 256" { intro; rewrite [gv]; cases "k 1 <= q /\ q < k 1 + n" { simp; apply bb } { simp; apply hb } }
  have gw "!q. ~W q ==> (g:num -> num) q = h0 q"
    { intro
      have nr "~(k 1 <= q /\ q < k 1 + n)"
        { intro
          obtain "?j. q = k 1 + j" { exists "DIFF q (k 1)"; apply diff_spec; arith }
          have qe "q = k 1 + j" { assumption }
          have w "W q" { rewrite [qe]; apply ww; arith }
          absurd }
      rewrite [gv]; simp [nr]; apply same; assumption }
  have gh "heard (Got n b t) (k 20 + n) (\i. (g:num -> num) (B + i))"
    { apply heard_got "t" "k 20" "h" "B" "n" "b" "g"
      { assumption }
      { intro; have nr "~(k 1 <= B + i /\ B + i < k 1 + n)" { intro; arith }; rewrite [gv]; simp [nr] }
      { intro; have in "k 1 <= k 1 + i /\ k 1 + i < k 1 + n" { split >> arith }
        have d "DIFF (k 1 + i) (k 1) = i" { apply diff_cancel }
        rewrite [gv]; simp [in, d] } }
  cases "0 < n"
  { unfold [evi_def]; left; apply ev_again "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> { { have a "UPDATE k 0 n 20 + UPDATE k 0 n 0 = k 20 + n" { simp [update_at, update_same] }; rewrite [a]; assumption } | assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } }
  { have e "k 20 + n = k 20" { arith }
    unfold_at gh [e]
    apply ev_main "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> { { have a "UPDATE k 0 n 20 = k 20" { simp [update_same] }; rewrite [a]; assumption } | assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } }
qed

theorem ev_read: !R W p e off B sp A0 E0 h0 k z c pc h t s1 t1 nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ at_read p B t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> evi R W (ev_at p B sp A0 E0 W h0) (ev_told A0 E0) s1 t1
proof
  intro
  have rd "at_read p B t k pc h" { assumption }
  unfold_at rd [at_read_def]
  have pe "pc = p + 32" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have p4 "pc + 4 = p + 36" { arith }
  obtain "?x. x = 0 /\ ~closed t /\ ~ended t" { exists "0"; split { simp } { apply heard_open "t" "k 20" "\i. (h:num -> num) (B + i)"; assumption } }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then (b:num -> num) (DIFF q (k 1)) else h q) nf vf" { assumption }
    have t1e "t1 = Got n b t" { assumption }
    rewrite [s1e, t1e, p4]
    apply ev_got "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "k" "z" "c" "h" "t" "n" "b" "(\q. if k 1 <= q /\ q < k 1 + n then (b:num -> num) (DIFF q (k 1)) else h q)" "nf" "vf" >> { assumption | { intro; simp [] } } }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    unfold [evi_def]; left; apply ev_fail36 "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply eo_heard "A0" "E0" "t" "k 20" "\i. (h:num -> num) (B + i)"; assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem ev_wstep: !R W p e off B sp A0 E0 h0 k z c pc h t s1 t1 nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ ev_write p B E0 t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (ev_at p B sp A0 E0 W h0) s1 t1
proof
  intro
  have wr "ev_write p B E0 t k pc h" { assumption }
  unfold_at wr [ev_write_def]
  have pe "pc = p + 140" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have p4 "pc + 4 = p + 144" { arith }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = Put n (\i. (h:num -> num) (k 1 + i)) t" { assumption }
    rewrite [s1e, t1e, p4]
    have sp2 "puts (Put n (\i. (h:num -> num) (k 1 + i)) t) t1' (k 23 + n) (\i. (h:num -> num) (B + 1048576 + i))"
      { apply puts_put { assumption } { intro; simp []; have e "B + 1048576 + (k 23 + i) = B + 1048576 + k 23 + i" { arith }; rewrite [e] } }
    apply ev_wrote_on "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "UPDATE k 0 n" "z" "c" "h" "Put n (\i. (h:num -> num) (k 1 + i)) t" "nf" "vf" >> {
      { exists "n0" "b0" "t0" "t1'"; conjs
        { assumption }
        { have a "UPDATE k 0 n 22 = k 22" { simp [update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 23 + UPDATE k 0 n 0 = k 23 + n" { simp [update_at, update_same] }; rewrite [a]; assumption } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply ev_fail144 "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply eo_put "A0" "E0" "t" "n0" "b0" "t0" "t1'" "k 23" "\i. (h:num -> num) (B + 1048576 + i)" "k 22" >> { assumption | arith } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem ev_xstep: !R W p e off B sp A0 E0 h0 k z c pc h t s1 t1 nf vf.
  ev_env R W p e off B sp A0 E0 h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ ev_exit p A0 E0 t k pc /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (ev_at p B sp A0 E0 W h0) s1 t1
proof
  intro
  have ex "ev_exit p A0 E0 t k pc" { assumption }
  unfold_at ex [ev_exit_def]
  have pd "pc = p + 68 \/ pc = p + 168" { assumption }
  have td "~closed t ==> ev_told A0 E0 (Exit (k 0) t)" { assumption }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have d "k 8 = 63 \/ k 8 = 64" { assumption }; cases d { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd } { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd } }
  { have s1e "s1 = Mach k z c pc h nf vf" { assumption }
    have t1e "t1 = Exit (k 0) t" { assumption }
    have nc "~closed t" { assumption }
    rewrite [s1e, t1e]
    apply ev_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach k z c pc h nf vf" "k" "z" "c" "pc" "h" "Exit (k 0) t" "nf" "vf" >> { assumption | { apply runs_rule1 } |
      { right; right; unfold [ev_exit_def]; conjs { assumption } { assumption } { apply td; assumption } { intro; have cl "closed (Exit (k 0) t)" { simp [closed_def] }; absurd } } } }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem ev_stop2: !R W p e off B sp A0 E0 h0. ev_env R W p e off B sp A0 E0 h0 ==>
  !r z c pc h t nf vf. ev_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro; apply ev_stop "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "r" "z" "c" "pc" "h" "t" "nf" "vf" >> assumption
qed

theorem ev_move: !R W p e off B sp A0 E0 h0. ev_env R W p e off B sp A0 E0 h0 ==>
  !s t s1 t1. ev_at p B sp A0 E0 W h0 s t /\ tnext s R W t s1 t1==> evi R W (ev_at p B sp A0 E0 W h0) (ev_told A0 E0) s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t s1 t1. ev_at p B sp A0 E0 W h0 s t ==> tnext s R W t s1 t1==> evi R W (ev_at p B sp A0 E0 W h0) (ev_told A0 E0) s1 t1"
    { apply mach_induct; intro
      have sa "ev_at p B sp A0 E0 W h0 (Mach x0 x1 x2 x3 x4 x5 x6) t" { assumption }
      have sv "svc x4 x3" { apply ev_stop "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" >> assumption }
      unfold_at sa [ev_at_def, at_def]
      have st "at_read p B t x0 x3 x4 \/ ev_write p B E0 t x0 x3 x4 \/ ev_exit p A0 E0 t x0 x3" { assumption }
      cases st
      { apply ev_read "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { unfold [evi_def]; left; apply ev_wstep "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { unfold [evi_def]; left; apply ev_xstep "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption } }
  intro; apply all "s" "t" "s1" "t1" >> assumption
qed

theorem ev_split_traces: !R W p e off B sp A0 E0 h0 r z c nf vf.
  ev_env R W p e off B sp A0 E0 h0 /\ fine r h0 /\ r 31 = sp ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> ev_told A0 E0 t2
proof
  intro
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  have init "waits R W (ev_at p B sp A0 E0 W h0) (Mach r z c p h0 nf vf) Quiet"
    { have env "ev_env R W p e off B sp A0 E0 h0" { assumption }
      unfold_at env [ev_env_def]
      obtain "?kk zz cc nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 32) h0 nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = 0 /\ kk 1 = B /\ kk 2 = 1048576"
        { apply start_first_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h0" "nf" "vf" >> { assumption | arith } }
      have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 32) h0 nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
      have e20 "kk 20 = 0" { assumption }
      apply ev_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c p h0 nf vf" "kk" "zz" "cc" "p + 32" "h0" "Quiet" "nff" "vff" >> { assumption | arith | { intro; simp } |
        { left; unfold [at_read_def]; conjs >> { assumption | arith | { rewrite [e20]; simp [heard_def] } } } } }
  have m "!s t s1 t1. ev_at p B sp A0 E0 W h0 s t /\ tnext s R W t s1 t1 ==> evi R W (ev_at p B sp A0 E0 W h0) (ev_told A0 E0) s1 t1" { apply ev_move "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0"; assumption }
  have k "!s t s2 t2. treaches R W s t s2 t2 ==> evi R W (ev_at p B sp A0 E0 W h0) (ev_told A0 E0) s t ==> ev_told A0 E0 t2"
    { apply evi_traces "R" "W" "ev_at p B sp A0 E0 W h0" "ev_told A0 E0"
      { apply ev_stop2 "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0"; assumption }
      { assumption }
      { intro; apply ev_ok "p" "B" "sp" "A0" "E0" "W" "h0" "s" "t"; assumption } }
  apply k "Mach r z c p h0 nf vf" "Quiet" "s2" "t2" >> { assumption | { unfold [evi_def]; left; assumption } }
qed

theorem ev_split_env: !R W p e off B sp n M Ag Z A1 A0 E0 h0.
  installed (start_split off) (within p e (fetch h0)) p /\
  svc h0 (p + 32) /\ svc h0 (p + 68) /\ svc h0 (p + 140) /\ svc h0 (p + 168) /\
  untouched W p e /\ p + 176 <= e /\ e < WORD /\ WADD p off = B /\ B + 2097152 < WORD /\
  (!i. i < 2097152 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)) /\
  MOD sp 16 = 0 /\ n <= sp /\ (!q. sp <= q + n /\ q < sp ==> R q /\ W q) /\
  meets2 tlog (sys_conv p e h0) n M Ag Z (p + 172) /\
  (!a b t0 d k m c. A1 a b t0 (Ev k m c (eapp d t0)) ==> A1 a b t0 (eapp d t0)) /\
  (!r h t x. r 0 = B /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ Ag r h (elog_of t) x /\ A1 (r 1) (\i. h (B + i)) (elog_of t) x ==> A0 (r 1) (\i. h (B + i)) (elog_of t) x) /\
  (!U V r h t. fine r h /\ B + 2097152 < WORD /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ (!i. i < 2097152 ==> U (B + i) /\ V (B + i)) ==>
     Z U V r h (elog_of t) (\v h1 x. E0 (r 1) (\i. h (B + i)) (elog_of t) x v (\i. h1 (B + 1048576 + i)) /\ A1 (r 1) (\i. h (B + i)) (elog_of t) x)) ==>
  ev_env R W p e off B sp A0 E0 h0
proof
  intro
  have buf "!i. i < 2097152 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)" { assumption }
  have stk "!q. sp <= q + n /\ q < sp ==> R q /\ W q" { assumption }
  have mt "meets2 tlog (sys_conv p e h0) n M Ag Z (p + 172)" { assumption }
  have back "!a b t0 d k m c. (A1:num -> (num -> num) -> elog -> elog -> bool) a b t0 (Ev k m c (eapp d t0)) ==> A1 a b t0 (eapp d t0)" { assumption }
  have cnd "!r h t x. r 0 = B /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x ==> (A0:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x" { assumption }
  have hz "!U V r h t. fine r h /\ B + 2097152 < WORD /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ (!i. i < 2097152 ==> U (B + i) /\ V (B + i)) ==> Z U V r h (elog_of t) (\v h1 x. (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x v (\i. h1 (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x)" { assumption }
  have ut "untouched W p e" { assumption }
  have uu "!q. p <= q /\ q < e ==> ~W q" { unfold_at ut [untouched_def]; assumption }
  unfold [ev_env_def]; conjs >> { assumption |
    { intro; use buf "i"; split >> assumption } |
    { intro
      have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
      have fn "fine r h" { assumption }
      have r31 "r 31 = sp" { assumption }
      have r30 "r 30 = p + 100" { assumption }
      have r0 "r 0 = B" { assumption }
      have r2 "r 2 = B + 1048576" { assumption }
      have r3 "r 3 = 1048576" { assumption }
      have en "evs (tlog R W) (Ag (c_args (sys_conv p e h0) (Mach r z w (p + 172) h nf vf)) (c_mem (sys_conv p e h0) (Mach r z w (p + 172) h nf vf)) (elog_of t)) (\u t1. c_leave (sys_conv p e h0) (Mach r z w (p + 172) h nf vf) u /\ (\v h1 x. (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x v (\i. h1 (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) (c_result (sys_conv p e h0) u) (c_mem (sys_conv p e h0) u) t1 /\ (!p1. ~c_own (sys_conv p e h0) (Mach r z w (p + 172) h nf vf) n p1 /\ ~M (c_args (sys_conv p e h0) (Mach r z w (p + 172) h nf vf)) p1 ==> c_mem (sys_conv p e h0) u p1 = c_mem (sys_conv p e h0) (Mach r z w (p + 172) h nf vf) p1)) (Mach r z w (p + 172) h nf vf) (elog_of t)"
        { apply meets2_at "tlog" "sys_conv p e h0" "n" "M" "Ag" "Z" "p + 172" "R" "W" "Mach r z w (p + 172) h nf vf" "elog_of t" "\v h1 x. (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x v (\i. h1 (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x"
          { assumption }
          { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] | { intro; apply same; apply uu >> assumption } } }
          { unfold [sys_conv_parts]; rewrite [regs_def]; split { unfold [stack_def]; rewrite [r31]; conjs >> assumption } { assumption } }
          { unfold [sys_conv_parts]; rewrite [regs_def, memory_def]; apply hz >> { assumption | arith | { intro; rewrite [r31]; use buf "i"; conjs >> assumption } } } }
      have e1 "evs (tlog R W) (Ag r h (elog_of t)) (\u x. (mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) (Mach r z w (p + 172) h nf vf) (elog_of t)" { unfold_at en [sys_conv_parts, regs_def, memory_def, r30, r31]; assumption }
      have e1e "evs (tlog R W) (Ag r h (elog_of t)) (\u x. ((mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) /\ (?t1. x = elog_of t1)) (Mach r z w (p + 172) h nf vf) (elog_of t)"
        { have k "!t0. elog_of t = elog_of t0 ==> evs (tlog R W) (Ag r h (elog_of t)) (\u x. ((mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) /\ (?t1. x = elog_of t1)) (Mach r z w (p + 172) h nf vf) (elog_of t)"
            { apply evs_elog0 "R" "W" "Ag r h (elog_of t)" "\u x. (mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)" "Mach r z w (p + 172) h nf vf" "elog_of t"; assumption }
          apply k "t"; rewrite [] }
      have e2 "evs (tlog R W) (Ag r h (elog_of t)) (\u x. (((mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) /\ (?t1. x = elog_of t1)) /\ fines u /\ (!q. ~W q ==> memory u q = h q)) (Mach r z w (p + 172) h nf vf) (elog_of t)"
        { apply evs_keep "tlog R W" "Ag r h (elog_of t)" "\u x. ((mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) /\ (?t1. x = elog_of t1)" "\u. fines u /\ (!q. ~W q ==> memory u q = h q)"
          { assumption }
          { intro
            have kk "(!q. ~W q ==> memory s1 q = memory s q) /\ (fines s ==> fines s1)" { apply tlog_keeps "R" "W" "s" "t'" "s1" "t1"; assumption }
            have k1 "!q. ~W q ==> memory s1 q = memory s q" { cases kk; assumption }
            have k2 "fines s ==> fines s1" { cases kk; assumption }
            have m0 "!q. ~W q ==> memory s q = h q" { assumption }
            split { apply k2; assumption } { intro; have a "memory s1 q = memory s q" { apply k1; assumption }; rewrite [a]; apply m0; assumption } }
          { rewrite [fines_def]; assumption }
          { intro; rewrite [memory_def] } }
      have e3 "evs (tlog R W) (\x. (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (?t1. x = elog_of t1) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) (\u x. (((mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) /\ (?t1. x = elog_of t1)) /\ fines u /\ (!q. ~W q ==> memory u q = h q)) (Mach r z w (p + 172) h nf vf) (elog_of t)"
        { apply evs_bound "tlog R W" "Ag r h (elog_of t)" "\u x. (((mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) /\ (?t1. x = elog_of t1)) /\ fines u /\ (!q. ~W q ==> memory u q = h q)" "\x. (?t1. x = elog_of t1) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x" "\x. (?t1. x = elog_of t1) /\ (?d. x = eapp d (elog_of t))"
          { intro_as "u" "x"; intro; split { exists "t1"; assumption } { assumption } }
          { intro_as "s" "x" "s1" "x1"; intro
            have tl "tlog R W s x s1 x1" { assumption }
            have xe "x = eapp d (elog_of t)" { assumption }
            have x1e "?t2. x1 = elog_of t2" { have a "tlog R W s x s1 x1" { assumption }; unfold_at a [tlog_def]; exists "t1'"; assumption }
            have gr "x1 = x \/ ?k m (c:num -> num). x1 = Ev k m c x" { apply tlog_grow "R" "W" "s" "x" "s1" "x1"; assumption }
            cases gr
            { have a "x1 = x" { assumption }; rewrite [a]; conjs >> { { exists "t1"; assumption } | { exists "d"; assumption } | { intro; split >> { { exists "t1"; assumption } | assumption } } } }
            { have a "x1 = Ev k m c x" { assumption }
              conjs
              { assumption }
              { exists "Ev k m c d"; rewrite [a, xe, eapp_def] }
              { intro; split { exists "t1"; assumption }
                { rewrite [xe]; apply back "r 1" "\i. h (B + i)" "elog_of t" "d" "k" "m" "c"
                  have b "(A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x1" { assumption }
                  unfold_at b [a, xe]; assumption } } } }
          { assumption }
          { exists "t"; simp [] } { exists "Enil"; rewrite [eapp_def] } }
      exists "\x. (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (?t1. x = elog_of t1) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x"
      split
      { intro; exists "t1"; split { assumption } { have xe "x = elog_of t1" { assumption }; have ax "(A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x" { assumption }; have ag "(Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x" { assumption }; unfold_at ax [xe]; unfold_at ag [xe]; apply cnd "r" "h" "t" "elog_of t1" >> assumption } }
      { apply evs_weak "tlog R W" "\x. (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (?t1. x = elog_of t1) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x" "\x. (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (?t1. x = elog_of t1) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x" "\u x. (((mpc u = p + 100 /\ abi (regs u) r) /\ ((E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i)) /\ (A1:num -> (num -> num) -> elog -> elog -> bool) (r 1) (\i. h (B + i)) (elog_of t) x) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h p1)) /\ (?t1. x = elog_of t1)) /\ fines u /\ (!q. ~W q ==> memory u q = h q)" "\u x. ?k2 z2 w2 g2 t1 nf2 vf2. u = Mach k2 z2 w2 (p + 100) g2 nf2 vf2 /\ x = elog_of t1 /\ (E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) (elog_of t1) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 r /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h q)"
          { intro; conjs >> { assumption | { exists "t1"; assumption } } }
          { intro_as "u" "x"; intro
            use mach_cases "u"
            have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
            have pc "mpc u = p + 100" { assumption }
            have pe "x3 = p + 100" { unfold_at pc [ue, mpc_def]; assumption }
            have ab "abi (regs u) r" { assumption }
            have fs "fines u" { assumption }
            have mk "!q. ~W q ==> memory u q = h q" { assumption }
            have ev "(E0:num -> (num -> num) -> elog -> elog -> num -> (num -> num) -> bool) (r 1) (\i. h (B + i)) (elog_of t) x (regs u 0) (\i. memory u (B + 1048576 + i))" { assumption }
            have xe "x = elog_of t1" { assumption }
            unfold_at ab [ue, regs_def]
            unfold_at fs [ue, fines_def]
            unfold_at mk [ue, memory_def]
            unfold_at ev [ue, regs_def, memory_def, xe]
            exists "x0" "x1" "x2" "x4" "t1" "x5" "x6"
            conjs >> { assumption | { rewrite [ue, pe] } } }
          { assumption } }
    } }
qed

define contract_ev P K N (E:seq -> num -> seq -> bool) (t:elog) (Q:num -> seq -> elog -> bool) =
  P /\ (!e w v. reads_only e /\ ecount e <= K /\ elen e <= N /\ E w v (gread e) ==> Q v w (eapp e t));

theorem tread: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 63 /\ k 0 = 0 /\ G (elog_of t) /\
  (!n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) ==>
     ends (tlog R W) G j P (Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf) (elog_of (Got n b t))) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have rd "!n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf) (elog_of (Got n b t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 63" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 0) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + 0 then (\i. 0) (DIFF x (k 1)) else h x) nf vf" "elog_of (Got 0 (\i. 0) t)"
    apply tlog_tnext; rewrite [tnext_def]; right; left
    conjs >> { assumption | { exists "0" "\i:num. 0"; conjs >> { arith | simp } } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { unfold_at tx [tnext_def]; assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have se "s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf" { assumption }
      have ue "u1 = Got n b t" { assumption }
      rewrite [se, te, ue]; apply rd; conjs >> assumption }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
      have ue "u1 = t" { assumption }
      rewrite [se, te, ue]; apply er >> assumption }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "p" "nf" "vf" "t" "s1" "u1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } } }
qed

theorem seg_go: !R W lo hi h0 s G (P:mach -> elog -> bool) t.
  untouched W lo hi /\ (!q. ~W q ==> memory s q = h0 q) /\ G (elog_of t) /\
  (?u. reaches (within lo hi (fetch h0)) R W s u /\ evs (tlog R W) G P u (elog_of t)) ==> evs (tlog R W) G P s (elog_of t)
proof
  intro
  have ru "runs R W s u"
    { have x "!h1. (!q. ~W q ==> memory s q = h1 q) /\ (!p h. (!q. ~W q ==> h q = h1 q) ==> within lo hi (fetch h0) p = Undefined \/ fetch h p = within lo hi (fetch h0) p) ==> runs R W s u" { apply reaches_runs "within lo hi (fetch h0)" "R" "W" "s" "u"; assumption }
      apply x "h0" >> { assumption | { intro; apply fetch_fixed "W" "lo" "hi" "h0" "p" "h" >> assumption } } }
  obtain "?k. ends (tlog R W) G k (\s1 e1. s1 = u /\ e1 = elog_of t) s (elog_of t)" { apply runs_tlog >> assumption }
  have ev "evs (tlog R W) G (\s1 e1. s1 = u /\ e1 = elog_of t) s (elog_of t)" { apply ends_evs "tlog R W" "G" "\s1 e1. s1 = u /\ e1 = elog_of t" "k"; assumption }
  apply evs_seq "tlog R W" "G" "\s1 e1. s1 = u /\ e1 = elog_of t" >> { assumption | { intro; have a "s1 = u" { assumption }; have b "t1 = elog_of t" { assumption }; rewrite [a, b]; assumption } }
qed

theorem tlog_mem: !R W s e s1 e1 h0. tlog R W s e s1 e1 ==> (!q. ~W q ==> memory s q = h0 q) ==> (!q. ~W q ==> memory s1 q = h0 q)
proof
  intro
  have k "(!q. ~W q ==> memory s1 q = memory s q) /\ (fines s ==> fines s1)" { apply tlog_keeps "R" "W" "s" "e" "s1" "e1"; assumption }
  have a "memory s1 q = memory s q" { cases k; apply h4; assumption }
  rewrite [a]; apply h2; assumption
qed

theorem evs_inv: !R W G (P:mach -> elog -> bool) h0 s t. evs (tlog R W) G P s (elog_of t) ==> fines s ==> (!q. ~W q ==> memory s q = h0 q) ==>
  evs (tlog R W) G (\u x. (P u x /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q)) s (elog_of t)
proof
  intro
  have e "evs (tlog R W) G (\u y. (P:mach -> elog -> bool) u y /\ ?t1. y = elog_of t1) s (elog_of t)"
    { have m "!t1. elog_of t = elog_of t1 ==> evs (tlog R W) G (\u y. (P:mach -> elog -> bool) u y /\ ?t1. y = elog_of t1) s (elog_of t)" { apply evs_elog0; assumption }
      apply m "t"; simp }
  apply evs_keep "tlog R W" "G" "\u y. (P:mach -> elog -> bool) u y /\ ?t1. y = elog_of t1" "\u. fines u /\ (!q. ~W q ==> memory u q = h0 q)" >> { assumption | { split >> assumption } | {
    intro
    have k "(!q. ~W q ==> memory s1 q = memory s' q) /\ (fines s' ==> fines s1)" { apply tlog_keeps "R" "W" "s'" "t'" "s1" "t1"; assumption }
    have k1 "!q. ~W q ==> memory s1 q = memory s' q" { cases k; assumption }
    have k2 "fines s' ==> fines s1" { cases k; assumption }
    have m0 "!q. ~W q ==> memory s' q = h0 q" { assumption }
    split { apply k2; assumption } { intro; have a "memory s1 q = memory s' q" { apply k1; assumption }; rewrite [a]; apply m0; assumption } } }
qed

theorem call_ev: !sv lo hi h0 R W n M (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z pre post Am (S:num -> bool) d r z c p h t G (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) (P:mach -> elog -> bool) nf vf.
  installed (mcode pre (Cons (Blr 29) (mcode post Nil))) (within lo hi (fetch h0)) p /\ p + mlen pre + 4 + mlen post < WORD /\
  fine r h /\ stack R W r n /\ untouched W lo hi /\ (!q. ~W q ==> h q = h0 q) /\
  meets2 tlog (sys_conv lo hi h0) n M A Z (r 29) /\
  tucked pre sv /\ tucked post sv /\
  (!x j. j < 8 ==> moved pre x j = (x:num -> num) (Am j)) /\
  (!x k. k 19 = moved pre x 19 /\ k 20 = moved pre x 20 /\ k 21 = moved pre x 21 /\ k 22 = moved pre x 22 /\ k 23 = moved pre x 23 /\ k 24 = moved pre x 24 /\ k 25 = moved pre x 25 /\ k 26 = moved pre x 26 /\ k 27 = moved pre x 27 /\ k 28 = moved pre x 28 ==>
     moved post k d = k 0 /\ (!y. y < 10 ==> ~(y = d) /\ S y ==> moved post k y = x y)) /\
  (!g. (!j. j < 8 ==> g j = r (Am j)) ==> Z (safe R r n) (safe W r n) g h (elog_of t) (Q g)) /\
  G (elog_of t) /\
  (!g x. (!j. j < 8 ==> g j = r (Am j)) ==> A g h (elog_of t) x ==> G x) /\
  (!g v h1 x. (!j. j < 8 ==> g j = r (Am j)) ==> Q g v h1 x ==> G x) /\
  (!k z1 c1 h1 g t1 nf1 vf1. Q g (k d) h1 (elog_of t1) /\ (!y. y < 10 /\ ~(y = d) /\ S y ==> k y = r y) /\ (!j. j < 8 ==> g j = r (Am j)) /\ moves_out sv n (M g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 /\ (!q. ~W q ==> h1 q = h0 q) ==>
     ?u. reaches (within lo hi (fetch h0)) R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1 nf1 vf1) u /\ evs (tlog R W) G P u (elog_of t1)) ==>
  ?u. reaches (within lo hi (fetch h0)) R W (Mach r z c p h nf vf) u /\ evs (tlog R W) G P u (elog_of t)
proof
  intro
  have code "installed (mcode pre (Cons (Blr 29) (mcode post Nil))) (within lo hi (fetch h0)) p" { assumption }
  have tf "!p. tame (within lo hi (fetch h0) p)" { apply tame_within; intro; apply tame_fetch }
  have hm "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have un0 "untouched W lo hi" { assumption }
  have ag "!g x. (!j. j < 8 ==> g j = r ((Am:num -> num) j)) ==> (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) g h (elog_of t) x ==> G x" { assumption }
  have qg "!g v h1 x. (!j. j < 8 ==> g j = r ((Am:num -> num) j)) ==> (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) g v h1 x ==> G x" { assumption }
  have av "!y. outs sv y ==> avoids pre y" { intro; apply tucked_avoids "pre" "sv" "y" >> assumption }
  have aw "!y. outs sv y ==> avoids post y" { intro; apply tucked_avoids "post" "sv" "y" >> assumption }
  have pa "!x j. j < 8 ==> moved pre x j = (x:num -> num) ((Am:num -> num) j)" { assumption }
  have s1 "reaches (within lo hi (fetch h0)) R W (Mach r z c p h nf vf) (Mach (moved pre r) z c (p + mlen pre) h nf vf) /\ installed (Cons (Blr 29) (mcode post Nil)) (within lo hi (fetch h0)) (p + mlen pre)"
    { apply moves_run { assumption } { arith } }
  unfold_at s1 [installed_def]
  have i1 "within lo hi (fetch h0) (p + mlen pre) = Blr 29" { assumption }
  have c3 "installed (mcode post Nil) (within lo hi (fetch h0)) (p + mlen pre + 4)" { assumption }
  have w1 "WADD (p + mlen pre) 4 = p + mlen pre + 4" { apply wadd_small { simp } { arith } }
  have o29 "outs sv 29" { unfold [outs_def]; right; simp [outer_def] }
  have o31 "outs sv 31" { unfold [outs_def]; right; simp [outer_def] }
  have preo "!y. outs sv y ==> moved pre r y = r y" { intro; apply moved_other; apply av; assumption }
  have posto "!k y. outs sv y ==> moved post k y = (k:num -> num) y" { intro; apply moved_other; apply aw; assumption }
  have b29 "moved pre r 29 = r 29" { apply preo; assumption }
  have b31 "moved pre r 31 = r 31" { apply preo; assumption }
  have enter "reaches (within lo hi (fetch h0)) R W (Mach r z c p h nf vf) (Mach (UPDATE (moved pre r) 30 (p + mlen pre + 4)) z c (r 29) h nf vf)"
    { apply reaches_trans "within lo hi (fetch h0)" "R" "W" "Mach r z c p h nf vf" "Mach (moved pre r) z c (p + mlen pre) h nf vf" { assumption }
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
  have ua "!j. j < 8 ==> u j = r ((Am:num -> num) j)"
    { intro
      have ne "~(j = 30)" { intro; arith }
      have e1 "u j = moved pre r j" { apply uo; assumption }
      have e2 "moved pre r j = r ((Am:num -> num) j)" { apply pa; assumption }
      rewrite [e1, e2] }
  have u31 "u 31 = r 31"
    { have x1 "u 31 = moved pre r 31" { apply uo; simp }
      rewrite [x1, b31] }
  have fu "fine u h"
    { have t "fines (Mach u z c (r 29) h nf vf)"
        { apply reaches_fine "within lo hi (fetch h0)" "R" "W" "Mach r z c p h nf vf" { assumption } { assumption } { rewrite [fines_def]; assumption } }
      unfold_at t [fines_def]; assumption }
  have su "stack R W u n"
    { have t "stack R W r n" { assumption }
      unfold_at t [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
  have sf "safe R u n = safe R r n" { unfold [safe_def, u31]; simp }
  have sw "safe W u n = safe W r n" { unfold [safe_def, u31]; simp }
  have zu "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R u n) (safe W u n) u h (elog_of t) (Q u)"
    { rewrite [sf, sw]
      have t "!g. (!j. j < 8 ==> g j = r ((Am:num -> num) j)) ==> (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R r n) (safe W r n) g h (elog_of t) (Q g)" { assumption }
      apply t; assumption }
  unfold_at zu [safe_def]
  have ux "!q. lo <= q /\ q < hi ==> ~W q" { have a "untouched W lo hi" { assumption }; unfold_at a [untouched_def]; assumption }
  have inm "!x. lo <= x /\ x < hi ==> (h:num -> num) x = h0 x" { intro; apply hm; apply ux >> assumption }
  have cev "evs (tlog R W) ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) u h (elog_of t)) (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> memory v p = h p)) (Mach u z c (r 29) h nf vf) (elog_of t)"
    { have m "meets2 tlog (sys_conv lo hi h0) n (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z (r 29)" { assumption }
      have x "evs (tlog R W) ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args (sys_conv lo hi h0) (Mach u z c (r 29) h nf vf)) (c_mem (sys_conv lo hi h0) (Mach u z c (r 29) h nf vf)) (elog_of t)) (\v t1. c_leave (sys_conv lo hi h0) (Mach u z c (r 29) h nf vf) v /\ (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (c_result (sys_conv lo hi h0) v) (c_mem (sys_conv lo hi h0) v) t1 /\ (!p. ~c_own (sys_conv lo hi h0) (Mach u z c (r 29) h nf vf) n p /\ ~(M:(num -> num) -> num -> bool) (c_args (sys_conv lo hi h0) (Mach u z c (r 29) h nf vf)) p ==> c_mem (sys_conv lo hi h0) v p = c_mem (sys_conv lo hi h0) (Mach u z c (r 29) h nf vf) p)) (Mach u z c (r 29) h nf vf) (elog_of t)"
        { apply meets2_at "tlog" "sys_conv lo hi h0" "n" "M" "A" "Z" "r 29" "R" "W" "Mach u z c (r 29) h nf vf" "elog_of t" "Q u"
          { assumption }
          { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] } }
          { unfold [sys_conv_parts]; rewrite [regs_def]; conjs >> assumption }
          { unfold [sys_conv_parts]; rewrite [regs_def, memory_def]; assumption } }
      unfold_at x [sys_conv_parts, regs_def, memory_def]; assumption }
  have gw "!x. (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) u h (elog_of t) x ==> G x" { intro; apply ag "u" >> assumption }
  have cev2 "evs (tlog R W) G (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> memory v p = h p)) (Mach u z c (r 29) h nf vf) (elog_of t)"
    { apply evs_weak "tlog R W" "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) u h (elog_of t)" "G" "\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> memory v p = h p)" "\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> memory v p = h p)" >> { assumption | { intro; apply gw; assumption } | { intro; conjs >> assumption } } }
  have cev3 "evs (tlog R W) G (\x y. (((mpc x = u 30 /\ abi (regs x) u) /\ (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (regs x 0) (memory x) y /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> memory x p = h p)) /\ (?t1. y = elog_of t1)) /\ fines x /\ (!q. ~W q ==> memory x q = h0 q)) (Mach u z c (r 29) h nf vf) (elog_of t)"
    { apply evs_inv >> { assumption | { rewrite [fines_def]; assumption } | { intro; rewrite [memory_def]; apply hm; assumption } } }
  have callee "evs (tlog R W) G P (Mach u z c (r 29) h nf vf) (elog_of t)"
    { apply evs_seq "tlog R W" "G" "\x y. (((mpc x = u 30 /\ abi (regs x) u) /\ (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (regs x 0) (memory x) y /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> memory x p = h p)) /\ (?t1. y = elog_of t1)) /\ fines x /\ (!q. ~W q ==> memory x q = h0 q)" >> { assumption | {
        intro_as "v" "lg"; intro
        use mach_cases "v"
        have ve "v = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
        have ye "lg = elog_of t1" { assumption }
        have pc "x3 = p + mlen pre + 4" { have a "mpc v = u 30" { assumption }; unfold_at a [ve, mpc_def, u30]; assumption }
        have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> x0 y = (u:num -> num) y" { have a "abi (regs v) u" { assumption }; unfold_at a [ve, regs_def, abi_def]; assumption }
        have qv "(Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (x0 0) x4 (elog_of t1)" { have a "(Q:(num -> num) -> num -> (num -> num) -> elog -> bool) u (regs v 0) (memory v) lg" { assumption }; unfold_at a [ve, regs_def, memory_def, ye]; assumption }
        have mem "!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> x4 p = h p" { have a "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> memory v p = h p" { assumption }; unfold_at a [ve, memory_def, u31]; assumption }
        have fv "fine x0 x4" { have a "fines v" { assumption }; unfold_at a [ve, fines_def]; assumption }
        have mv "!q. ~W q ==> x4 q = h0 q" { have a "!q. ~W q ==> memory v q = h0 q" { assumption }; unfold_at a [ve, memory_def]; assumption }
        rewrite [ve, ye, pc]
        have s3 "reaches (within lo hi (fetch h0)) R W (Mach x0 x1 x2 (p + mlen pre + 4) x4 x5 x6) (Mach (moved post x0) x1 x2 (p + mlen pre + 4 + mlen post) x4 x5 x6) /\ installed Nil (within lo hi (fetch h0)) (p + mlen pre + 4 + mlen post)"
          { apply moves_run { assumption } { arith } }
        have kk "!y. 19 <= y /\ y < 29 ==> x0 y = moved pre r y"
          { intro
            have e1 "x0 y = (u:num -> num) y" { apply keep; left; split >> arith }
            have e2 "u y = moved pre r y" { apply uo; intro; arith }
            rewrite [e1, e2] }
        have pf "!x k. k 19 = moved pre x 19 /\ k 20 = moved pre x 20 /\ k 21 = moved pre x 21 /\ k 22 = moved pre x 22 /\ k 23 = moved pre x 23 /\ k 24 = moved pre x 24 /\ k 25 = moved pre x 25 /\ k 26 = moved pre x 26 /\ k 27 = moved pre x 27 /\ k 28 = moved pre x 28 ==> moved post k d = k 0 /\ (!y. y < 10 ==> ~(y = d) /\ (S:num -> bool) y ==> moved post k y = x y)" { assumption }
        obtain "?e. e = 0 /\ moved post x0 d = x0 0 /\ (!y. y < 10 ==> ~(y = d) /\ (S:num -> bool) y ==> moved post x0 y = r y)"
          { exists "0"; split { simp } { apply pf; conjs >> { apply kk; simp } } }
        have ko "!y. outs sv y ==> moved post x0 y = r y"
          { intro
            have o "outs sv y" { assumption }
            have e1 "moved post x0 y = x0 y" { apply posto; assumption }
            have e4 "moved pre r y = r y" { apply preo; assumption }
            unfold_at o [outs_def, outer_def]
            have dis "19 <= y /\ y < 29 /\ ~has sv y \/ 16 <= y /\ y < 19 \/ 29 <= y /\ y < 30 \/ 31 <= y /\ y < 64 \/ 192 <= y" { assumption }
            have e2 "x0 y = (u:num -> num) y" { apply keep; cases dis { left; split >> arith } { left; split >> arith } { left; split >> arith } { left; split >> arith } { right; assumption } }
            have e3 "u y = moved pre r y" { apply uo; intro; cases dis >> arith }
            rewrite [e1, e2, e3, e4] }
        have f29 "moved post x0 29 = r 29" { apply ko; assumption }
        have f31 "moved post x0 31 = r 31" { apply ko; assumption }
        have fk "fine (moved post x0) x4" { apply reach_fine "within lo hi (fetch h0)" "R" "W" "x0" "x1" "x2" "p + mlen pre + 4" "x4" "moved post x0" "x1" "x2" "p + mlen pre + 4 + mlen post" "x4" "x5" "x6" "x5" "x6" >> { { cases s3; assumption } | assumption } }
        have sk "stack R W (moved post x0) n" { have st "stack R W r n" { assumption }; unfold_at st [stack_def]; unfold [stack_def, f31]; conjs >> assumption }
        have nx "!k z1 c1 h1 g t1 nf1 vf1. (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) g (k d) h1 (elog_of t1) /\ (!y. y < 10 /\ ~(y = d) /\ (S:num -> bool) y ==> k y = r y) /\ (!j. j < 8 ==> g j = r ((Am:num -> num) j)) /\ moves_out sv n ((M:(num -> num) -> num -> bool) g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 /\ (!q. ~W q ==> h1 q = h0 q) ==> ?u. reaches (within lo hi (fetch h0)) R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1 nf1 vf1) u /\ evs (tlog R W) G (P:mach -> elog -> bool) u (elog_of t1)" { assumption }
        obtain "?w. reaches (within lo hi (fetch h0)) R W (Mach (moved post x0) x1 x2 (p + mlen pre + 4 + mlen post) x4 x5 x6) w /\ evs (tlog R W) G (P:mach -> elog -> bool) w (elog_of t1)"
          { apply nx "moved post x0" "x1" "x2" "x4" "u" "t1" >> { assumption
            | { have e "moved post x0 d = x0 0" { assumption }; rewrite [e]; assumption }
            | { intro; have t "!y. y < 10 ==> ~(y = d) /\ (S:num -> bool) y ==> moved post x0 y = r y" { assumption }; apply t >> assumption }
            | { unfold [moves_out_def]; split { assumption } { intro; apply mem; assumption } } } }
        have gt "G (elog_of t1)" { apply qg "u" "x0 0" "x4" >> assumption }
        apply seg_go "R" "W" "lo" "hi" "h0" "Mach x0 x1 x2 (p + mlen pre + 4) x4 x5 x6" "G" "P" "t1" >> { assumption | { intro; rewrite [memory_def]; apply mv; assumption } | {
          exists "w"; split { apply reaches_trans "within lo hi (fetch h0)" "R" "W" "Mach x0 x1 x2 (p + mlen pre + 4) x4 x5 x6" "Mach (moved post x0) x1 x2 (p + mlen pre + 4 + mlen post) x4 x5 x6" >> { { cases s3; assumption } | assumption } } { assumption } } } } } }
  exists "Mach r z c p h nf vf"; split { apply reaches_rule1 }
  apply seg_go "R" "W" "lo" "hi" "h0" "Mach r z c p h nf vf" "G" "P" "t" >> { assumption | { intro; rewrite [memory_def]; apply hm; assumption } | { exists "Mach u z c (r 29) h nf vf"; split >> assumption } }
qed

theorem within_same: !lo hi h0 h1. (!x. lo <= x /\ x < hi ==> h1 x = h0 x) ==> within lo hi (fetch h1) = within lo hi (fetch h0)
proof
  intro; ext; unfold [within_def]
  cases "lo <= x /\ x + 4 <= hi"
  { have a "(lo <= x <=> T) /\ (x + 4 <= hi <=> T)" { split >> simp }
    have e0 "h1 x = h0 x" { apply h1 >> { cases h2; arith } }
    have e1 "h1 (x + 1) = h0 (x + 1)" { apply h1 >> { cases h2; arith } }
    have e2 "h1 (x + 2) = h0 (x + 2)" { apply h1 >> { cases h2; arith } }
    have e3 "h1 (x + 3) = h0 (x + 3)" { apply h1 >> { cases h2; arith } }
    unfold [fetch_def]; rewrite [a, e0, e1, e2, e3] }
  { rewrite [h2, cond_false] }
qed

theorem sys_same: !lo hi m0 m1 n M (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z q.
  meets2 tlog (sys_conv lo hi m0) n M A Z q ==> (!x. lo <= x /\ x < hi ==> m1 x = m0 x) ==> meets2 tlog (sys_conv lo hi m1) n M A Z q
proof
  intro; unfold_at h1 [meets2_def, sys_conv_parts]; unfold [meets2_def, sys_conv_parts]; intro
  apply h1 >> { assumption | {
    conjs >> { assumption | { intro; have b "memory s x = m1 x" { apply h5 >> assumption }; rewrite [b]; apply h2 >> assumption } } } }
qed

theorem reaches_mem: !f R W s u. reaches f R W s u ==> !q. ~W q ==> memory u q = memory s q
proof
  apply reaches_induct
  { intro; simp [] }
  { intro
    use mach_cases "s"
    have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have a "memory t q = memory (step s f R W) q" { apply h1; assumption }
    note b go_memory "f x3" "R" "W" "x0" "x1" "x2" "x3" "x4" "q" "x5" "x6"
    rewrite [a, se, step_def, memory_def]
    have c "memory (go (f x3) R W x0 x1 x2 x3 x4 x5 x6) q = x4 q" { apply b; assumption }
    rewrite [c] }
qed

define evg lo hi (m0:num -> num) R W G (P:mach -> elog -> bool) s t = (!x. lo <= x /\ x < hi ==> memory s x = m0 x) ==> evs (tlog R W) G P s t;

theorem evg_here: !lo hi m0 R W G (P:mach -> elog -> bool) s t. P s t ==> evg lo hi m0 R W G P s t
proof
  intro; unfold [evg_def]; intro; apply evs_rule1; assumption
qed

theorem seg_go2: !R W lo hi m0 s G (P:mach -> elog -> bool) t.
  untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> memory s x = m0 x) /\ G (elog_of t) /\
  (?u. reaches (within lo hi (fetch m0)) R W s u /\ evg lo hi m0 R W G P u (elog_of t)) ==> evs (tlog R W) G P s (elog_of t)
proof
  intro
  have ut "untouched W lo hi" { assumption }
  have uu "!q. lo <= q /\ q < hi ==> ~W q" { unfold_at ut [untouched_def]; assumption }
  have ag "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }
  have ws "within lo hi (fetch (memory s)) = within lo hi (fetch m0)" { apply within_same; assumption }
  have ru "reaches (within lo hi (fetch (memory s))) R W s u" { rewrite [ws]; assumption }
  have ka "!x. lo <= x /\ x < hi ==> memory u x = m0 x"
    { intro
      have a "memory u x = memory s x" { apply reaches_mem "within lo hi (fetch m0)" "R" "W" "s" "u" { assumption } { apply uu >> assumption } }
      rewrite [a]; apply ag >> assumption }
  have eu "evs (tlog R W) G P u (elog_of t)" { have a "(!x. lo <= x /\ x < hi ==> memory u x = m0 x) ==> evs (tlog R W) G P u (elog_of t)" { have b "evg lo hi m0 R W G P u (elog_of t)" { assumption }; unfold_at b [evg_def]; assumption }
      apply a; assumption }
  apply seg_go "R" "W" "lo" "hi" "memory s" "s" "G" "P" "t" >> { assumption | { intro; simp [] } | { exists "u"; split >> assumption } }
qed

theorem call_ev2: !sv lo hi m0 f R W n M (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z pre post Am (S:num -> bool) d r z c p h t G (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) (P:mach -> elog -> bool) nf vf.
  installed (mcode pre (Cons (Blr 29) (mcode post Nil))) f p /\ p + mlen pre + 4 + mlen post < WORD /\
  f = within lo hi (fetch m0) /\ fine r h /\ stack R W r n /\ meets2 tlog (sys_conv lo hi m0) n M A Z (r 29) /\
  tucked pre sv /\ tucked post sv /\
  (!x j. j < 8 ==> moved pre x j = (x:num -> num) (Am j)) /\
  (!x k. k 19 = moved pre x 19 /\ k 20 = moved pre x 20 /\ k 21 = moved pre x 21 /\ k 22 = moved pre x 22 /\ k 23 = moved pre x 23 /\ k 24 = moved pre x 24 /\ k 25 = moved pre x 25 /\ k 26 = moved pre x 26 /\ k 27 = moved pre x 27 /\ k 28 = moved pre x 28 ==>
     moved post k d = k 0 /\ (!y. y < 10 ==> ~(y = d) /\ S y ==> moved post k y = x y)) /\
  (!g. (!j. j < 8 ==> g j = r (Am j)) ==> Z (safe R r n) (safe W r n) g h (elog_of t) (Q g)) /\
  untouched W lo hi /\ G (elog_of t) /\
  (!g x. (!j. j < 8 ==> g j = r (Am j)) ==> A g h (elog_of t) x ==> G x) /\
  (!g v h1 x. (!j. j < 8 ==> g j = r (Am j)) ==> Q g v h1 x ==> G x) /\
  (!k z1 c1 h1 g t1 nf1 vf1. Q g (k d) h1 (elog_of t1) /\ (!y. y < 10 /\ ~(y = d) /\ S y ==> k y = r y) /\ (!j. j < 8 ==> g j = r (Am j)) /\ moves_out sv n (M g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 ==>
     ?u. reaches f R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1 nf1 vf1) u /\ evg lo hi m0 R W G P u (elog_of t1)) ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\ evg lo hi m0 R W G P u (elog_of t)
proof
  intro
  have fe "f = within lo hi (fetch m0)" { assumption }
  have ut "untouched W lo hi" { assumption }
  have uu "!q. lo <= q /\ q < hi ==> ~W q" { unfold_at ut [untouched_def]; assumption }
  have nx "!k z1 c1 h1 g t1 nf1 vf1. (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) g (k d) h1 (elog_of t1) /\ (!y. y < 10 /\ ~(y = d) /\ (S:num -> bool) y ==> k y = r y) /\ (!j. j < 8 ==> g j = r ((Am:num -> num) j)) /\ moves_out sv n ((M:(num -> num) -> num -> bool) g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 ==> ?u. reaches f R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1 nf1 vf1) u /\ evg lo hi m0 R W G (P:mach -> elog -> bool) u (elog_of t1)" { assumption }
  exists "Mach r z c p h nf vf"; split { apply reaches_rule1 }
  unfold [evg_def]; intro
  have ag "!x. lo <= x /\ x < hi ==> memory (Mach r z c p h nf vf) x = m0 x" { assumption }
  have hm "!x. lo <= x /\ x < hi ==> h x = m0 x" { intro; have a "memory (Mach r z c p h nf vf) x = m0 x" { apply ag >> assumption }; unfold_at a [memory_def]; assumption }
  have ws "within lo hi (fetch h) = within lo hi (fetch m0)" { apply within_same; assumption }
  have fh "f = within lo hi (fetch h)" { rewrite [fe, ws] }
  have hf "within lo hi (fetch h) = f" { rewrite [fh] }
  have m3 "meets2 tlog (sys_conv lo hi h) n M A Z (r 29)" { apply sys_same "lo" "hi" "m0" >> { assumption | { intro; apply hm >> assumption } } }
  obtain "?u. reaches (within lo hi (fetch h)) R W (Mach r z c p h nf vf) u /\ evs (tlog R W) G P u (elog_of t)"
    { apply call_ev "sv" "lo" "hi" "h" "R" "W" "n" "M" "A" "Z" "pre" "post" "Am" "S" "d" "r" "z" "c" "p" "h" "t" "G" "Q" "P" "nf" "vf" >> { { rewrite [hf]; assumption } | assumption | { intro; simp [] } | {
        intro_as "k" "z1" "c1" "h1" "g" "t1"; intro
        have hk "!q. ~W q ==> h1 q = h q" { assumption }
        obtain "?w. reaches f R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1 nf1 vf1) w /\ evg lo hi m0 R W G (P:mach -> elog -> bool) w (elog_of t1)" { apply nx "k" "z1" "c1" "h1" "g" "t1" >> assumption }
        have ka "!x. lo <= x /\ x < hi ==> h1 x = m0 x" { intro; have a "h1 x = h x" { apply hk; apply uu >> assumption }; rewrite [a]; apply hm >> assumption }
        have wa "!x. lo <= x /\ x < hi ==> memory w x = m0 x"
          { intro; have a "memory w x = memory (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1 nf1 vf1) x" { apply reaches_mem "f" "R" "W" { assumption } { apply uu >> assumption } }
            rewrite [a, memory_def]; apply ka >> assumption }
        have ev "evs (tlog R W) G P w (elog_of t1)" { have a "(!x. lo <= x /\ x < hi ==> memory w x = m0 x) ==> evs (tlog R W) G (P:mach -> elog -> bool) w (elog_of t1)" { have b "evg lo hi m0 R W G (P:mach -> elog -> bool) w (elog_of t1)" { assumption }; unfold_at b [evg_def]; assumption }; apply a; assumption }
        exists "w"; split { rewrite [hf]; assumption } { assumption } } } }
  apply seg_go "R" "W" "lo" "hi" "h" "Mach r z c p h nf vf" "G" "P" "t" >> { assumption | { intro; simp [memory_def] } | { exists "u"; split >> assumption } }
qed

theorem frame_ev_core: !sv C lo hi m0 q n m body E v (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z a R W r z c h t (Q:num -> (num -> num) -> elog -> bool) nf vf.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 + a /\ MOD a 16 = 0 /\ installed (gfunc sv body v a) (within lo hi (fetch m0)) q /\ q + size (gfunc sv body v a) < WORD /\
  (!U V r h t Q. fine r h /\ Z U V r h t Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!r h t. A r h t t) /\
  (!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. f = within lo hi (fetch m0) /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\
      evg lo hi m0 R W (A r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ A r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)) /\
  fine r h /\ stack R W r m /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ Z (safe R r m) (safe W r m) r h (elog_of t) Q ==>
  evs (tlog R W) (A r h (elog_of t)) (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~(r 31 <= p + m /\ p < r 31) /\ ~owned E (lens r) r p ==> memory u p = h p)) (Mach r z c q h nf vf) (elog_of t)
proof
  intro
  have inner "(!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. f = within lo hi (fetch m0) /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>     ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\       evg lo hi m0 R W ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ A r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t))" { assumption }
  have arefl "!r h t. (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h t t" { assumption }
  have hag "!x. lo <= x /\ x < hi ==> h x = m0 x" { assumption }
  have ut "untouched W lo hi" { assumption }
  have uu "!q. lo <= q /\ q < hi ==> ~W q" { unfold_at ut [untouched_def]; assumption }
  obtain "?f. f = within lo hi (fetch m0)" { exists "within lo hi (fetch m0)"; simp [] }
  have fdef "f = within lo hi (fetch m0)" { assumption }
  have fback "within lo hi (fetch m0) = f" { rewrite [fdef] }
  have tm "!p. tame (f p)" { rewrite [fdef]; apply tame_within; intro; apply tame_fetch }
  have code00 "installed (gfunc sv body v a) f q" { rewrite [fdef]; assumption }
  have own0 "!U V r h t Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> !q. owned E (lens r) r q ==> V q" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R r m) (safe W r m) r h (elog_of t) Q" { assumption }
  have fn "fine r h" { assumption }
  have ow "!q. owned E (lens r) r q ==> ~(r 31 <= q + m /\ q < r 31)"
    { intro1; intro1
      have sw "safe W r m q'" { apply own0 "safe R r m" "safe W r m" "r" "h" "elog_of t" "Q" >> assumption }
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
  have s1 "reaches f R W (Mach u z c (q + 4) h nf vf) (Mach u z c (q + 4 + clen sv) (pushed sv 0 u h) nf vf) /\ installed (Cons (Adr 29 (16 + C + size body)) (app body (Cons (Mov 0 v) (lcode sv 0 (Cons (Addsp (96 + a)) (Cons Ret Nil)))))) f (q + 4 + clen sv)"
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
  have enter "reaches f R W (Mach r z c q h nf vf) (Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h) nf vf)"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, sub, back]
      apply reaches_trans "f" "R" "W" "Mach u z c (q + 4) h nf vf" "Mach u z c (q + 4 + C) (pushed sv 0 u h) nf vf" { assumption }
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
    { apply reach_fine "f" "R" "W" "r" "z" "c" "q" "h" "UPDATE u 29 (q + size (gfunc sv body v a))" "z" "c" "q + 4 + C + 4" "pushed sv 0 u h" "nf" "vf" "nf" "vf" >> assumption }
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
  have epi "!k z1 w1 h1 x nf1 vf1. (Q:num -> (num -> num) -> elog -> bool) (k v) h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q) /\ (!q. ~W q ==> h1 q = h q) /\ (?t1. x = elog_of t1) ==> evs (tlog R W) ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~(r 31 <= p + m /\ p < r 31) /\ ~owned E (lens r) r p ==> memory u p = h p)) (Mach k z1 w1 (q + 4 + C + 4 + size body) h1 nf1 vf1) x"
    { intro
      have ga "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x" { assumption }
      have hk "!q. ~W q ==> h1 q = h q" { assumption }
      have xe "x = elog_of t1" { assumption }
      have qq "(Q:num -> (num -> num) -> elog -> bool) (k v) h1 x" { assumption }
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
      have s3 "reaches f R W (Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + C + 4 + size body + 4) h1 nf1 vf1) (Mach (popped sv 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + C + 4 + size body + 4 + clen sv) h1 nf1 vf1) /\ installed (Cons (Addsp (96 + a)) (Cons Ret Nil)) f (q + 4 + C + 4 + size body + 4 + clen sv)"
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
      have fin "reaches f R W (Mach k z1 w1 (q + 4 + C + 4 + size body) h1 nf1 vf1) (Mach (UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31)) z1 w1 (r 30) h1 nf1 vf1)"
        {
          apply reaches_rule2; rewrite [step_def, i3, go_def, w4]
          apply reaches_trans "f" "R" "W" "Mach (UPDATE k 0 (k v)) z1 w1 (q + 4 + C + 4 + size body + 4) h1 nf1 vf1" "Mach (popped sv 0 (UPDATE k 0 (k v)) h1) z1 w1 (q + 4 + C + 4 + size body + 4 + C) h1 nf1 vf1" { assumption }
          apply reaches_rule2; rewrite [step_def, i4, go_def, w5, p31, w6]
          apply reaches_rule2; rewrite [step_def, i5, go_def, f30]
          apply reaches_rule1 }
      have gb "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) (elog_of t1)" { have a "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x" { assumption }; unfold_at a [xe]; assumption }
      have qb "(Q:num -> (num -> num) -> elog -> bool) (k v) h1 (elog_of t1)" { have a "(Q:num -> (num -> num) -> elog -> bool) (k v) h1 x" { assumption }; unfold_at a [xe]; assumption }
      rewrite [xe]
      apply seg_go2 "R" "W" "lo" "hi" "m0" "Mach k z1 w1 (q + 4 + C + 4 + size body) h1 nf1 vf1" "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)" "(\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~(r 31 <= p + m /\ p < r 31) /\ ~owned E (lens r) r p ==> memory u p = h p))" "t1" >> { assumption |
        { intro; rewrite [memory_def]; have a "h1 x' = h x'" { apply hk; apply uu >> assumption }; rewrite [a]; apply hag >> assumption } |
        { exists "Mach (UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31)) z1 w1 (r 30) h1 nf1 vf1"; split { rewrite [fback]; assumption }
          { apply evg_here; rewrite [mpc_def, regs_def, memory_def]
            conjs >> {
            { have e1 "UPDATE (popped sv 0 (UPDATE k 0 (k v)) h1) 31 (r 31) 0 = popped sv 0 (UPDATE k 0 (k v)) h1 0" { apply update_same; simp }
              have no0 "has sv 0 <=> F" { split { intro; absurd } { intro; absurd } }
              rewrite [e1, pop, no0, cond_false, update_at]; assumption } |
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
                  have nf "~(y = 0)" { intro; cases range >> arith }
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
                  rewrite [e2, e3, e4] } } } |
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
              rewrite [e1, e2] } | { simp [] } } } } }
    }
  have ev1 "evs (tlog R W) ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) (Mach r z c q h nf vf) (elog_of t)"
    { obtain "?w. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) w /\ evg lo hi m0 R W ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) w (elog_of t)"
        { apply inner "R" "W" "r" "z" "c" "h" "t" "Q" "sp" "f" >> assumption }
      apply seg_go2 "R" "W" "lo" "hi" "m0" "Mach r z c q h nf vf" "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)" "(\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)))" "t" >> { assumption |
        { intro; rewrite [memory_def]; apply hag >> assumption } | { apply arefl } |
        { exists "w"; split { rewrite [fback]; apply reaches_trans "f" "R" "W" "Mach r z c q h nf vf" "Mach (UPDATE u 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 u h) nf vf" { assumption }; rewrite [ud]; assumption } { assumption } } } }
  have ev2 "evs (tlog R W) ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u x. (at u (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)) /\ (?t1. x = elog_of t1)) /\ fines u /\ (!q. ~W q ==> memory u q = h q)) (Mach r z c q h nf vf) (elog_of t)"
    { apply evs_inv >> { assumption | { rewrite [fines_def]; assumption } | { intro; rewrite [memory_def] } } }
  apply evs_seq "tlog R W" "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)" "(\u x. (at u (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)) /\ (?t1. x = elog_of t1)) /\ fines u /\ (!q. ~W q ==> memory u q = h q))" >> { assumption | {
    intro_as "u1" "x"; intro
    use mach_cases "u1"
    have ue "u1 = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have at1 "at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))" { assumption }
    unfold_at at1 [ue, at_def]
    have mw "!q. ~W q ==> x4 q = h q" { have a "!q. ~W q ==> memory u1 q = h q" { assumption }; unfold_at a [ue, memory_def]; assumption }
    have pe "x3 = q + 4 + C + 4 + size body" { assumption }
    rewrite [ue, pe]
    apply epi >> { assumption | { exists "t1"; assumption } } } }
qed

theorem evg_weak: !lo hi m0 R W G (P:mach -> elog -> bool) P1 s t. evg lo hi m0 R W G P s t ==> (!u x. P u x ==> P1 u x) ==> evg lo hi m0 R W G P1 s t
proof
  intro; unfold [evg_def]; intro
  have a "(!x. lo <= x /\ x < hi ==> memory s x = m0 x) ==> evs (tlog R W) G P s t" { have b "evg lo hi m0 R W G P s t" { assumption }; unfold_at b [evg_def]; assumption }
  have e "evs (tlog R W) G P s t" { apply a; assumption }
  apply evs_weak "tlog R W" "G" "G" "P" "P1" >> { assumption | { intro; assumption } }
qed

theorem func_frame_ev: !sv C lo hi m0 q n m body E v (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z a.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 + a /\ MOD a 16 = 0 /\ (!r h t. A r h t t) /\ installed (gfunc sv body v a) (within lo hi (fetch m0)) q /\ q + size (gfunc sv body v a) < WORD /\
  (!U V r h t Q. fine r h /\ Z U V r h t Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\
  (!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. f = within lo hi (fetch m0) /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\
      evg lo hi m0 R W (A r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ A r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)) ==>
  meets2 tlog (sys_conv lo hi m0) m (\r. owned E (lens r) r) A Z q
proof
  intro
  have zt "!U V r h t Q. (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  unfold [meets2_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (\p. R p /\ ~(regs s 31 <= p + m /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + m /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  obtain "?t0. t = elog_of t0" { apply zt "\p. R p /\ ~(regs s 31 <= p + m /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + m /\ p < regs s 31)" "regs s" "memory s" "t" "Q"; assumption }
  have te "t = elog_of t0" { assumption }
  have pc "mpc s = q" { assumption }
  have fn "fine (regs s) (memory s)" { assumption }
  have ag "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }
  have st "stack R W (regs s) m" { assumption }
  have pc2 "x3 = q" { have a "mpc s = q" { assumption }; unfold_at a [se, mpc_def]; assumption }
  unfold_at fn [se, regs_def, memory_def]
  unfold_at ag [se, memory_def]
  unfold_at st [se, regs_def]
  unfold_at zz [se, regs_def, memory_def, te]
  rewrite [se, regs_def, memory_def, te, pc2]
  apply frame_ev_core "sv" "C" "lo" "hi" "m0" "q" "n" "m" "body" "E" "v" "A" "Z" "a" "R" "W" "x0" "x1" "x2" "x4" "t0" "Q" "x5" "x6" >> { assumption | { unfold [safe_def]; assumption } }
qed

theorem func_direct_ev: !sv C lo hi m0 q n m body E v (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 /\ (!r h t. A r h t t) /\ installed (hfunc sv body v) (within lo hi (fetch m0)) q /\ q + size (hfunc sv body v) < WORD /\
  (!U V r h t Q. fine r h /\ Z U V r h t Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\
  (!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. f = within lo hi (fetch m0) /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\
      evg lo hi m0 R W (A r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ A r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)) ==>
  meets2 tlog (sys_conv lo hi m0) m (\r. owned E (lens r) r) A Z q
proof
  intro
  have ob "(!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. f = within lo hi (fetch m0) /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>     ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\       evg lo hi m0 R W ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ A r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t))" { have o "(!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. f = within lo hi (fetch m0) /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>     ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\       evg lo hi m0 R W ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ A r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t))" { assumption }; unfold_at o [hfunc_same]; assumption }
  have ins "installed (hfunc sv body v) (within lo hi (fetch m0)) q" { assumption }
  have sz "q + size (hfunc sv body v) < WORD" { assumption }
  unfold_at ins [hfunc_same]; unfold_at sz [hfunc_same]
  apply func_frame_ev "sv" "C" "lo" "hi" "m0" "q" "n" "m" "body" "E" "v" "A" "Z" "0" >> { assumption | arith | simp | {
    intro
    obtain "?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\ evg lo hi m0 R W ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)) (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)"
      { have s0 "r 31 = sp + 96" { arith }
        apply ob "R" "W" "r" "z" "c" "h" "t" "Q" "sp" "f" >> assumption }
    exists "u"; split { assumption }
    apply evg_weak "lo" "hi" "m0" "R" "W" "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t)" "\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))" >> { assumption | {
      intro_as "u2" "x"; intro
      use mach_cases "u2"
      have ue "u2 = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
      rewrite [ue, at_def]
      have a1 "at u2 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h (elog_of t) x /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v 0)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))" { assumption }
      unfold_at a1 [ue, at_def]
      have mm "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> x4 q = pushed sv 0 (UPDATE r 31 sp) h q" { assumption }
      conjs >> { assumption | { intro; apply mm >> assumption } } } } } }
qed

define evok (x:elog) = T;

define code_is f lo hi (m0:num -> num) = (f = within lo hi (fetch m0));

theorem evg_mono: !lo hi m0 R W G G1 (P:mach -> elog -> bool) P1 s t. evg lo hi m0 R W G P s t ==> (!x. G x ==> G1 x) ==> (!u x. P u x ==> P1 u x) ==> evg lo hi m0 R W G1 P1 s t
proof
  intro; unfold [evg_def]; intro
  have a "(!x. lo <= x /\ x < hi ==> memory s x = m0 x) ==> evs (tlog R W) G P s t" { have b "evg lo hi m0 R W G P s t" { assumption }; unfold_at b [evg_def]; assumption }
  have e "evs (tlog R W) G P s t" { apply a; assumption }
  apply evs_weak "tlog R W" "G" "G1" "P" "P1" >> assumption
qed

theorem call_t: !sv lo hi m0 f R W n M Z pre post Am (S:num -> bool) d r z c p h (Q:(num -> num) -> num -> (num -> num) -> elog -> bool) t (P:mach -> elog -> bool) nf vf.
  installed (mcode pre (Cons (Blr 29) (mcode post Nil))) f p /\ p + mlen pre + 4 + mlen post < WORD /\
  code_is f lo hi m0 /\ fine r h /\ stack R W r n /\ meets2 tlog (sys_conv lo hi m0) n M anyl Z (r 29) /\
  tucked pre sv /\ tucked post sv /\
  (!x j. j < 8 ==> moved pre x j = (x:num -> num) (Am j)) /\
  (!x k. k 19 = moved pre x 19 /\ k 20 = moved pre x 20 /\ k 21 = moved pre x 21 /\ k 22 = moved pre x 22 /\ k 23 = moved pre x 23 /\ k 24 = moved pre x 24 /\ k 25 = moved pre x 25 /\ k 26 = moved pre x 26 /\ k 27 = moved pre x 27 /\ k 28 = moved pre x 28 ==>
     moved post k d = k 0 /\ (!y. y < 10 ==> ~(y = d) /\ S y ==> moved post k y = x y)) /\
  (!g. (!j. j < 8 ==> g j = r (Am j)) ==> Z (safe R r n) (safe W r n) g h (elog_of t) (Q g)) /\
  untouched W lo hi /\
  (!k z1 c1 h1 g t1 nf1 vf1. Q g (k d) h1 (elog_of t1) /\ (!y. y < 10 /\ ~(y = d) /\ S y ==> k y = r y) /\ (!j. j < 8 ==> g j = r (Am j)) /\ moves_out sv n (M g) r h k h1 /\ fine k h1 /\ stack R W k n /\ k 29 = r 29 /\ k 31 = r 31 ==>
     ?u. reaches f R W (Mach k z1 c1 (p + mlen pre + 4 + mlen post) h1 nf1 vf1) u /\ evg lo hi m0 R W evok P u (elog_of t1)) ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\ evg lo hi m0 R W evok P u (elog_of t)
proof
  intro
  have fe "f = within lo hi (fetch m0)" { have a "code_is f lo hi m0" { assumption }; unfold_at a [code_is_def]; assumption }
  apply call_ev2 "sv" "lo" "hi" "m0" "f" "R" "W" "n" "M" "anyl" "Z" "pre" "post" "Am" "S" "d" "r" "z" "c" "p" "h" "t" "evok" "Q" "P" "nf" "vf" >> { assumption | { unfold [evok_def] } | { intro; unfold [evok_def] } }
qed

define liftq (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h (t:elog) (Q:num -> (num -> num) -> elog -> bool) =
  (?t0. t = elog_of t0) /\ Z U V r h (\v h1. Q v h1 t);

theorem tlog_lift: !lo hi m0 q n M Z. meets (within lo hi (fetch m0)) q n M Z ==> meets2 tlog (sys_conv lo hi m0) n M anyl (liftq Z) q
proof
  intro; unfold [meets2_def, sys_conv_parts]; intro
  have mt "!R W r z c h (Q:num -> (num -> num) -> bool) nf vf. fine r h /\ stack R W r n /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) r h Q ==> ?k z1 c1 h1 nf1 vf1. reaches (within lo hi (fetch m0)) R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = h p)" { have a "meets (within lo hi (fetch m0)) q n M Z" { assumption }; unfold_at a [meets_def]; assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have lz "liftq Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  unfold_at lz [liftq_def, se, regs_def, memory_def]
  have te "t = elog_of t0" { assumption }
  have pc2 "x3 = q" { have a "mpc s = q" { assumption }; unfold_at a [se, mpc_def]; assumption }
  have ag "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have a "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at a [se, memory_def]; assumption }
  have fn "fine x0 x4" { have a "fine (regs s) (memory s)" { assumption }; unfold_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s) n" { assumption }; unfold_at a [se, regs_def]; assumption }
  obtain "?k z1 c1 h1 nf1 vf1. reaches (within lo hi (fetch m0)) R W (Mach x0 x1 x2 q x4 x5 x6) (Mach k z1 c1 (x0 30) h1 nf1 vf1) /\ (Q:num -> (num -> num) -> elog -> bool) (k 0) h1 t /\ abi k x0 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> h1 p = x4 p)"
    { apply mt "R" "W" "x0" "x1" "x2" "x4" "\v h1. (Q:num -> (num -> num) -> elog -> bool) v h1 t" >> { assumption | { unfold [safe_def]; assumption } } }
  rewrite [se, regs_def, memory_def, te, pc2]
  apply seg_go2 "R" "W" "lo" "hi" "m0" "Mach x0 x1 x2 q x4 x5 x6" "anyl x0 x4 (elog_of t0)" >> { assumption | { intro; rewrite [memory_def]; apply ag >> assumption } | { unfold [anyl_def] } | {
    exists "Mach k z1 c1 (x0 30) h1 nf1 vf1"; split { assumption }
    apply evg_here; rewrite [mpc_def, regs_def, memory_def]
    have qq "(Q:num -> (num -> num) -> elog -> bool) (k 0) h1 t" { assumption }
    conjs >> { assumption | simp | { unfold_at qq [te]; assumption } } } }
qed

theorem func_direct_t: !sv C lo hi m0 q n m body E v Z.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 /\ installed (hfunc sv body v) (within lo hi (fetch m0)) q /\ q + size (hfunc sv body v) < WORD /\
  (!U V r h t Q. fine r h /\ Z U V r h t Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\
  (!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. code_is f lo hi m0 /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\
      evg lo hi m0 R W evok (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)) ==>
  meets2 tlog (sys_conv lo hi m0) m (\r. owned E (lens r) r) anyl Z q
proof
  intro
  have ob "(!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. code_is f lo hi m0 /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>     ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\       evg lo hi m0 R W evok (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t))" { assumption }
  apply func_direct_ev "sv" "C" "lo" "hi" "m0" "q" "n" "m" "body" "E" "v" "anyl" "Z" >> { assumption | arith | simp | { intro; unfold [anyl_def] } | {
    intro
    obtain "?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\ evg lo hi m0 R W evok (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)"
      { apply ob "R" "W" "r" "z" "c" "h" "t" "Q" "sp" "f" >> { assumption | { unfold [code_is_def]; assumption } } }
    exists "u"; split { assumption }
    apply evg_mono "lo" "hi" "m0" "R" "W" "evok" "anyl r h (elog_of t)" "(\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)))" >> { assumption | { intro; unfold [anyl_def] } | {
      intro_as "u2" "x"; intro
      use mach_cases "u2"
      have ue "u2 = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
      rewrite [ue, at_def, anyl_def]
      have a1 "at u2 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 x /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (hfunc sv body v)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))" { assumption }
      unfold_at a1 [ue, at_def]
      conjs >> { assumption | simp | { intro; have mm "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q ==> x4 q = pushed sv 0 (UPDATE r 31 sp) h q" { assumption }; apply mm >> assumption } } } } } }
qed

theorem func_frame_t: !sv C lo hi m0 q n m body E v Z a.
  clen sv = C /\ slen sv <= 96 /\ has sv 29 /\ has sv 30 /\ ~has sv 31 /\ ~has sv 0 /\
  m = n + 96 + a /\ MOD a 16 = 0 /\ installed (gfunc sv body v a) (within lo hi (fetch m0)) q /\ q + size (gfunc sv body v a) < WORD /\
  (!U V r h t Q. fine r h /\ Z U V r h t Q ==> !q. owned E (lens r) r q ==> V q) /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\
  (!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. code_is f lo hi m0 /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ Z (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>
    ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\
      evg lo hi m0 R W evok (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)) ==>
  meets2 tlog (sys_conv lo hi m0) m (\r. owned E (lens r) r) anyl Z q
proof
  intro
  have ob "(!R W r z c h t (Q:num -> (num -> num) -> elog -> bool) sp f nf vf. code_is f lo hi m0 /\ untouched W lo hi /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ fine r h /\ stack R W r m /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (safe R r m) (safe W r m) r h (elog_of t) Q /\ r 31 = sp + 96 + a /\ (!x. sp + 96 <= x /\ x < sp + 96 + a ==> R x /\ W x) /\ fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) (pushed sv 0 (UPDATE r 31 sp) h) /\ stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) n /\ (!x. x < sp \/ sp + 96 <= x ==> (pushed sv 0 (UPDATE r 31 sp) h) x = h x) /\ installed body f (q + 4 + C + 4) /\ q + 4 + C + 4 + size body < WORD ==>     ?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\       evg lo hi m0 R W evok (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ Q (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t))" { assumption }
  apply func_frame_ev "sv" "C" "lo" "hi" "m0" "q" "n" "m" "body" "E" "v" "anyl" "Z" "a" >> { assumption | arith | simp | { intro; unfold [anyl_def] } | {
    intro
    obtain "?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a))) z c (q + 4 + C + 4) (pushed sv 0 (UPDATE r 31 sp) h) nf vf) u /\ evg lo hi m0 R W evok (\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))) u (elog_of t)"
      { apply ob "R" "W" "r" "z" "c" "h" "t" "Q" "sp" "f" >> { assumption | { unfold [code_is_def]; assumption } } }
    exists "u"; split { assumption }
    apply evg_mono "lo" "hi" "m0" "R" "W" "evok" "anyl r h (elog_of t)" "(\u1 t1. at u1 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 t1 /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q)))" >> { assumption | { intro; unfold [anyl_def] } | {
      intro_as "u2" "x"; intro
      use mach_cases "u2"
      have ue "u2 = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
      rewrite [ue, at_def, anyl_def]
      have a1 "at u2 (\k z1 w1 p1 h1. p1 = q + 4 + C + 4 + size body /\ (Q:num -> (num -> num) -> elog -> bool) (k v) h1 x /\ (!y. outs sv y ==> k y = UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc sv body v a)) y) /\ (!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> h1 q = pushed sv 0 (UPDATE r 31 sp) h q))" { assumption }
      unfold_at a1 [ue, at_def]
      conjs >> { assumption | simp | { intro; have mm "!q. ~(sp <= q + n /\ q < sp) /\ ~owned E (lens r) r q /\ ~(sp + 96 <= q /\ q < sp + 96 + a) ==> x4 q = pushed sv 0 (UPDATE r 31 sp) h q" { assumption }; apply mm >> assumption } } } } } }
qed

define contract_evn P K N (E:(num -> seq) -> num -> seq -> bool) (t:elog) (Q:num -> (num -> seq) -> elog -> bool) =
  P /\ (!e w v. reads_only e /\ ecount e <= K /\ elen e <= N /\ E w v (gread e) ==> Q v w (eapp e t));

theorem gread_len: !e. sq_len (gread e) = elen e
proof intro; unfold [gread_def, sq_len_of] qed

theorem elen_app: !a b. elen (eapp a b) = elen a + elen b
proof apply elog_induct { intro; rewrite [eapp_def, elen_def]; arith } { intro; rewrite [eapp_def, elen_def, h1]; arith } qed

theorem ecount_app: !a b. ecount (eapp a b) = ecount a + ecount b
proof apply elog_induct { intro; rewrite [eapp_def, ecount_def]; arith } { intro; rewrite [eapp_def, ecount_def, h1]; arith } qed

theorem ro_app: !a b. reads_only a /\ reads_only b ==> reads_only (eapp a b)
proof apply elog_induct { intro; rewrite [eapp_def]; assumption } { intro; unfold_at h2 [reads_only_def]; rewrite [eapp_def, reads_only_def]; split { assumption } { apply h1 >> assumption } } qed

define evlog (t:elog) = ?t0. t = elog_of t0;

define route_event selr (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) Y U V (a:num -> num) h t Q =
  (a selr = 0 /\ Z U V a h t Q) \/ (~(a selr = 0) /\ Y U V (UPDATE a selr (DIFF (a selr) 1)) h t Q);

define route_exit selr (A1:(num -> num) -> (num -> num) -> elog -> elog -> bool) A2 (a:num -> num) h t t1 =
  (a selr = 0 /\ A1 a h t t1) \/ (~(a selr = 0) /\ A2 (UPDATE a selr (DIFF (a selr) 1)) h t t1);

define pick2_8 (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) Y U V (a:num -> num) h t Q =
  (a 8 = 0 /\ Z U V a h t Q) \/ (~(a 8 = 0) /\ Y U V (UPDATE a 8 (DIFF (a 8) 1)) h t Q);

define pickA8 (A1:(num -> num) -> (num -> num) -> elog -> elog -> bool) A2 (a:num -> num) h t t1 =
  (a 8 = 0 /\ A1 a h t t1) \/ (~(a 8 = 0) /\ A2 (UPDATE a 8 (DIFF (a 8) 1)) h t t1);

theorem tlog_route: !selr lo hi m0 q s n (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool).
  selr < 16 /\ route_code selr s (within lo hi (fetch m0)) q /\ q + 12 + s < WORD /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) /\
  meets2 tlog (sys_conv lo hi m0) n M1 anyl Z (q + 12) /\ meets2 tlog (sys_conv lo hi m0) n M2 anyl Y (q + 12 + s) ==>
  meets2 tlog (sys_conv lo hi m0) n (route_writes selr M1 M2) anyl (route_event selr Z Y) q
proof
  intro
  have zl "!U V r h t Q. (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have yl "!U V r h t Q. (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have mz "meets2 tlog (sys_conv lo hi m0) n M1 anyl Z (q + 12)" { assumption }
  have my "meets2 tlog (sys_conv lo hi m0) n M2 anyl Y (q + 12 + s)" { assumption }
  obtain "?f. f = within lo hi (fetch m0)" { exists "within lo hi (fetch m0)"; simp [] }
  have fdef "f = within lo hi (fetch m0)" { assumption }
  have fback "within lo hi (fetch m0) = f" { rewrite [fdef] }
  have code "route_code selr s f q" { rewrite [fdef]; assumption }
  unfold_at code [route_code_def, installed_def]
  have i1 "f q = Cbz selr 12" { assumption }
  have e2 "q + 4 + 4 = q + 8" { arith }
  have i2 "f (q + 4) = Subi selr selr 1" { assumption }
  have i3a "f (q + 4 + 4) = Branch (4 + s)" { assumption }
  unfold_at i3a [e2]
  have i3 "f (q + 8) = Branch (4 + s)" { assumption }
  unfold [meets2_def, sys_conv_parts]; intro
  use mach_cases "s'"
  have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s' = q" { assumption }; unfold_at a [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have a "fine (regs s') (memory s')" { assumption }; unfold_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s') n" { assumption }; unfold_at a [se, regs_def]; assumption }
  have ag "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have a "!x. lo <= x /\ x < hi ==> memory s' x = m0 x" { assumption }; unfold_at a [se, memory_def]; assumption }
  have ut "untouched W lo hi" { assumption }
  have pk "route_event selr Z Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t (Q:num -> (num -> num) -> elog -> bool)"
    { have a "route_event selr Z Y (\p. R p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (\p. W p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (regs s') (memory s') t (Q:num -> (num -> num) -> elog -> bool)" { assumption }
      unfold_at a [se, regs_def, memory_def]; assumption }
  unfold_at pk [route_event_def]
  have either "(x0 selr = 0 /\ Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t (Q:num -> (num -> num) -> elog -> bool)) \/ (~(x0 selr = 0) /\ Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 selr (DIFF (x0 selr) 1)) x4 t (Q:num -> (num -> num) -> elog -> bool))" { assumption }
  have words "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  rewrite [se, regs_def, memory_def, pq]
  cases "x0 selr = 0"
  { have zero "x0 selr = 0" { assumption }
    have zz "Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t (Q:num -> (num -> num) -> elog -> bool)" { cases either { assumption } { absurd } }
    obtain "?t0. t = elog_of t0" { apply zl "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "x0" "x4" "t" "Q"; assumption }
    have te "t = elog_of t0" { assumption }
    have w "WADD q 12 = q + 12" { apply wadd_small { simp } { arith } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 12) x4 x5 x6" { rewrite [step_def, i1, go_def, zero, w]; simp }
    have ev "evs (tlog R W) (anyl x0 x4 t) (\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t"
      { have a "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) t) (\u t1. c_leave (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6) u /\ (Q:num -> (num -> num) -> elog -> bool) (c_result (sys_conv lo hi m0) u) (c_mem (sys_conv lo hi m0) u) t1 /\ (!p. ~c_own (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6) n p /\ ~M1 (c_args (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) p ==> c_mem (sys_conv lo hi m0) u p = c_mem (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6) p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t"
          { apply meets2_at "tlog" "sys_conv lo hi m0" "n" "M1" "anyl" "Z" "q + 12" "R" "W" "Mach x0 x1 x2 (q + 12) x4 x5 x6" "t" "Q"
            { assumption }
            { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] | { intro; apply ag >> assumption } } }
            { unfold [sys_conv_parts]; rewrite [regs_def]; conjs >> assumption }
            { unfold [sys_conv_parts]; rewrite [regs_def, memory_def]; assumption } }
        unfold_at a [sys_conv_parts, regs_def, memory_def]; assumption }
    rewrite [te]
    apply seg_go2 "R" "W" "lo" "hi" "m0" "Mach x0 x1 x2 q x4 x5 x6" "anyl x0 x4 (elog_of t0)" "\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p)" "t0" >> { assumption | { intro; rewrite [memory_def]; apply ag >> assumption } | { unfold [anyl_def] } | {
      exists "Mach x0 x1 x2 (q + 12) x4 x5 x6"; split { rewrite [fback]; apply reaches_rule2; rewrite [s1]; apply reaches_rule1 }
      unfold [evg_def]; intro
      have ev0 "evs (tlog R W) (anyl x0 x4 (elog_of t0)) (\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) (elog_of t0)" { have a "evs (tlog R W) (anyl x0 x4 t) (\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t" { assumption }; unfold_at a [te]; assumption }
      apply evs_weak "tlog R W" "anyl x0 x4 (elog_of t0)" "anyl x0 x4 (elog_of t0)" "\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p)" "\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p)" >> { assumption | { intro; assumption } | {
        intro_as "v" "t1"; intro
        have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory v p = x4 p" { assumption }
        conjs >> { assumption | { intro1; intro; apply fr { assumption } { intro; have no "~route_writes selr M1 M2 x0 p" { assumption }; simp_at no [route_writes_def, zero] } } } } } } }
  }
  { have nf "~(x0 selr = 0)" { assumption }
    have yy "Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 selr (DIFF (x0 selr) 1)) x4 t (Q:num -> (num -> num) -> elog -> bool)" { cases either { absurd } { assumption } }
    obtain "?t0. t = elog_of t0" { apply yl "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "UPDATE x0 selr (DIFF (x0 selr) 1)" "x4" "t" "Q"; assumption }
    have te "t = elog_of t0" { assumption }
    have one "1 <= x0 selr" { note zo zero_or_more "x0 selr"; cases zo { absurd } { assumption } }
    note dd diff_spec "x0 selr" "1"
    note bound words "selr"
    have sub "WSUB (x0 selr) 1 = DIFF (x0 selr) 1" { apply wsub_small { arith } { assumption } }
    have dl "DIFF (x0 selr) 1 < WORD" { arith }
    clear dd
    obtain "?u. u = UPDATE x0 selr (DIFF (x0 selr) 1)" { exists "UPDATE x0 selr (DIFF (x0 selr) 1)"; simp }
    have ud "u = UPDATE x0 selr (DIFF (x0 selr) 1)" { assumption }
    have back "UPDATE x0 selr (DIFF (x0 selr) 1) = u" { rewrite [ud] }
    unfold_at yy [back]
    have uo "!y. ~(y = selr) ==> u y = x0 y" { intro; rewrite [ud]; apply update_same; assumption }
    have u31 "u 31 = x0 31" { apply uo; arith }
    have u30 "u 30 = x0 30" { apply uo; arith }
    have fu "fine u x4"
      { unfold_at fn [fine_def]; unfold [fine_def]; split
        { intro; cases "y = selr"
          { have e "y = selr" { assumption }; rewrite [e, ud, update_at]; assumption }
          { note e uo "y"; rewrite [e]; apply words } }
        { assumption } }
    have su "stack R W u n" { unfold_at st [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
    have abu "abi u x0" { rewrite [ud]; apply abi_upd; arith }
    clear ud
    have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
    have w3 "WADD (q + 8) (4 + s) = q + 12 + s" { apply wadd_small { arith } { assumption } }
    have no "x0 selr = 0 <=> F" { split { intro; absurd } { intro; absurd } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 4) x4 x5 x6" { rewrite [step_def, i1, go_def, no, cond_false, w1] }
    have s2 "step (Mach x0 x1 x2 (q + 4) x4 x5 x6) f R W = Mach u x1 x2 (q + 8) x4 x5 x6" { rewrite [step_def, i2, go_def, sub, back, w2] }
    have s3 "step (Mach u x1 x2 (q + 8) x4 x5 x6) f R W = Mach u x1 x2 (q + 12 + s) x4 x5 x6" { rewrite [step_def, i3, go_def, w3] }
    have ev "evs (tlog R W) (anyl u x4 t) (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t"
      { have a "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) t) (\v t1. c_leave (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) v /\ (Q:num -> (num -> num) -> elog -> bool) (c_result (sys_conv lo hi m0) v) (c_mem (sys_conv lo hi m0) v) t1 /\ (!p. ~c_own (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) n p /\ ~M2 (c_args (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) p ==> c_mem (sys_conv lo hi m0) v p = c_mem (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t"
          { apply meets2_at "tlog" "sys_conv lo hi m0" "n" "M2" "anyl" "Y" "q + 12 + s" "R" "W" "Mach u x1 x2 (q + 12 + s) x4 x5 x6" "t" "Q"
            { assumption }
            { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] | { intro; apply ag >> assumption } } }
            { unfold [sys_conv_parts]; rewrite [regs_def, u31]; conjs >> assumption }
            { unfold [sys_conv_parts]; rewrite [regs_def, memory_def, u31]; assumption } }
        unfold_at a [sys_conv_parts, regs_def, memory_def]; assumption }
    rewrite [te]
    apply seg_go2 "R" "W" "lo" "hi" "m0" "Mach x0 x1 x2 q x4 x5 x6" "anyl x0 x4 (elog_of t0)" "\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p)" "t0" >> { assumption | { intro; rewrite [memory_def]; apply ag >> assumption } | { unfold [anyl_def] } | {
      exists "Mach u x1 x2 (q + 12 + s) x4 x5 x6"; split { rewrite [fback]; apply reaches_rule2; rewrite [s1]; apply reaches_rule2; rewrite [s2]; apply reaches_rule2; rewrite [s3]; apply reaches_rule1 }
      unfold [evg_def]; intro
      have ev0 "evs (tlog R W) (anyl u x4 (elog_of t0)) (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) (elog_of t0)" { have a "evs (tlog R W) (anyl u x4 t) (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t" { assumption }; unfold_at a [te]; assumption }
      apply evs_weak "tlog R W" "anyl u x4 (elog_of t0)" "anyl x0 x4 (elog_of t0)" "\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p)" "\v t1. (mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p)" >> { assumption | { intro; unfold [anyl_def] } | {
        intro_as "v" "t1"; intro
        have pc "mpc v = u 30" { assumption }
        have fr "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p" { assumption }
        conjs
        { rewrite [pc, u30] }
        { apply abi_link "regs v" "u" "x0" >> assumption }
        { assumption }
        { intro1; intro; apply fr { rewrite [u31]; assumption } { intro; have np "~route_writes selr M1 M2 x0 p" { assumption }; have yes "route_writes selr M1 M2 x0 p" { unfold [route_writes_def]; right; split { assumption } { rewrite [back]; assumption } }; absurd } } } } } }
  }
qed

theorem tlog_pick: !lo hi m0 q s n (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool).
  selector s (within lo hi (fetch m0)) q /\ q + 12 + s < WORD /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) /\
  meets2 tlog (sys_conv lo hi m0) n M1 anyl Z (q + 12) /\ meets2 tlog (sys_conv lo hi m0) n M2 anyl Y (q + 12 + s) ==>
  meets2 tlog (sys_conv lo hi m0) n (pickm M1 M2) anyl (pick2 Z Y) q
proof
  intro
  have z "pick2 Z Y = route_event 7 Z Y" { ext; ext; ext; ext; ext; ext; simp [pick2_def, route_event_def] }
  have m "pickm M1 M2 = route_writes 7 M1 M2" { ext; ext; simp [pickm_def, route_writes_def] }
  rewrite [m, z]
  apply tlog_route "7" "lo" "hi" "m0" "q" "s" >> { assumption | simp | { unfold [route_code_def]; have i "selector s (within lo hi (fetch m0)) q" { assumption }; unfold_at i [selector_def]; assumption } }
qed

theorem tlog_pick8: !lo hi m0 q s n (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool).
  selector8 s (within lo hi (fetch m0)) q /\ q + 12 + s < WORD /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) /\
  meets2 tlog (sys_conv lo hi m0) n M1 anyl Z (q + 12) /\ meets2 tlog (sys_conv lo hi m0) n M2 anyl Y (q + 12 + s) ==>
  meets2 tlog (sys_conv lo hi m0) n (pickm8 M1 M2) anyl (pick2_8 Z Y) q
proof
  intro
  have z "pick2_8 Z Y = route_event 8 Z Y" { ext; ext; ext; ext; ext; ext; simp [pick2_8_def, route_event_def] }
  have m "pickm8 M1 M2 = route_writes 8 M1 M2" { ext; ext; simp [pickm8_def, route_writes_def] }
  rewrite [m, z]
  apply tlog_route "8" "lo" "hi" "m0" "q" "s" >> { assumption | simp | { unfold [route_code_def]; have i "selector8 s (within lo hi (fetch m0)) q" { assumption }; unfold_at i [selector8_def]; assumption } }
qed

theorem pick2_first: !(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) Y U V g h t Q.
  g 7 = 0 /\ Z U V g h t Q ==> pick2 Z Y U V g h t Q
proof intro; unfold [pick2_def]; left; split >> assumption qed

theorem pick2_at: !c (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) Y U V g h t Q.
  g 7 = c + 1 /\ Y U V (UPDATE g 7 c) h t Q ==> pick2 Z Y U V g h t Q
proof
  intro; unfold [pick2_def]; right
  have e "(g:num -> num) 7 = c + 1" { assumption }
  have d "DIFF (g 7) 1 = c" { rewrite [e, diff_cancel2] }
  split { rewrite [e]; arith } { rewrite [d]; assumption }
qed

theorem pick2_log: !(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) Y.
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) ==>
  !U V r h t Q. pick2 Z Y U V r h t Q ==> ?t0. t = elog_of t0
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have zl "!U V r h t Q. (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have yl "!U V r h t Q. (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have p "pick2 Z Y U V r h t (Q:num -> (num -> num) -> elog -> bool)" { assumption }
  unfold_at p [pick2_def]
  have c "((r:num -> num) 7 = 0 /\ Z U V r h t (Q:num -> (num -> num) -> elog -> bool)) \/ (~(r 7 = 0) /\ Y U V (UPDATE r 7 (DIFF (r 7) 1)) h t Q)" { assumption }
  cases c
  { apply zl "U" "V" "r" "h" "t" "Q"; assumption }
  { apply yl "U" "V" "UPDATE r 7 (DIFF (r 7) 1)" "h" "t" "Q"; assumption }
qed

theorem pick2_8_log: !(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) Y.
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) ==>
  !U V r h t Q. pick2_8 Z Y U V r h t Q ==> ?t0. t = elog_of t0
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have zl "!U V r h t Q. (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have yl "!U V r h t Q. (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have p "pick2_8 Z Y U V r h t (Q:num -> (num -> num) -> elog -> bool)" { assumption }
  unfold_at p [pick2_8_def]
  have c "((r:num -> num) 8 = 0 /\ Z U V r h t (Q:num -> (num -> num) -> elog -> bool)) \/ (~(r 8 = 0) /\ Y U V (UPDATE r 8 (DIFF (r 8) 1)) h t Q)" { assumption }
  cases c
  { apply zl "U" "V" "r" "h" "t" "Q"; assumption }
  { apply yl "U" "V" "UPDATE r 8 (DIFF (r 8) 1)" "h" "t" "Q"; assumption }
qed

define grows3 (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) =
  !U V U1 V1 r h t Q. Z U V r h t Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h t Q;

theorem liftq_grows: !Z. grows Z ==> grows3 (liftq Z)
proof
  intro1; intro
  have g "grows Z" { assumption }
  unfold_at g [grows_def]
  have gw "!U V U1 V1 r h (Q:num -> (num -> num) -> bool). Z U V r h Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h Q" { assumption }
  unfold [grows3_def, liftq_def]; intro
  split { exists "t0"; assumption } { apply gw "U" "V" >> assumption }
qed

theorem tlog_deeper: !lo hi m0 q n m (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z.
  meets2 tlog (sys_conv lo hi m0) n M A Z q /\ n <= m /\ grows3 Z ==> meets2 tlog (sys_conv lo hi m0) m M A Z q
proof
  intro
  have mt "meets2 tlog (sys_conv lo hi m0) n (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z q" { assumption }
  have nm "n <= m" { assumption }
  have g "grows3 Z" { assumption }
  unfold_at g [grows3_def]
  have gw "!U V U1 V1 r h t (Q:num -> (num -> num) -> elog -> bool). Z U V r h t Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h t Q" { assumption }
  unfold_at mt [meets2_def, sys_conv_parts]
  have mw "!R W s t (Q:num -> (num -> num) -> elog -> bool). (mpc s = q /\ fine (regs s) (memory s) /\ (!x. lo <= x /\ x < hi ==> memory s x = m0 x)) /\ (stack R W (regs s) n /\ untouched W lo hi) /\ Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q ==> evs (tlog R W) ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (regs s) (memory s) t) (\u t1. (mpc u = regs s 30 /\ abi (regs u) (regs s)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~(M:(num -> num) -> num -> bool) (regs s) p ==> memory u p = memory s p)) s t" { assumption }
  unfold [meets2_def, sys_conv_parts]; intro
  have sm "stack R W (regs s) m" { assumption }
  unfold_at sm [stack_def]
  have sn "stack R W (regs s) n" { unfold [stack_def]; auto }
  have zn "Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t (Q:num -> (num -> num) -> elog -> bool)"
    { apply gw "\p. R p /\ ~(regs s 31 <= p + m /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + m /\ p < regs s 31)" >> { assumption | auto } }
  have ev "evs (tlog R W) ((A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (regs s) (memory s) t) (\u t1. (mpc u = regs s 30 /\ abi (regs u) (regs s)) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~(M:(num -> num) -> num -> bool) (regs s) p ==> memory u p = memory s p)) s t"
    { apply mw >> { assumption | conjs >> assumption } }
  apply evs_weak "tlog R W" "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (regs s) (memory s) t" "(A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (regs s) (memory s) t" "\u t1. (mpc u = regs s 30 /\ abi (regs u) (regs s)) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~(M:(num -> num) -> num -> bool) (regs s) p ==> memory u p = memory s p)" "\u t1. (mpc u = regs s 30 /\ abi (regs u) (regs s)) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~(regs s 31 <= p + m /\ p < regs s 31) /\ ~(M:(num -> num) -> num -> bool) (regs s) p ==> memory u p = memory s p)" >> { assumption | { intro; assumption } | {
    intro_as "u" "t1"; intro
    have fr "!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~(M:(num -> num) -> num -> bool) (regs s) p ==> memory u p = memory s p" { assumption }
    conjs >> { assumption | { intro1; intro; apply fr; auto } } } }
qed

theorem liftq_log: !Z U V r h t Q. liftq Z U V r h t Q ==> ?t0. t = elog_of t0
proof intro; have a "liftq Z U V r h t (Q:num -> (num -> num) -> elog -> bool)" { assumption }; unfold_at a [liftq_def]; exists "t0"; assumption qed

theorem rd_ok_back_any: !K N t0 e. (?k m (c:num -> num). rd_ok K N t0 (Ev k m c (eapp e t0))) ==> rd_ok K N t0 (eapp e t0)
proof intro; apply rd_ok_back "K" "N" "t0" "e" "k" "m" "c"; assumption qed

theorem eapp_nil_left: !a. eapp Enil a = a
proof intro; unfold [eapp_def] qed

theorem nil_step: !a b. eapp Enil a = b ==> a = b
proof intro; have x "eapp Enil a = b" { assumption }; unfold_at x [eapp_def]; assumption qed

theorem guard_post: !C n M (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z q.
  meets2 tlog C n M anyl Z q ==>
  (!U V a h t Q. Z U V a h t Q ==> Z U V a h t (\v h1 x. Q v h1 x /\ A a h t x)) ==>
  (!a h t e k m (c:num -> num). A a h t (Ev k m c (eapp e t)) ==> A a h t (eapp e t)) ==>
  meets2 tlog C n M A Z q
proof
  intro; unfold [meets2_def]; intro
  have cl "!a h t e k m (c:num -> num). (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) a h t (Ev k m c (eapp e t)) ==> A a h t (eapp e t)" { assumption }
  have zz "Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t (\v h1 x. (Q:num -> (num -> num) -> elog -> bool) v h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x)" { apply h2; assumption }
  have e "evs (tlog R W) (anyl (c_args C s) (c_mem C s) t) (\u t1. c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { note k meets2_at "tlog" "C" "n" "M" "anyl" "Z" "q" "R" "W" "s" "t" "\v h1 x. (Q:num -> (num -> num) -> elog -> bool) v h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x"; simp_at k []; assumption }
  have b "evs (tlog R W) (\x. anyl (c_args C s) (c_mem C s) t x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x) (\u t1. c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ A (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply evs_bound "tlog R W" "anyl (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" "A (c_args C s) (c_mem C s) t" "\x. ?e. x = eapp e t"
      { intro; assumption }
      { intro1; intro1; intro1; intro1; intro; intro
        have g "x1 = x \/ ?k m (c:num -> num). x1 = Ev k m c x" { apply tlog_grow "R" "W" "s'" "x" "s1"; assumption }
        have xe "x = eapp e t" { assumption }
        cases g
        { have q1 "x1 = x" { assumption }; split { exists "e"; rewrite [q1, xe] } { intro; have a "A (c_args C s) (c_mem C s) t x1" { assumption }; unfold_at a [q1]; assumption } }
        { have q1 "x1 = Ev k m c x" { assumption }
          split { exists "Ev k m c e"; rewrite [q1, xe, eapp_def] }
          { intro; rewrite [xe]; apply cl "c_args C s" "c_mem C s" "t" "e" "k" "m" "c"; have a "A (c_args C s) (c_mem C s) t x1" { assumption }; unfold_at a [q1, xe]; assumption } } }
      { assumption }
      { exists "Enil"; rewrite [eapp_def] } }
  apply evs_weak "tlog R W" "\x. anyl (c_args C s) (c_mem C s) t x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x" "A (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ A (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" >> { { intro; cases h1; assumption } | { intro; conjs >> assumption } | assumption }
qed

theorem contract_evn_more: !P K N E t (Q:num -> (num -> seq) -> elog -> bool) Q1.
  (!v w e. reads_only e /\ ecount e <= K /\ elen e <= N /\ Q v w (eapp e t) ==> Q1 v w (eapp e t)) ==> contract_evn P K N E t Q ==> contract_evn P K N E t Q1
proof
  intro; have c "contract_evn P K N E t (Q:num -> (num -> seq) -> elog -> bool)" { assumption }; unfold_at c [contract_evn_def]
  unfold [contract_evn_def]; split { assumption }
  intro; apply h1; conjs >> { assumption | { apply h4; conjs >> assumption } }
qed

theorem contract_ev_more: !P K N E t (Q:num -> seq -> elog -> bool) Q1.
  (!v w e. reads_only e /\ ecount e <= K /\ elen e <= N /\ Q v w (eapp e t) ==> Q1 v w (eapp e t)) ==> contract_ev P K N E t Q ==> contract_ev P K N E t Q1
proof
  intro; have c "contract_ev P K N E t (Q:num -> seq -> elog -> bool)" { assumption }; unfold_at c [contract_ev_def]
  unfold [contract_ev_def]; split { assumption }
  intro; apply h1; conjs >> { assumption | { apply h4; conjs >> assumption } }
qed

theorem fore_and: !(P:(num -> num) -> bool) (X:(num -> num) -> bool) B. (!h1. P h1 ==> X h1) ==> B ==> !h1. P h1 ==> X h1 /\ B
proof intro; split { apply h1; assumption } { assumption } qed

theorem evg_reach_mono: !f R W s lo hi m0 G (P:mach -> elog -> bool) P1 x.
  (?u. reaches f R W s u /\ evg lo hi m0 R W G P u x) ==> (!u y. P u y ==> P1 u y) ==> ?u. reaches f R W s u /\ evg lo hi m0 R W G P1 u x
proof
  intro
  have im "!u y. (P:mach -> elog -> bool) u y ==> P1 u y" { assumption }
  exists "u"; split { assumption }
  apply evg_mono "lo" "hi" "m0" "R" "W" "G" "G" "P" >> { assumption | { intro; assumption } | { intro; apply im; assumption } }
qed

theorem evg_memok: !lo hi m0 R W G (P:mach -> elog -> bool) s x. untouched W lo hi ==> evg lo hi m0 R W G P s x ==>
  evg lo hi m0 R W G (\u y. P u y /\ (!z. lo <= z /\ z < hi ==> memory u z = m0 z)) s x
proof
  intro
  have ut "untouched W lo hi" { assumption }
  have uu "!q. lo <= q /\ q < hi ==> ~W q" { unfold_at ut [untouched_def]; assumption }
  unfold [evg_def]; intro
  have e0 "(!x. lo <= x /\ x < hi ==> memory s x = m0 x) ==> evs (tlog R W) G (P:mach -> elog -> bool) s x" { have b "evg lo hi m0 R W G (P:mach -> elog -> bool) s x" { assumption }; unfold_at b [evg_def]; assumption }
  have e "evs (tlog R W) G (P:mach -> elog -> bool) s x" { apply e0; assumption }
  apply evs_keep "tlog R W" "G" "P" "\u. !z. lo <= z /\ z < hi ==> memory u z = m0 z" >> { assumption | {
    intro_as "a1" "b1" "a2" "b2"; intro
    have k "(!q. ~W q ==> memory a2 q = memory a1 q) /\ (fines a1 ==> fines a2)" { apply tlog_keeps "R" "W" "a1" "b1" "a2" "b2"; assumption }
    have k1 "!q. ~W q ==> memory a2 q = memory a1 q" { cases k; assumption }
    have m1 "!z. lo <= z /\ z < hi ==> memory a1 z = m0 z" { assumption }
    have a "memory a2 z = memory a1 z" { apply k1; apply uu >> assumption }
    rewrite [a]; apply m1 >> assumption } }
qed

theorem evloop: !lo hi m0 f R W (I:mach -> trace -> bool) (m:mach -> num) (P:mach -> elog -> bool).
  code_is f lo hi m0 /\ untouched W lo hi /\
  (!s t. I s t ==> ?u. reaches f R W s u /\ evg lo hi m0 R W evok (\u1 x1. P u1 x1 \/ (?t1. x1 = elog_of t1 /\ I u1 t1 /\ m u1 < m s)) u (elog_of t)) ==>
  !s t. I s t ==> ?u. reaches f R W s u /\ evg lo hi m0 R W evok P u (elog_of t)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have fe "f = within lo hi (fetch m0)" { have a "code_is f lo hi m0" { assumption }; unfold_at a [code_is_def]; assumption }
  have ut "untouched W lo hi" { assumption }
  have st "!s t. (I:mach -> trace -> bool) s t ==> ?u. reaches f R W s u /\ evg lo hi m0 R W evok (\u1 x1. (P:mach -> elog -> bool) u1 x1 \/ (?t1. x1 = elog_of t1 /\ I u1 t1 /\ (m:mach -> num) u1 < m s)) u (elog_of t)" { assumption }
  have all "!s t. (I:mach -> trace -> bool) s t ==> evg lo hi m0 R W evok (P:mach -> elog -> bool) s (elog_of t)"
    { apply measure_induct "m"
      intro1; intro1
      have ih "!y. (m:mach -> num) y < m x ==> !t. (I:mach -> trace -> bool) y t ==> evg lo hi m0 R W evok (P:mach -> elog -> bool) y (elog_of t)" { assumption }
      intro_as "t9"; intro
      obtain "?u. reaches f R W x u /\ evg lo hi m0 R W evok (\u1 x1. (P:mach -> elog -> bool) u1 x1 \/ (?t1. x1 = elog_of t1 /\ (I:mach -> trace -> bool) u1 t1 /\ (m:mach -> num) u1 < m x)) u (elog_of t9)" { apply st; assumption }
      have ev "evg lo hi m0 R W evok (\u1 x1. (P:mach -> elog -> bool) u1 x1 \/ (?t1. x1 = elog_of t1 /\ (I:mach -> trace -> bool) u1 t1 /\ (m:mach -> num) u1 < m x)) u (elog_of t9)" { assumption }
      have ru "reaches (within lo hi (fetch m0)) R W x u" { have a "reaches f R W x u" { assumption }; simp_at a [fe]; assumption }
      unfold [evg_def]; intro
      apply seg_go2 "R" "W" "lo" "hi" "m0" "x" "evok" "P" "t9" >> { assumption | { unfold [evok_def] } | {
        exists "u"; split { assumption }
        have em "evg lo hi m0 R W evok (\u y. ((P:mach -> elog -> bool) u y \/ (?t1. y = elog_of t1 /\ (I:mach -> trace -> bool) u t1 /\ (m:mach -> num) u < m x)) /\ (!z. lo <= z /\ z < hi ==> memory u z = m0 z)) u (elog_of t9)" { apply evg_memok >> assumption }
        unfold [evg_def]; intro
        have es0 "(!z. lo <= z /\ z < hi ==> memory u z = m0 z) ==> evs (tlog R W) evok (\u y. ((P:mach -> elog -> bool) u y \/ (?t1. y = elog_of t1 /\ (I:mach -> trace -> bool) u t1 /\ (m:mach -> num) u < m x)) /\ (!z. lo <= z /\ z < hi ==> memory u z = m0 z)) u (elog_of t9)" { unfold_at em [evg_def]; assumption }
        have es "evs (tlog R W) evok (\u y. ((P:mach -> elog -> bool) u y \/ (?t1. y = elog_of t1 /\ (I:mach -> trace -> bool) u t1 /\ (m:mach -> num) u < m x)) /\ (!z. lo <= z /\ z < hi ==> memory u z = m0 z)) u (elog_of t9)" { apply es0; assumption }
        apply evs_seq "tlog R W" "evok" "\u y. ((P:mach -> elog -> bool) u y \/ (?t1. y = elog_of t1 /\ (I:mach -> trace -> bool) u t1 /\ (m:mach -> num) u < m x)) /\ (!z. lo <= z /\ z < hi ==> memory u z = m0 z)" >> { assumption | {
          intro_as "s2" "y2"; intro
          have c "(P:mach -> elog -> bool) s2 y2 \/ (?t1. y2 = elog_of t1 /\ (I:mach -> trace -> bool) s2 t1 /\ (m:mach -> num) s2 < m x)" { assumption }
          have mk "!z. lo <= z /\ z < hi ==> memory s2 z = m0 z" { assumption }
          cases c
          { apply evs_rule1; assumption }
          { have ye "y2 = elog_of t1" { assumption }
            have g0 "(!z. lo <= z /\ z < hi ==> memory s2 z = m0 z) ==> evs (tlog R W) evok (P:mach -> elog -> bool) s2 (elog_of t1)" { have g "evg lo hi m0 R W evok (P:mach -> elog -> bool) s2 (elog_of t1)" { apply ih >> assumption }; unfold_at g [evg_def]; assumption }
            rewrite [ye]; apply g0; assumption } } } } } }
  intro; exists "s"; split { apply reaches_rule1 } { apply all; assumption }
qed

theorem log_eq: !a b (P:elog -> bool). P a ==> a = b ==> P b
proof intro; have e "a = b" { assumption }; have p "(P:elog -> bool) a" { assumption }; simp_at p [e]; assumption qed

theorem at_all2: !(P:mach -> trace -> bool) (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) (J:mach -> trace -> bool).
  (!k z c p h t nf vf. A k z c p h ==> J (Mach k z c p h nf vf) t ==> P (Mach k z c p h nf vf) t) ==> !s t. at s A /\ J s t ==> P s t
proof
  intro1; intro1; intro1; intro1
  apply mach_induct; simp [at_def]; intro; apply h1 >> assumption
qed

theorem ro_app_eq: !a b. reads_only (eapp a b) <=> reads_only a /\ reads_only b
proof apply elog_induct { intro; simp [eapp_def, reads_only_def] } { intro; simp [eapp_def, reads_only_def, h1]; auto } qed

theorem gat_pre: !a b i. i < elen b ==> gat (eapp a b) i = gat b i
proof
  apply elog_induct
  { intro; simp [eapp_def] }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < elen b ==> gat (eapp d b) i = gat b i" { assumption }
    have la "elen (eapp d b) = elen d + elen b" { apply elen_app }
    have l2 "i < elen (eapp d b)" { arith }
    have g "gat (eapp d b) i = gat b i" { apply ih; assumption }
    have l3 "i < elen d + elen b" { arith }
    simp [eapp_def, gat_def, l2, g, la, l3] }
qed

theorem gat_new: !a b i. i < elen a ==> gat (eapp a b) (elen b + i) = gat a i
proof
  apply elog_induct
  { intro; have a "i < elen Enil" { assumption }; simp_at a [elen_def]; arith }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < elen d ==> gat (eapp d b) (elen b + i) = gat d i" { assumption }
    have la "elen (eapp d b) = elen d + elen b" { apply elen_app }
    cases "k = 0"
    { have kz "k = 0" { assumption }
      cases "i < elen d"
      { have il "i < elen d" { assumption }
        have g "gat (eapp d b) (elen b + i) = gat d i" { apply ih; assumption }
        have l1 "elen b + i < elen (eapp d b)" { arith }
        have l3 "elen b + i < elen d + elen b" { arith }
        simp [eapp_def, gat_def, kz, l1, il, g, la, l3] }
      { have il "~(i < elen d)" { assumption }
        have l1 "~(elen b + i < elen (eapp d b))" { intro; arith }
        have e2 "i = elen d + DIFF i (elen d)" { apply diff_spec; arith }
        have e1 "elen b + i = elen (eapp d b) + DIFF i (elen d)" { rewrite [la]; arith }
        have d0 "DIFF (elen b + i) (elen d + elen b) = DIFF i (elen d)" { have e3 "elen b + i = elen d + elen b + DIFF i (elen d)" { arith }; rewrite [e3]; apply diff_cancel }
        have l3 "~(elen b + i < elen d + elen b)" { intro; arith }
        have l4 "~(elen d + elen b + DIFF i (elen d) < elen d + elen b)" { intro; arith }
        have d5 "DIFF (elen d + elen b + DIFF i (elen d)) (elen d + elen b) = DIFF i (elen d)" { apply diff_cancel }
        simp [eapp_def, gat_def, kz, l3, il, d0]
        simp [l4, d5] } }
    { have kn "~(k = 0)" { assumption }
      have hi "i < elen (Ev k n c d)" { assumption }
      simp_at hi [elen_def, kn]
      have il "i < elen d" { arith }
      have g "gat (eapp d b) (elen b + i) = gat d i" { apply ih; assumption }
      simp [eapp_def, gat_def, kn, g] } }
qed

theorem gread_pre: !a b i. i < elen b ==> sq_at (gread (eapp a b)) i = sq_at (gread b) i
proof
  intro
  have la "elen (eapp a b) = elen a + elen b" { apply elen_app }
  have l2 "i < elen (eapp a b)" { arith }
  have g "gat (eapp a b) i = gat b i" { apply gat_pre; assumption }
  have l3 "i < elen a + elen b" { arith }
  unfold [gread_def]; simp [l2, g, h1, la, l3]
qed

theorem gread_new: !a b i. i < elen a ==> sq_at (gread (eapp a b)) (elen b + i) = sq_at (gread a) i
proof
  intro
  have la "elen (eapp a b) = elen a + elen b" { apply elen_app }
  have l2 "elen b + i < elen (eapp a b)" { arith }
  have g "gat (eapp a b) (elen b + i) = gat a i" { apply gat_new; assumption }
  have l3 "elen b + i < elen a + elen b" { arith }
  unfold [gread_def]; simp [l2, g, h1, la, l3]
qed

theorem at_all3: !(P:mach -> trace -> bool) (A:trace -> (num -> num) -> bool -> bool -> num -> (num -> num) -> bool).
  (!t k z c p h nf vf. A t k z c p h ==> P (Mach k z c p h nf vf) t) ==> !s t. at s (A t) ==> P s t
proof
  intro1; intro1; intro1; apply mach_induct; simp [at_def]; intro; apply h1 >> assumption
qed


theorem gread_split: !a b j. sq_at (gread (eapp a b)) j = (if j < elen b then sq_at (gread b) j else sq_at (gread a) (DIFF j (elen b)))
proof
  intro
  cases "j < elen b"
  { have l "j < elen b" { assumption }; simp [l]; apply gread_pre; assumption }
  { have l "~(j < elen b)" { assumption }; simp [l]
    have e0 "j = elen b + DIFF j (elen b)" { apply diff_spec; arith }
    have e "elen b + DIFF j (elen b) = j" { arith }
    cases "DIFF j (elen b) < elen a"
    { have g "sq_at (gread (eapp a b)) (elen b + DIFF j (elen b)) = sq_at (gread a) (DIFF j (elen b))" { apply gread_new; assumption }
      simp_at g [e]; assumption }
    { have n1 "~(DIFF j (elen b) < elen a)" { assumption }
      have la "elen (eapp a b) = elen a + elen b" { apply elen_app }
      have n2 "~(j < elen a + elen b)" { intro; arith }
      unfold [gread_def]; simp [sq_at_of_if, la, n1, n2] } }
qed

theorem gread_app: !a b. gread (eapp a b) = sq_cat (gread b) (gread a)
proof
  intro
  apply sq_ext >> { { simp [sq_len_cat, gread_len, elen_app]; arith } | { intro; intro; simp [gread_split, sq_at_cat, gread_len] } }
qed

define contract_observed P K N (E:'a -> num -> seq -> num -> bool) (t:elog) (Q:num -> 'a -> elog -> bool) =
  P /\ (!e w v. reads_only e /\ ecount e <= K /\ elen e <= N /\ E w v (gread e) (ecount e) ==> Q v w (eapp e t));

theorem contract_observed_more: !P K N E t (Q:num -> 'a -> elog -> bool) Q1.
  (!v w e. reads_only e /\ ecount e <= K /\ elen e <= N /\ Q v w (eapp e t) ==> Q1 v w (eapp e t)) ==> contract_observed P K N E t Q ==> contract_observed P K N E t Q1
proof
  intro; have c "contract_observed P K N E t (Q:num -> 'a -> elog -> bool)" { assumption }; unfold_at c [contract_observed_def]
  unfold [contract_observed_def]; split { assumption }
  intro; apply h1; conjs >> { assumption | { apply h4; conjs >> assumption } }
qed

primrec io_only:
  (io_only Enil <=> T) /\
  (!k n (b:num -> num) e. io_only (Ev k n b e) <=> (k = 0 \/ k = 1) /\ io_only e);

primrec wcount:
  wcount Enil = 0 /\
  (!k n (b:num -> num) e. wcount (Ev k n b e) = wcount e + (if k = 1 then 1 else 0));

primrec wlen:
  wlen Enil = 0 /\
  (!k n (b:num -> num) e. wlen (Ev k n b e) = wlen e + (if k = 1 then n else 0));

primrec wat:
  (!i. wat Enil i = 0) /\
  (!k n (b:num -> num) e i. wat (Ev k n b e) i = (if k = 1 then (if i < wlen e then wat e i else b (DIFF i (wlen e))) else wat e i));

define gwrote (e:elog) = sq_of (wlen e) (wat e);

define io_ok K N (t:elog) (t1:elog) = ?e. t1 = eapp e t /\ io_only e /\ ecount e <= K /\ elen e <= N;

theorem wcount_app: !a b. wcount (eapp a b) = wcount a + wcount b
proof apply elog_induct { intro; rewrite [eapp_def, wcount_def]; arith } { intro; rewrite [eapp_def, wcount_def, h1]; arith } qed

theorem io_app_eq: !a b. io_only (eapp a b) <=> io_only a /\ io_only b
proof apply elog_induct { intro; simp [eapp_def, io_only_def] } { intro; simp [eapp_def, io_only_def, h1]; auto } qed

theorem io_app: !a b. io_only a /\ io_only b ==> io_only (eapp a b)
proof intro; rewrite [io_app_eq]; split >> assumption qed

theorem ro_io: !e. reads_only e ==> io_only e /\ wcount e = 0 /\ wlen e = 0
proof
  apply elog_induct
  { intro; simp [io_only_def, wcount_def, wlen_def] }
  { intro
    have r "reads_only (Ev x0 x1 x2 x3)" { assumption }
    simp_at r [reads_only_def]
    have kz "x0 = 0" { assumption }
    have ih "io_only x3 /\ wcount x3 = 0 /\ wlen x3 = 0" { apply h1; assumption }
    cases ih
    simp [io_only_def, wcount_def, wlen_def, kz]; conjs >> assumption }
qed

theorem ecount_put: !n (b:num -> num) e. ecount (Ev 1 n b e) = ecount e
proof intro; simp [ecount_def] qed

theorem elen_put: !n (b:num -> num) e. elen (Ev 1 n b e) = elen e
proof intro; simp [elen_def] qed

theorem wcount_one: !n (b:num -> num). wcount (Ev 1 n b Enil) = 1
proof intro; simp [wcount_def] qed

theorem wlen_one: !n (b:num -> num). wlen (Ev 1 n b Enil) = n
proof intro; simp [wlen_def] qed

theorem io_ok_refl: !K N t. io_ok K N t t
proof
  intro; unfold [io_ok_def]; exists "Enil"; conjs { rewrite [eapp_def] } { simp [io_only_def] } { rewrite [ecount_def]; arith } { rewrite [elen_def]; arith }
qed

theorem io_ok_put: !K N t n (b:num -> num). io_ok K N t (Ev 1 n b t)
proof
  intro; unfold [io_ok_def]; exists "Ev 1 n b Enil"; conjs
  { rewrite [eapp_def] }
  { simp [io_only_def] }
  { simp [ecount_def]; arith }
  { simp [elen_def]; arith }
qed

theorem rd_io: !K N t t1. rd_ok K N t t1 ==> io_ok K N t t1
proof
  intro; unfold_at h1 [rd_ok_def]
  have ro "reads_only e" { assumption }
  have w "io_only e /\ wcount e = 0 /\ wlen e = 0" { apply ro_io; assumption }
  cases w
  unfold [io_ok_def]; exists "e"; conjs >> assumption
qed

theorem gwrote_len: !e. sq_len (gwrote e) = wlen e
proof intro; unfold [gwrote_def, sq_len_of] qed

theorem wlen_app: !a b. wlen (eapp a b) = wlen a + wlen b
proof apply elog_induct { intro; rewrite [eapp_def, wlen_def]; arith } { intro; rewrite [eapp_def, wlen_def, h1]; arith } qed

theorem wat_pre: !a b i. i < wlen b ==> wat (eapp a b) i = wat b i
proof
  apply elog_induct
  { intro; simp [eapp_def] }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < wlen b ==> wat (eapp d b) i = wat b i" { assumption }
    have la "wlen (eapp d b) = wlen d + wlen b" { apply wlen_app }
    have l2 "i < wlen (eapp d b)" { arith }
    have g "wat (eapp d b) i = wat b i" { apply ih; assumption }
    have l3 "i < wlen d + wlen b" { arith }
    simp [eapp_def, wat_def, l2, g, la, l3] }
qed

theorem wat_new: !a b i. i < wlen a ==> wat (eapp a b) (wlen b + i) = wat a i
proof
  apply elog_induct
  { intro; have a "i < wlen Enil" { assumption }; simp_at a [wlen_def]; arith }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < wlen d ==> wat (eapp d b) (wlen b + i) = wat d i" { assumption }
    have la "wlen (eapp d b) = wlen d + wlen b" { apply wlen_app }
    cases "k = 1"
    { have kz "k = 1" { assumption }
      cases "i < wlen d"
      { have il "i < wlen d" { assumption }
        have g "wat (eapp d b) (wlen b + i) = wat d i" { apply ih; assumption }
        have l1 "wlen b + i < wlen (eapp d b)" { arith }
        have l3 "wlen b + i < wlen d + wlen b" { arith }
        simp [eapp_def, wat_def, kz, l1, il, g, la, l3] }
      { have il "~(i < wlen d)" { assumption }
        have l1 "~(wlen b + i < wlen (eapp d b))" { intro; arith }
        have e2 "i = wlen d + DIFF i (wlen d)" { apply diff_spec; arith }
        have e1 "wlen b + i = wlen (eapp d b) + DIFF i (wlen d)" { rewrite [la]; arith }
        have d0 "DIFF (wlen b + i) (wlen d + wlen b) = DIFF i (wlen d)" { have e3 "wlen b + i = wlen d + wlen b + DIFF i (wlen d)" { arith }; rewrite [e3]; apply diff_cancel }
        have l3 "~(wlen b + i < wlen d + wlen b)" { intro; arith }
        have l4 "~(wlen d + wlen b + DIFF i (wlen d) < wlen d + wlen b)" { intro; arith }
        have d5 "DIFF (wlen d + wlen b + DIFF i (wlen d)) (wlen d + wlen b) = DIFF i (wlen d)" { apply diff_cancel }
        simp [eapp_def, wat_def, kz, l3, il, d0]
        simp [l4, d5] } }
    { have kn "~(k = 1)" { assumption }
      have hi "i < wlen (Ev k n c d)" { assumption }
      simp_at hi [wlen_def, kn]
      have il "i < wlen d" { arith }
      have g "wat (eapp d b) (wlen b + i) = wat d i" { apply ih; assumption }
      simp [eapp_def, wat_def, kn, g] } }
qed

theorem gwrote_pre: !a b i. i < wlen b ==> sq_at (gwrote (eapp a b)) i = sq_at (gwrote b) i
proof
  intro
  have la "wlen (eapp a b) = wlen a + wlen b" { apply wlen_app }
  have l2 "i < wlen (eapp a b)" { arith }
  have g "wat (eapp a b) i = wat b i" { apply wat_pre; assumption }
  have l3 "i < wlen a + wlen b" { arith }
  unfold [gwrote_def]; simp [l2, g, h1, la, l3]
qed

theorem gwrote_new: !a b i. i < wlen a ==> sq_at (gwrote (eapp a b)) (wlen b + i) = sq_at (gwrote a) i
proof
  intro
  have la "wlen (eapp a b) = wlen a + wlen b" { apply wlen_app }
  have l2 "wlen b + i < wlen (eapp a b)" { arith }
  have g "wat (eapp a b) (wlen b + i) = wat a i" { apply wat_new; assumption }
  have l3 "wlen b + i < wlen a + wlen b" { arith }
  unfold [gwrote_def]; simp [l2, g, h1, la, l3]
qed

theorem gwrote_split: !a b j. sq_at (gwrote (eapp a b)) j = (if j < wlen b then sq_at (gwrote b) j else sq_at (gwrote a) (DIFF j (wlen b)))
proof
  intro
  cases "j < wlen b"
  { have l "j < wlen b" { assumption }; simp [l]; apply gwrote_pre; assumption }
  { have l "~(j < wlen b)" { assumption }; simp [l]
    have e0 "j = wlen b + DIFF j (wlen b)" { apply diff_spec; arith }
    have e "wlen b + DIFF j (wlen b) = j" { arith }
    cases "DIFF j (wlen b) < wlen a"
    { have g "sq_at (gwrote (eapp a b)) (wlen b + DIFF j (wlen b)) = sq_at (gwrote a) (DIFF j (wlen b))" { apply gwrote_new; assumption }
      simp_at g [e]; assumption }
    { have n1 "~(DIFF j (wlen b) < wlen a)" { assumption }
      have la "wlen (eapp a b) = wlen a + wlen b" { apply wlen_app }
      have n2 "~(j < wlen a + wlen b)" { intro; arith }
      unfold [gwrote_def]; simp [sq_at_of_if, la, n1, n2] } }
qed

theorem gwrote_app: !a b. gwrote (eapp a b) = sq_cat (gwrote b) (gwrote a)
proof
  intro
  apply sq_ext >> { { simp [sq_len_cat, gwrote_len, wlen_app]; arith } | { intro; intro; simp [gwrote_split, sq_at_cat, gwrote_len] } }
qed

theorem elen_join: !a b. elen (eapp a b) = sq_len (sq_cat (gread b) (gread a))
proof intro; simp [elen_app, sq_len_cat, gread_len]; arith qed

theorem wlen_join: !a b. wlen (eapp a b) = sq_len (sq_cat (gwrote b) (gwrote a))
proof intro; simp [wlen_app, sq_len_cat, gwrote_len]; arith qed

theorem gread_quiet: !a b. elen a <= 0 ==> gread (eapp a b) = gread b
proof
  intro
  intro
  have z "elen a = 0" { arith }
  apply sq_ext >> { { simp [gread_len, elen_app, z] } | { intro; intro; have i1 "i < elen b" { simp_at h2 [gread_len, elen_app, z]; assumption }; simp [gread_split, i1] } }
qed

theorem gwrote_quiet: !a b. wlen a <= 0 ==> gwrote (eapp a b) = gwrote b
proof
  intro
  intro
  have z "wlen a = 0" { arith }
  apply sq_ext >> { { simp [gwrote_len, wlen_app, z] } | { intro; intro; have i1 "i < wlen b" { simp_at h2 [gwrote_len, wlen_app, z]; assumption }; simp [gwrote_split, i1] } }
qed

theorem gwrote_one: !n (b:num -> num). sq_len (gwrote (Ev 1 n b Enil)) = n /\ (!i. i < n ==> sq_at (gwrote (Ev 1 n b Enil)) i = b i)
proof
  intro; split
  { unfold [gwrote_def, sq_len_of]; simp [wlen_def] }
  { intro; have d "DIFF i 0 = i" { note e diff_cancel "0" "i"; simp_at e []; assumption }; unfold [gwrote_def]; simp [sq_at_of_if, wlen_def, wat_def, h1, d] }
qed

theorem ecount_le: !k n (b:num -> num) e. ecount e <= ecount (Ev k n b e)
proof
  intro; cases "k = 0"
  { { simp [ecount_def, h1]; arith } | { simp [ecount_def, h1] } }
  { { simp [ecount_def, h1]; arith } | { simp [ecount_def, h1] } }
qed

theorem elen_le: !k n (b:num -> num) e. elen e <= elen (Ev k n b e)
proof
  intro; cases "k = 0"
  { { simp [elen_def, h1]; arith } | { simp [elen_def, h1] } }
  { { simp [elen_def, h1]; arith } | { simp [elen_def, h1] } }
qed

theorem wcount_le: !k n (b:num -> num) e. wcount e <= wcount (Ev k n b e)
proof
  intro; cases "k = 1"
  { { simp [wcount_def, h1]; arith } | { simp [wcount_def, h1] } }
  { { simp [wcount_def, h1]; arith } | { simp [wcount_def, h1] } }
qed

theorem wlen_le: !k n (b:num -> num) e. wlen e <= wlen (Ev k n b e)
proof
  intro; cases "k = 1"
  { { simp [wlen_def, h1]; arith } | { simp [wlen_def, h1] } }
  { { simp [wlen_def, h1]; arith } | { simp [wlen_def, h1] } }
qed

theorem io_ok_back: !K N t0 e k m (c:num -> num). io_ok K N t0 (Ev k m c (eapp e t0)) ==> io_ok K N t0 (eapp e t0)
proof
  intro; unfold_at h1 [io_ok_def]
  have eq "Ev k m c (eapp e t0) = eapp e' t0" { assumption }
  have eq2 "eapp (Ev k m c e) t0 = eapp e' t0" { rewrite [eapp_def, eq] }
  have ee "Ev k m c e = e'" { apply eapp_cancel "Ev k m c e" "e'" "t0"; assumption }
  have io "io_only e'" { assumption }
  have ec "ecount e' <= K" { assumption }
  have el "elen e' <= N" { assumption }
  have ee2 "e' = Ev k m c e" { rewrite [ee] }
  unfold_at io [ee2, io_only_def]
  unfold_at ec [ee2]
  unfold_at el [ee2]
  have a1 "ecount e <= ecount (Ev k m c e)" { apply ecount_le }
  have a2 "elen e <= elen (Ev k m c e)" { apply elen_le }
  unfold [io_ok_def]; exists "e"; conjs >> { simp [] | assumption | arith }
qed

theorem io_ok_back_any: !K N t0 e. (?k m (c:num -> num). io_ok K N t0 (Ev k m c (eapp e t0))) ==> io_ok K N t0 (eapp e t0)
proof intro; apply io_ok_back "K" "N" "t0" "e" "k" "m" "c"; assumption qed

define contract_io P K N (E:'a -> num -> seq -> num -> seq -> num -> bool) (t:elog) (Q:num -> 'a -> elog -> bool) =
  P /\ (!e w v. io_only e /\ ecount e <= K /\ elen e <= N /\ E w v (gread e) (ecount e) (gwrote e) (wcount e) ==> Q v w (eapp e t));

theorem contract_io_more: !P K N E t (Q:num -> 'a -> elog -> bool) Q1.
  (!v w e. io_only e /\ ecount e <= K /\ elen e <= N /\ Q v w (eapp e t) ==> Q1 v w (eapp e t)) ==> contract_io P K N E t Q ==> contract_io P K N E t Q1
proof
  intro; have c "contract_io P K N E t (Q:num -> 'a -> elog -> bool)" { assumption }; unfold_at c [contract_io_def]
  unfold [contract_io_def]; split { assumption }
  intro; apply h1; conjs >> { assumption | { apply h4; conjs >> assumption } }
qed

theorem ro_io1: !e. reads_only e ==> io_only e
proof intro; have w "io_only e /\ wcount e = 0 /\ wlen e = 0" { apply ro_io; assumption }; cases w; assumption qed

theorem io_nil: io_only Enil
proof simp [io_only_def] qed

theorem elen_none: !e. ecount e = 0 ==> elen e = 0
proof
  apply elog_induct
  { intro; rewrite [elen_def] }
  { intro; cases "x0 = 0"
    { have a "ecount (Ev x0 x1 x2 x3) = 0" { assumption }; have k "x0 = 0" { assumption }; simp_at a [ecount_def, k]; arith }
    { have a "ecount (Ev x0 x1 x2 x3) = 0" { assumption }; have k "~(x0 = 0)" { assumption }; simp_at a [ecount_def, k]; have z "elen x3 = 0" { apply h1; assumption }; simp [elen_def, k, z] } }
qed

theorem elen_some: !e. elen e = 0 \/ 0 < ecount e
proof
  intro
  cases "ecount e = 0"
  { left; apply elen_none; assumption }
  { right; arith }
qed

theorem elen_quiet: !e n. ecount e <= 0 ==> elen e <= n
proof intro; have z "elen e = 0" { apply elen_none; arith }; rewrite [z]; arith qed

theorem diff_none: !n. DIFF n 0 = n
proof intro; diffs; arith qed

theorem wcount_nil: wcount Enil = 0
proof rewrite [wcount_def] qed

theorem wlen_nil: wlen Enil = 0
proof rewrite [wlen_def] qed

theorem gwrote_nil: sq_len (gwrote Enil) = 0
proof unfold [gwrote_def, sq_len_of]; simp [wlen_def] qed

theorem all_and: !(X:(num -> num) -> bool) B. (!h1. X h1) ==> B ==> !h1. X h1 /\ B
proof intro; split { apply h1 } { assumption } qed

theorem twrite: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 64 /\ k 0 = 1 /\ G (elog_of t) /\
  (!n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) ==>
     ends (tlog R W) G j P (Mach (UPDATE k 0 n) z c (p + 4) h nf vf) (elog_of (Put n (\i. h (k 1 + i)) t))) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have wr "!n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 n) z c (p + 4) h nf vf) (elog_of (Put n (\i. h (k 1 + i)) t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 64" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 0) z c (p + 4) h nf vf" "elog_of (Put 0 (\i. h (k 1 + i)) t)"
    apply tlog_tnext; rewrite [tnext_def]; right; right; left
    conjs >> { assumption | { exists "0"; conjs >> { arith | simp } } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { unfold_at tx [tnext_def]; assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have no "k 8 = 63" { assumption }; unfold_at no [k8]; arith }
    { have se "s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf" { assumption }
      have ue "u1 = Put n (\i. h (k 1 + i)) t" { assumption }
      rewrite [se, te, ue]; apply wr; conjs >> assumption }
    { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
      have ue "u1 = t" { assumption }
      rewrite [se, te, ue]; apply er >> assumption }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "p" "nf" "vf" "t" "s1" "u1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } } }
qed

theorem tsys_out: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 64 /\ ~(k 0 = 1) /\ G (elog_of t) /\
  (!n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) ==>
     ends (tlog R W) G j P (Mach (UPDATE k 0 n) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 1) n (\i. h (k 1 + i)) t))) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have wr "!n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 n) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 1) n (\i. h (k 1 + i)) t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 64" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 0) z c (p + 4) h nf vf" "elog_of (Sys (16 * k 0 + 1) 0 (\i. h (k 1 + i)) t)"
    apply tlog_tnext; rewrite [tnext_def]; right; right; right; right; right
    split { assumption } { unfold [sysrun_def]; left; exists "0" "16 * k 0 + 1" "0" "\i. h (k 1 + i)" "h"; split { rewrite [k8]; apply sysop_out_i; conjs >> { assumption | arith | { intro; arith } } } { simp [] } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { unfold_at tx [tnext_def]; assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have no "k 8 = 63" { assumption }; unfold_at no [k8]; arith }
    { have a "k 0 = 1" { assumption }; absurd }
    { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
      have ue "u1 = t" { assumption }
      rewrite [se, te, ue]; apply er >> assumption }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }
      obtain "?v d n b m1. sysop (k 8) k h R W v d n b m1 /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) m1 nf vf /\ u1 = Sys d n b t" { apply sysrun_main; conjs >> { assumption | { intro; arith } } }
      have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) m1 nf vf" { assumption }
      have ue "u1 = Sys d n b t" { assumption }
      have sp "sysop (k 8) k h R W v d n b m1" { assumption }; unfold_at sp [k8]
      have iv "~(k 0 = 1) /\ v = n /\ n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ d = 16 * k 0 + 1 /\ b = (\i. h (k 1 + i)) /\ m1 = h" { apply sysop_out "k" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
      cases iv
      have ve "v = n" { assumption }
      have de "d = 16 * k 0 + 1" { assumption }
      have be "b = (\i. h (k 1 + i))" { assumption }
      have me "m1 = h" { assumption }
      rewrite [se, te, ue, ve, de, be, me]; apply wr; conjs >> assumption } }
qed

theorem tsys_in: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 63 /\ ~(k 0 = 0) /\ G (elog_of t) /\
  (!n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) ==>
     ends (tlog R W) G j P (Mach (UPDATE k 0 n) z c (p + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf) (elog_of (Sys (16 * k 0) n b t))) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have rd "!n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 n) z c (p + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf) (elog_of (Sys (16 * k 0) n b t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 63" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 0) z c (p + 4) (\q. if k 1 <= q /\ q < k 1 + 0 then (\i. 0) (DIFF q (k 1)) else h q) nf vf" "elog_of (Sys (16 * k 0) 0 (\i. 0) t)"
    apply tlog_tnext; rewrite [tnext_def]; right; right; right; right; right
    split { assumption } { unfold [sysrun_def]; left; exists "0" "16 * k 0" "0" "\i:num. 0" "\q. if k 1 <= q /\ q < k 1 + 0 then (\i. 0) (DIFF q (k 1)) else (h:num -> num) q"; split { rewrite [k8]; unfold [sysop_def]; right; left; conjs >> { assumption | arith | { simp [] } | { intro; arith } | { intro; simp [] } } } { simp [] } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    unfold_at tx [tnext_def]
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have a "k 0 = 0" { assumption }; absurd }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
      have ue "u1 = t" { assumption }
      rewrite [se, te, ue]; apply er >> assumption }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }
      obtain "?v d n b m1. sysop (k 8) k h R W v d n b m1 /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) m1 nf vf /\ u1 = Sys d n b t" { apply sysrun_main; conjs >> { assumption | { intro; arith } } }
      have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) m1 nf vf" { assumption }
      have ue "u1 = Sys d n b t" { assumption }
      have sp "sysop (k 8) k h R W v d n b m1" { assumption }; unfold_at sp [k8]
      have iv "~(k 0 = 0) /\ v = n /\ n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ d = 16 * k 0 /\ m1 = (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q)" { apply sysop_in "k" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
      cases iv
      have ve "v = n" { assumption }
      have de "d = 16 * k 0" { assumption }
      have me "m1 = (\q. if k 1 <= q /\ q < k 1 + n then (b:num -> num) (DIFF q (k 1)) else h q)" { assumption }
      rewrite [se, te, ue, ve, de, me]; apply rd; conjs >> assumption } }
qed

primrec eheld:
  (!d. eheld Enil d <=> F) /\
  (!k n (b:num -> num) e d. eheld (Ev k n b e) d <=> (k = 16 * d + 5 \/ (~(k = 16 * d + 6) /\ eheld e d)));

theorem fdheld_elog: !t. !d. fdheld t d <=> eheld (elog_of t) d
proof
  apply trace_induct
  { intro; rewrite [fdheld_def, elog_of_def, eheld_def] }
  { intro; rewrite [fdheld_def, elog_of_def, eheld_def, h1]
    have a "~(0 = 16 * d + 5)" { arith }
    have b "~(0 = 16 * d + 6)" { arith }
    simp [a, b] }
  { intro; rewrite [fdheld_def, elog_of_def, eheld_def, h1]
    have a "~(1 = 16 * d + 5)" { arith }
    have b "~(1 = 16 * d + 6)" { arith }
    simp [a, b] }
  { intro; rewrite [fdheld_def, elog_of_def, eheld_def, h1]
    have a "~(2 = 16 * d + 5)" { arith }
    have b "~(2 = 16 * d + 6)" { arith }
    simp [a, b] }
  { intro; rewrite [fdheld_def, elog_of_def, eheld_def, h1]
    have a "(x0 + 3 = 16 * d + 5) = (x0 = 16 * d + 2)" { split { intro; arith } { intro; arith } }
    have b "(x0 + 3 = 16 * d + 6) = (x0 = 16 * d + 3)" { split { intro; arith } { intro; arith } }
    rewrite [a, b] }
qed

theorem tsys_open: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 56 /\ G (elog_of t) /\
  (!v l. v + 4095 < WORD /\ ~eheld (elog_of t) v /\ h (k 1 + l) = 0 /\ (!i. i < l ==> ~(h (k 1 + i) = 0)) ==>
     ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of (Sys (16 * v + 2) (l + 3) (\i. if i < l then h (k 1 + i) else if i = l then k 2 else if i = l + 1 then k 3 else k 0) t))) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have op "!v l. v + 4095 < WORD /\ ~eheld (elog_of t) v /\ h (k 1 + l) = 0 /\ (!i. i < l ==> ~(h (k 1 + i) = 0)) ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of (Sys (16 * v + 2) (l + 3) (\i. if i < l then h (k 1 + i) else if i = l then k 2 else if i = l + 1 then k 3 else k 0) t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 56" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 18446744073709551615) z c (p + 4) h nf vf" "elog_of t"
    apply tlog_tnext; rewrite [tnext_def]; right; right; right; right; right
    split { assumption } { rewrite [k8]; apply sysrun_fail; conjs >> { unfold [WORD_def]; arith } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    unfold_at tx [tnext_def]
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have no "k 8 = 63" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 63 \/ k 8 = 64" { assumption }; cases no { have x "k 8 = 63" { assumption }; unfold_at x [k8]; arith } { have x "k 8 = 64" { assumption }; unfold_at x [k8]; arith } }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }; unfold_at so [k8]
      have oc "(?v l. v + 4095 < WORD /\ ~fdheld t v /\ h (k 1 + l) = 0 /\ (!i. i < l ==> ~(h (k 1 + i) = 0)) /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = Sys (16 * v + 2) (l + 3) (\i. if i < l then h (k 1 + i) else if i = l then k 2 else if i = l + 1 then k 3 else k 0) t) \/ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)" { apply sysrun_open "R" "W"; assumption }
      cases oc
      { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
        have ue "u1 = Sys (16 * v + 2) (l + 3) (\i. if i < l then h (k 1 + i) else if i = l then k 2 else if i = l + 1 then k 3 else k 0) t" { assumption }
        have nh "~eheld (elog_of t) v" { have x "~fdheld t v" { assumption }; unfold_at x [fdheld_elog]; assumption }
        rewrite [se, te, ue]; apply op; conjs >> assumption }
      { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
        have ue "u1 = t" { assumption }
        rewrite [se, te, ue]; apply er >> assumption } } }
qed

theorem tsys_close: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 57 /\ G (elog_of t) /\
  ends (tlog R W) G j P (Mach (UPDATE k 0 0) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 3) 0 (\i. 0) t)) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 3) 1 (\i. 0) t))) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have op "ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 0) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 3) 0 (\i. 0) t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 3) 1 (\i. 0) t))" { assumption }
  have k8 "k 8 = 57" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 18446744073709551615) z c (p + 4) h nf vf" "elog_of (Sys (16 * k 0 + 3) 1 (\i. 0) t)"
    apply tlog_tnext; rewrite [tnext_def]; right; right; right; right; right
    split { assumption } { rewrite [k8]; apply sysrun_fail_close; conjs >> { unfold [WORD_def]; arith } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    unfold_at tx [tnext_def]
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have no "k 8 = 63" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 63 \/ k 8 = 64" { assumption }; cases no { have x "k 8 = 63" { assumption }; unfold_at x [k8]; arith } { have x "k 8 = 64" { assumption }; unfold_at x [k8]; arith } }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }; unfold_at so [k8]
      have oc "(s1 = Mach (UPDATE k 0 0) z c (p + 4) h nf vf /\ u1 = Sys (16 * k 0 + 3) 0 (\i. 0) t) \/ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = Sys (16 * k 0 + 3) 1 (\i. 0) t)" { apply sysrun_close "R" "W"; assumption }
      cases oc
      { have se "s1 = Mach (UPDATE k 0 0) z c (p + 4) h nf vf" { assumption }
        have ue "u1 = Sys (16 * k 0 + 3) 0 (\i. 0) t" { assumption }
        rewrite [se, te, ue]; assumption }
      { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
        have ue "u1 = Sys (16 * k 0 + 3) 1 (\i. 0) t" { assumption }
        rewrite [se, te, ue]; apply er >> assumption } } }
qed

primrec ebound:
  (!d. ebound Enil d <=> F) /\
  (!k n (b:num -> num) e d. ebound (Ev k n b e) d <=> (k = 16 * d + 7 \/ (~(k = 16 * d + 6) /\ ~(k = 16 * d + 5) /\ ebound e d)));

primrec eino:
  (!d j. eino Enil d j = 0) /\
  (!k n (b:num -> num) e d j. eino (Ev k n b e) d j = (if k = 16 * d + 7 then b j else eino e d j));

theorem fdbound_elog: !t. !d. fdbound t d <=> ebound (elog_of t) d
proof
  apply trace_induct
  { intro; rewrite [fdbound_def, elog_of_def, ebound_def] }
  { intro; rewrite [fdbound_def, elog_of_def, ebound_def, h1]
    have a "~(0 = 16 * d + 7)" { arith }
    have b "~(0 = 16 * d + 6)" { arith }
    have c "~(0 = 16 * d + 5)" { arith }
    simp [a, b, c] }
  { intro; rewrite [fdbound_def, elog_of_def, ebound_def, h1]
    have a "~(1 = 16 * d + 7)" { arith }
    have b "~(1 = 16 * d + 6)" { arith }
    have c "~(1 = 16 * d + 5)" { arith }
    simp [a, b, c] }
  { intro; rewrite [fdbound_def, elog_of_def, ebound_def, h1]
    have a "~(2 = 16 * d + 7)" { arith }
    have b "~(2 = 16 * d + 6)" { arith }
    have c "~(2 = 16 * d + 5)" { arith }
    simp [a, b, c] }
  { intro; rewrite [fdbound_def, elog_of_def, ebound_def, h1]
    have a "(x0 + 3 = 16 * d + 7) = (x0 = 16 * d + 4)" { split { intro; arith } { intro; arith } }
    have b "(x0 + 3 = 16 * d + 6) = (x0 = 16 * d + 3)" { split { intro; arith } { intro; arith } }
    have c "(x0 + 3 = 16 * d + 5) = (x0 = 16 * d + 2)" { split { intro; arith } { intro; arith } }
    rewrite [a, b, c] }
qed

theorem fdino_elog: !t. !d j. fdino t d j = eino (elog_of t) d j
proof
  apply trace_induct
  { intro; rewrite [fdino_def, elog_of_def, eino_def] }
  { intro; rewrite [fdino_def, elog_of_def, eino_def, h1]; have a "~(0 = 16 * d + 7)" { arith }; simp [a] }
  { intro; rewrite [fdino_def, elog_of_def, eino_def, h1]; have a "~(1 = 16 * d + 7)" { arith }; simp [a] }
  { intro; rewrite [fdino_def, elog_of_def, eino_def, h1]; have a "~(2 = 16 * d + 7)" { arith }; simp [a] }
  { intro; rewrite [fdino_def, elog_of_def, eino_def, h1]
    have a "(x0 + 3 = 16 * d + 7) = (x0 = 16 * d + 4)" { split { intro; arith } { intro; arith } }
    rewrite [a] }
qed

theorem tsys_stat: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 80 /\ G (elog_of t) /\
  (!b. (!i. b i < 256) /\ (!i. i < 128 ==> W (k 1 + i)) /\ (ebound (elog_of t) (k 0) ==> (!y. y < 16 ==> b y = eino (elog_of t) (k 0) y)) ==>
     ends (tlog R W) G j P (Mach (UPDATE k 0 0) z c (p + 4) (\q. if k 1 <= q /\ q < k 1 + 128 then b (DIFF q (k 1)) else h q) nf vf) (elog_of (Sys (16 * k 0 + 4) 16 b t))) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have op "!b. (!i. b i < 256) /\ (!i. i < 128 ==> W (k 1 + i)) /\ (ebound (elog_of t) (k 0) ==> (!y. y < 16 ==> b y = eino (elog_of t) (k 0) y)) ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 0) z c (p + 4) (\q. if k 1 <= q /\ q < k 1 + 128 then b (DIFF q (k 1)) else h q) nf vf) (elog_of (Sys (16 * k 0 + 4) 16 b t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 80" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 18446744073709551615) z c (p + 4) h nf vf" "elog_of t"
    apply tlog_tnext; rewrite [tnext_def]; right; right; right; right; right
    split { assumption } { rewrite [k8]; apply sysrun_fail_more; conjs >> { { left; arith } | { simp [] } | { unfold [WORD_def]; arith } } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    unfold_at tx [tnext_def]
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have no "k 8 = 63" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 63 \/ k 8 = 64" { assumption }; cases no { have x "k 8 = 63" { assumption }; unfold_at x [k8]; arith } { have x "k 8 = 64" { assumption }; unfold_at x [k8]; arith } }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }; unfold_at so [k8]
      have oc "(?b. (!i. b i < 256) /\ (!i. i < 128 ==> W (k 1 + i)) /\ (fdbound t (k 0) ==> (!j. j < 16 ==> b j = fdino t (k 0) j)) /\ s1 = Mach (UPDATE k 0 0) z c (p + 4) (\q. if k 1 <= q /\ q < k 1 + 128 then b (DIFF q (k 1)) else h q) nf vf /\ u1 = Sys (16 * k 0 + 4) 16 b t) \/ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)" { apply sysrun_stat "R" "W"; assumption }
      cases oc
      { have se "s1 = Mach (UPDATE k 0 0) z c (p + 4) (\q. if k 1 <= q /\ q < k 1 + 128 then b (DIFF q (k 1)) else h q) nf vf" { assumption }
        have ue "u1 = Sys (16 * k 0 + 4) 16 b t" { assumption }
        have bd "ebound (elog_of t) (k 0) ==> (!y. y < 16 ==> b y = eino (elog_of t) (k 0) y)" { have x "fdbound t (k 0) ==> (!j. j < 16 ==> b j = fdino t (k 0) j)" { assumption }; unfold_at x [fdbound_elog, fdino_elog]; assumption }
        rewrite [se, te, ue]; apply op; conjs >> assumption }
      { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
        have ue "u1 = t" { assumption }
        rewrite [se, te, ue]; apply er >> assumption } } }
qed

theorem tsys_trunc: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 46 /\ G (elog_of t) /\
  ends (tlog R W) G j P (Mach (UPDATE k 0 0) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 5) 1 (\i. k 1) t)) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have op "ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 0) z c (p + 4) h nf vf) (elog_of (Sys (16 * k 0 + 5) 1 (\i. k 1) t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 46" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 18446744073709551615) z c (p + 4) h nf vf" "elog_of t"
    apply tlog_tnext; rewrite [tnext_def]; right; right; right; right; right
    split { assumption } { rewrite [k8]; apply sysrun_fail_more; conjs >> { { right; arith } | { simp [] } | { unfold [WORD_def]; arith } } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    unfold_at tx [tnext_def]
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have no "k 8 = 63" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have no "k 8 = 63 \/ k 8 = 64" { assumption }; cases no { have x "k 8 = 63" { assumption }; unfold_at x [k8]; arith } { have x "k 8 = 64" { assumption }; unfold_at x [k8]; arith } }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }; unfold_at so [k8]
      have oc "(s1 = Mach (UPDATE k 0 0) z c (p + 4) h nf vf /\ u1 = Sys (16 * k 0 + 5) 1 (\i. k 1) t) \/ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)" { apply sysrun_trunc "R" "W"; assumption }
      cases oc
      { have se "s1 = Mach (UPDATE k 0 0) z c (p + 4) h nf vf" { assumption }
        have ue "u1 = Sys (16 * k 0 + 5) 1 (\i. k 1) t" { assumption }
        rewrite [se, te, ue]; assumption }
      { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
        have ue "u1 = t" { assumption }
        rewrite [se, te, ue]; apply er >> assumption } } }
qed

theorem tnext_sysrun: !k z c p h nf vf R W t s1 u1.
  tnext (Mach k z c p h nf vf) R W t s1 u1 /\ svc h p /\
  ~(k 8 = 63) /\ ~(k 8 = 64) /\ ~(k 8 = 93) ==>
  sysrun (k 8) k h R W z c p nf vf t s1 u1
proof
  intro; unfold_at h1 [tnext_def]; cases h1
  { absurd }
  { absurd }
  { absurd }
  { have io "k 8 = 63 \/ k 8 = 64" { assumption }; cases io >> absurd }
  { absurd }
  { assumption }
qed

theorem tsys_wait: !R W G j P k z c p h t nf vf.
  svc h p /\ k 8 = 73 /\ G (elog_of t) /\ pp_args k h R W /\ (!x. h x < 256) /\
  (!v m. pp_return (k 0) (k 1) (k 2) h m v ==>
    ends (tlog R W) G j P (Mach (UPDATE k 0 v) z c (p + 4) m nf vf)
      (elog_of (Sys 6 (6 + 2 * k 1) (pp_record k h m v) t))) ==>
  ends (tlog R W) G (j + 1) P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have op "!v m. pp_return (k 0) (k 1) (k 2) h m v ==> ends (tlog R W) G j (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) m nf vf) (elog_of (Sys 6 (6 + 2 * k 1) (pp_record k h m v) t))" { assumption }
  have k8 "k 8 = 73" { assumption }
  apply ends_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 18446744073709551615) z c (p + 4) h nf vf" "elog_of (Sys 6 (6 + 2 * k 1) (pp_record k h h 18446744073709551615) t)"
    apply tlog_tnext; rewrite [tnext_def]; right; right; right; right; right
    split { assumption } { rewrite [k8]; apply sysrun_wait_i { assumption }
      { unfold [pp_return_def]; split
        { unfold [pp_frame_def]; split { intro; simp } { intro; apply h5 } }
        { right; unfold [WORD_def]; split >> arith } } } }
  { intro
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have so "sysrun (k 8) k h R W z c p nf vf t s1 u1"
      { apply tnext_sysrun >> { assumption | { rewrite [k8]; simp } } }
    unfold_at so [k8]
    obtain "?v m. pp_return (k 0) (k 1) (k 2) h m v /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) m nf vf /\ u1 = Sys 6 (6 + 2 * k 1) (pp_record k h m v) t"
      { apply sysrun_wait "R" "W"; assumption }
    have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) m nf vf" { assumption }
    have ue "u1 = Sys 6 (6 + 2 * k 1) (pp_record k h m v) t" { assumption }
    rewrite [se, te, ue]; apply op; assumption }
qed

define espent (b:num) (y:elog) = (b <= esize y);

theorem spent_app: !b e t. espent b t ==> espent b (eapp e t)
proof intro; have a "espent b t" { assumption }; unfold_at a [espent_def]; unfold [espent_def]; rewrite [esize_len]; arith qed

theorem spent_not: !b t. ~espent b t ==> esize t < b
proof intro; have a "~espent b t" { assumption }; unfold_at a [espent_def]; arith qed

theorem io_size: !e. io_only e ==> esize e = ecount e + wcount e
proof
  apply elog_induct
  { intro; rewrite [esize_def, ecount_def, wcount_def]; arith }
  { intro
    have r "io_only (Ev x0 x1 x2 x3)" { assumption }
    unfold_at r [io_only_def]
    have ih "esize x3 = ecount x3 + wcount x3" { apply h1; assumption }
    have kk "x0 = 0 \/ x0 = 1" { assumption }
    cases kk
    { have k "x0 = 0" { assumption }; simp [esize_def, ecount_def, wcount_def, k, ih]; arith }
    { have k "x0 = 1" { assumption }; simp [esize_def, ecount_def, wcount_def, k, ih]; arith } }
qed

theorem evx_seq: !N G X (P:'s -> 't -> bool) (Q:'s -> 't -> bool) s t.
  evs N G (\s t. X t \/ P s t) s t ==> (!s1 t1. P s1 t1 ==> evs N G (\s t. X t \/ Q s t) s1 t1) ==> evs N G (\s t. X t \/ Q s t) s t
proof
  intro
  apply evs_seq "N" "G" "\s t. X t \/ (P:'s -> 't -> bool) s t" >> { assumption | {
    intro
    have d "X t1 \/ (P:'s -> 't -> bool) s1 t1" { assumption }
    cases d
    { apply evs_rule1; left; assumption }
    { apply h2; assumption } } }
qed

theorem evx_exit: !N G X (P:'s -> 't -> bool) s t. X t ==> evs N G (\s t. X t \/ P s t) s t
proof intro; apply evs_rule1; left; assumption qed

theorem evs_evx: !N G X (P:'s -> 't -> bool) s t. evs N G P s t ==> evs N G (\s t. X t \/ P s t) s t
proof
  intro; apply evs_weak "N" "G" "G" "P" >> { { intro; assumption } | { intro; right; assumption } | assumption }
qed

define meets2x (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C (n:num)
  (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> 't -> 't -> bool)
  (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> 't -> (num -> (num -> num) -> 't -> bool) -> bool) (X:(num -> num) -> (num -> num) -> 't -> 't -> bool) (q:num) =
  !R W s t Q. c_enter C s q /\ c_room C R W s n /\
    Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
    evs (N R W) (A (c_args C s) (c_mem C s) t)
      (\u t1. X (c_args C s) (c_mem C s) t t1 \/ (c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\
        (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p))) s t;

theorem meets2_x: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z X q.
  meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==> meets2x N C n M A Z X q
proof
  intro; unfold [meets2x_def]; intro
  have e "evs ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply meets2_at "N" "C" "n" "M" "A" "Z" "q" >> assumption }
  apply evs_weak "N R W" "A (c_args C s) (c_mem C s) t" "A (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" >> { assumption | { intro; assumption } | { intro; right; conjs >> assumption } }
qed

theorem meets2x_at: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z X q R W (s:'s) t Q.
  meets2x N C n M A Z X q ==> c_enter C s q ==> c_room C R W s n ==>
  Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
  evs (N R W) (A (c_args C s) (c_mem C s) t) (\u t1. X (c_args C s) (c_mem C s) t t1 \/ (c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p))) s t
proof
  intro; unfold_at h1 [meets2x_def]; apply h1 >> assumption
qed

theorem meets2x_eqn: !N C a b M (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z X q. meets2x N C a M A Z X q ==> a = b ==> meets2x N C b M A Z X q
proof intro; have e "a = b" { assumption }; have m "meets2x N C a M A Z X q" { assumption }; unfold_at m [e]; assumption qed

define io_any (t:elog) (t1:elog) = ?e. t1 = eapp e t /\ io_only e;

define contract_any P (E:'a -> num -> seq -> num -> seq -> num -> bool) (t:elog) (Q:num -> 'a -> elog -> bool) =
  P /\ (!e w v. io_only e /\ E w v (gread e) (ecount e) (gwrote e) (wcount e) ==> Q v w (eapp e t));

theorem any_app_eq: !a b. io_only (eapp a b) <=> io_only a /\ io_only b
proof intro; rewrite [io_app_eq] qed

theorem any_app: !a b. io_only a /\ io_only b ==> io_only (eapp a b)
proof intro; rewrite [io_app_eq]; split >> assumption qed

theorem ro_any: !e. reads_only e ==> io_only e /\ wcount e = 0 /\ wlen e = 0
proof intro; apply ro_io; assumption qed

theorem ro_any1: !e. reads_only e ==> io_only e
proof intro; apply ro_io1; assumption qed

theorem any_nil: io_only Enil
proof simp [io_only_def] qed

theorem any_refl: !t. io_any t t
proof
  intro; unfold [io_any_def]; exists "Enil"; conjs { rewrite [eapp_def] } { simp [io_only_def] }
qed

theorem any_put: !t n (b:num -> num). io_any t (Ev 1 n b t)
proof
  intro; unfold [io_any_def]; exists "Ev 1 n b Enil"; conjs
  { rewrite [eapp_def] }
  { simp [io_only_def] }
qed

theorem io_any_of: !K N t t1. io_ok K N t t1 ==> io_any t t1
proof
  intro; unfold_at h1 [io_ok_def]
  unfold [io_any_def]; exists "e"; conjs >> assumption
qed

theorem rd_any: !K N t t1. rd_ok K N t t1 ==> io_any t t1
proof
  intro; apply io_any_of "K" "N"; apply rd_io; assumption
qed

theorem any_back: !t0 e k m (c:num -> num). io_any t0 (Ev k m c (eapp e t0)) ==> io_any t0 (eapp e t0)
proof
  intro; unfold_at h1 [io_any_def]
  have eq "Ev k m c (eapp e t0) = eapp e' t0" { assumption }
  have eq2 "eapp (Ev k m c e) t0 = eapp e' t0" { rewrite [eapp_def, eq] }
  have ee "Ev k m c e = e'" { apply eapp_cancel "Ev k m c e" "e'" "t0"; assumption }
  have io "io_only e'" { assumption }
  have ee2 "e' = Ev k m c e" { rewrite [ee] }
  unfold_at io [ee2, io_only_def]
  unfold [io_any_def]; exists "e"; conjs >> { simp [] | assumption }
qed

theorem any_back_any: !t0 e. (?k m (c:num -> num). io_any t0 (Ev k m c (eapp e t0))) ==> io_any t0 (eapp e t0)
proof intro; apply any_back "t0" "e" "k" "m" "c"; assumption qed

theorem contract_any_more: !P E t (Q:num -> 'a -> elog -> bool) Q1.
  (!v w e. io_only e /\ Q v w (eapp e t) ==> Q1 v w (eapp e t)) ==> contract_any P E t Q ==> contract_any P E t Q1
proof
  intro; have c "contract_any P E t (Q:num -> 'a -> elog -> bool)" { assumption }; unfold_at c [contract_any_def]
  unfold [contract_any_def]; split { assumption }
  intro; apply h1; conjs >> { assumption | { apply h4; conjs >> assumption } }
qed

theorem evs_weakx: !N G G1 X (P:'s -> 't -> bool) P1. (!t. G t ==> G1 t) ==> (!s t. P s t ==> P1 s t) ==>
  !s t. evs N G (\s t. X t \/ P s t) s t ==> evs N G1 (\s t. X t \/ P1 s t) s t
proof
  intro
  apply evs_weak "N" "G" "G1" "\s t. X t \/ (P:'s -> 't -> bool) s t" >> { assumption | {
    intro
    have d "X t' \/ (P:'s -> 't -> bool) s' t'" { assumption }
    cases d { left; assumption } { right; apply h2; assumption } } | assumption }
qed

define eprog (b:num) (y:elog) (a:num) (m:num) (k:num) = (b < esize y + a \/ (b <= esize y + a /\ m < k));

theorem eprog_split: !b y a m k. eprog b y a m k ==> espent b y \/ (?a1. a1 < a /\ b <= esize y + a1) \/ (b <= esize y + a /\ m < k)
proof
  intro
  have p "b < esize y + a \/ (b <= esize y + a /\ m < k)" { have p0 "eprog b y a m k" { assumption }; unfold_at p0 [eprog_def]; assumption }
  cases p { cases "a = 0" { left; unfold [espent_def]; arith } { right; left; have d "a = 1 + DIFF a 1" { apply diff_spec; arith }; exists "DIFF a 1"; arith } } { right; right; split >> assumption }
qed

theorem prog_ev: !b e y a m k. b <= esize y + a ==> 0 < esize e ==> eprog b (eapp e y) a m k
proof intro; unfold [eprog_def, esize_len]; left; arith qed

theorem prog_m: !b e y a m k. b <= esize y + a ==> m < k ==> eprog b (eapp e y) a m k
proof intro; unfold [eprog_def, esize_len]; right; split >> { arith | assumption } qed

theorem prog_start: !b y. b <= esize y + b
proof intro; arith qed

theorem meets2x_guard: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) A1 Z q X.
  meets2x (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z X q ==> (!a h t x. A a h t x ==> A1 a h t x) ==> meets2x N C n M A1 Z X q
proof
  intro; unfold [meets2x_def]; intro
  have e "evs ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) (\u t1. X (c_args C s) (c_mem C s) t t1 \/ (c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p))) s t"
    { apply meets2x_at "N" "C" "n" "M" "A" "Z" "X" "q" >> assumption }
  apply evs_weakx "N R W" "A (c_args C s) (c_mem C s) t" "A1 (c_args C s) (c_mem C s) t" "X (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" >> { assumption | { intro; apply h2; assumption } | { intro; conjs >> assumption } }
qed

theorem meets2x_anyl: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q X.
  meets2x (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z X q ==> meets2x N C n M anyl Z X q
proof
  intro; apply meets2x_guard "N" "C" "n" "M" "A" >> { assumption | { intro; unfold [anyl_def] } }
qed

theorem guard_postx: !C n M (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z q X.
  meets2x tlog C n M anyl Z X q ==>
  (!U V a h t Q. Z U V a h t Q ==> Z U V a h t (\v h1 x. Q v h1 x /\ A a h t x)) ==>
  (!a h t e k m (c:num -> num). A a h t (Ev k m c (eapp e t)) ==> A a h t (eapp e t)) ==>
  (!a h t x. X a h t x ==> A a h t x) ==>
  meets2x tlog C n M A Z X q
proof
  intro; unfold [meets2x_def]; intro
  have cl "!a h t e k m (c:num -> num). (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) a h t (Ev k m c (eapp e t)) ==> A a h t (eapp e t)" { assumption }
  have xa "!a h t x. X a h t x ==> (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) a h t x" { assumption }
  have zz "Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t (\v h1 x. (Q:num -> (num -> num) -> elog -> bool) v h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x)" { apply h2; assumption }
  have e "evs (tlog R W) (anyl (c_args C s) (c_mem C s) t) (\u t1. X (c_args C s) (c_mem C s) t t1 \/ (c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p))) s t"
    { note k meets2x_at "tlog" "C" "n" "M" "anyl" "Z" "X" "q" "R" "W" "s" "t" "\v h1 x. (Q:num -> (num -> num) -> elog -> bool) v h1 x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x"; simp_at k []; assumption }
  have b "evs (tlog R W) (\x. anyl (c_args C s) (c_mem C s) t x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x) (\u t1. X (c_args C s) (c_mem C s) t t1 \/ (c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ A (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p))) s t"
    { apply evs_bound "tlog R W" "anyl (c_args C s) (c_mem C s) t" "\u t1. X (c_args C s) (c_mem C s) t t1 \/ (c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p))" "A (c_args C s) (c_mem C s) t" "\x. ?e. x = eapp e t"
      { intro
        have xe "x = eapp e t" { assumption }
        have d "X (c_args C s) (c_mem C s) t x \/ (c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p))" { assumption }
        cases d
        { apply xa; assumption }
        { assumption } }
      { intro1; intro1; intro1; intro1; intro; intro
        have g "x1 = x \/ ?k m (c:num -> num). x1 = Ev k m c x" { apply tlog_grow "R" "W" "s'" "x" "s1"; assumption }
        have xe "x = eapp e t" { assumption }
        cases g
        { have q1 "x1 = x" { assumption }; split { exists "e"; rewrite [q1, xe] } { intro; have a "A (c_args C s) (c_mem C s) t x1" { assumption }; unfold_at a [q1]; assumption } }
        { have q1 "x1 = Ev k m c x" { assumption }
          split { exists "Ev k m c e"; rewrite [q1, xe, eapp_def] }
          { intro; rewrite [xe]; apply cl "c_args C s" "c_mem C s" "t" "e" "k" "m" "c"; have a "A (c_args C s) (c_mem C s) t x1" { assumption }; unfold_at a [q1, xe]; assumption } } }
      { assumption }
      { exists "Enil"; rewrite [eapp_def] } }
  apply evs_weakx "tlog R W" "\x. anyl (c_args C s) (c_mem C s) t x /\ (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) (c_args C s) (c_mem C s) t x" "A (c_args C s) (c_mem C s) t" "X (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ ((Q:num -> (num -> num) -> elog -> bool) (c_result C u) (c_mem C u) t1 /\ A (c_args C s) (c_mem C s) t t1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" >> { { intro; cases h1; assumption } | { intro; conjs >> assumption } | assumption }
qed

theorem evs_weakx2: !N G G1 X X1 (P:'s -> 't -> bool) P1. (!t. G t ==> G1 t) ==> (!t. X t ==> X1 t) ==> (!s t. P s t ==> P1 s t) ==>
  !s t. evs N G (\s t. X t \/ P s t) s t ==> evs N G1 (\s t. X1 t \/ P1 s t) s t
proof
  intro
  apply evs_weak "N" "G" "G1" "\s t. X t \/ (P:'s -> 't -> bool) s t" >> { assumption | {
    intro
    have d "X t' \/ (P:'s -> 't -> bool) s' t'" { assumption }
    cases d { left; apply h2; assumption } { right; apply h3; assumption } } | assumption }
qed

theorem io_any_refl: !t. io_any t t
proof intro; apply any_refl qed

theorem io_any_back_any: !t0 e. (?k m (c:num -> num). io_any t0 (Ev k m c (eapp e t0))) ==> io_any t0 (eapp e t0)
proof intro; apply any_back_any; exists "k" "m" "c"; assumption qed

theorem tlog_routex: !selr lo hi m0 q s n (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (X1:(num -> num) -> (num -> num) -> elog -> elog -> bool) (X2:(num -> num) -> (num -> num) -> elog -> elog -> bool).
  selr < 16 /\ route_code selr s (within lo hi (fetch m0)) q /\ q + 12 + s < WORD /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) /\
  meets2x tlog (sys_conv lo hi m0) n M1 anyl Z X1 (q + 12) /\ meets2x tlog (sys_conv lo hi m0) n M2 anyl Y X2 (q + 12 + s) ==>
  meets2x tlog (sys_conv lo hi m0) n (route_writes selr M1 M2) anyl (route_event selr Z Y) (route_exit selr X1 X2) q
proof
  intro
  have zl "!U V r h t Q. (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have yl "!U V r h t Q. (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) U V r h t Q ==> ?t0. t = elog_of t0" { assumption }
  have mz "meets2x tlog (sys_conv lo hi m0) n M1 anyl Z X1 (q + 12)" { assumption }
  have my "meets2x tlog (sys_conv lo hi m0) n M2 anyl Y X2 (q + 12 + s)" { assumption }
  obtain "?f. f = within lo hi (fetch m0)" { exists "within lo hi (fetch m0)"; simp [] }
  have fdef "f = within lo hi (fetch m0)" { assumption }
  have fback "within lo hi (fetch m0) = f" { rewrite [fdef] }
  have code "route_code selr s f q" { rewrite [fdef]; assumption }
  unfold_at code [route_code_def, installed_def]
  have i1 "f q = Cbz selr 12" { assumption }
  have e2 "q + 4 + 4 = q + 8" { arith }
  have i2 "f (q + 4) = Subi selr selr 1" { assumption }
  have i3a "f (q + 4 + 4) = Branch (4 + s)" { assumption }
  unfold_at i3a [e2]
  have i3 "f (q + 8) = Branch (4 + s)" { assumption }
  unfold [meets2x_def, sys_conv_parts]; intro
  use mach_cases "s'"
  have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s' = q" { assumption }; unfold_at a [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have a "fine (regs s') (memory s')" { assumption }; unfold_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s') n" { assumption }; unfold_at a [se, regs_def]; assumption }
  have ag "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have a "!x. lo <= x /\ x < hi ==> memory s' x = m0 x" { assumption }; unfold_at a [se, memory_def]; assumption }
  have ut "untouched W lo hi" { assumption }
  have pk "route_event selr Z Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t (Q:num -> (num -> num) -> elog -> bool)"
    { have a "route_event selr Z Y (\p. R p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (\p. W p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (regs s') (memory s') t (Q:num -> (num -> num) -> elog -> bool)" { assumption }
      unfold_at a [se, regs_def, memory_def]; assumption }
  unfold_at pk [route_event_def]
  have either "(x0 selr = 0 /\ Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t (Q:num -> (num -> num) -> elog -> bool)) \/ (~(x0 selr = 0) /\ Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 selr (DIFF (x0 selr) 1)) x4 t (Q:num -> (num -> num) -> elog -> bool))" { assumption }
  have words "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  rewrite [se, regs_def, memory_def, pq]
  cases "x0 selr = 0"
  { have zero "x0 selr = 0" { assumption }
    have zz "Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t (Q:num -> (num -> num) -> elog -> bool)" { cases either { assumption } { absurd } }
    obtain "?t0. t = elog_of t0" { apply zl "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "x0" "x4" "t" "Q"; assumption }
    have te "t = elog_of t0" { assumption }
    have w "WADD q 12 = q + 12" { apply wadd_small { simp } { arith } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 12) x4 x5 x6" { rewrite [step_def, i1, go_def, zero, w]; simp }
    have ev "evs (tlog R W) (anyl x0 x4 t) (\v t1. X1 x0 x4 t t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p))) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t"
      { have a "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) t) (\u t1. X1 (c_args (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) t t1 \/ (c_leave (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6) u /\ (Q:num -> (num -> num) -> elog -> bool) (c_result (sys_conv lo hi m0) u) (c_mem (sys_conv lo hi m0) u) t1 /\ (!p. ~c_own (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6) n p /\ ~M1 (c_args (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6)) p ==> c_mem (sys_conv lo hi m0) u p = c_mem (sys_conv lo hi m0) (Mach x0 x1 x2 (q + 12) x4 x5 x6) p))) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t"
          { apply meets2x_at "tlog" "sys_conv lo hi m0" "n" "M1" "anyl" "Z" "X1" "q + 12" "R" "W" "Mach x0 x1 x2 (q + 12) x4 x5 x6" "t" "Q"
            { assumption }
            { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] | { intro; apply ag >> assumption } } }
            { unfold [sys_conv_parts]; rewrite [regs_def]; conjs >> assumption }
            { unfold [sys_conv_parts]; rewrite [regs_def, memory_def]; assumption } }
        unfold_at a [sys_conv_parts, regs_def, memory_def]; assumption }
    rewrite [te]
    apply seg_go2 "R" "W" "lo" "hi" "m0" "Mach x0 x1 x2 q x4 x5 x6" "anyl x0 x4 (elog_of t0)" "\v t1. route_exit selr X1 X2 x0 x4 (elog_of t0) t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p))" "t0" >> { assumption | { intro; rewrite [memory_def]; apply ag >> assumption } | { unfold [anyl_def] } | {
      exists "Mach x0 x1 x2 (q + 12) x4 x5 x6"; split { rewrite [fback]; apply reaches_rule2; rewrite [s1]; apply reaches_rule1 }
      unfold [evg_def]; intro
      have ev0 "evs (tlog R W) (anyl x0 x4 (elog_of t0)) (\v t1. X1 x0 x4 (elog_of t0) t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p))) (Mach x0 x1 x2 (q + 12) x4 x5 x6) (elog_of t0)" { have a "evs (tlog R W) (anyl x0 x4 t) (\v t1. X1 x0 x4 t t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p))) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t" { assumption }; unfold_at a [te]; assumption }
      apply evs_weak "tlog R W" "anyl x0 x4 (elog_of t0)" "anyl x0 x4 (elog_of t0)" "\v t1. X1 x0 x4 (elog_of t0) t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p))" "\v t1. route_exit selr X1 X2 x0 x4 (elog_of t0) t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p))" >> { assumption | { intro; assumption } | {
        intro_as "v" "t1"; intro
        have d "X1 x0 x4 (elog_of t0) t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(M1) x0 p ==> memory v p = x4 p))" { assumption }
        cases d
        { left; unfold [route_exit_def]; left; split >> assumption }
        { right
        have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory v p = x4 p" { assumption }
        conjs >> { assumption | { intro1; intro; apply fr { assumption } { intro; have no "~route_writes selr M1 M2 x0 p" { assumption }; simp_at no [route_writes_def, zero] } } } } } } } }
  }
  { have nf "~(x0 selr = 0)" { assumption }
    have yy "Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 selr (DIFF (x0 selr) 1)) x4 t (Q:num -> (num -> num) -> elog -> bool)" { cases either { absurd } { assumption } }
    obtain "?t0. t = elog_of t0" { apply yl "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "UPDATE x0 selr (DIFF (x0 selr) 1)" "x4" "t" "Q"; assumption }
    have te "t = elog_of t0" { assumption }
    have one "1 <= x0 selr" { note zo zero_or_more "x0 selr"; cases zo { absurd } { assumption } }
    note dd diff_spec "x0 selr" "1"
    note bound words "selr"
    have sub "WSUB (x0 selr) 1 = DIFF (x0 selr) 1" { apply wsub_small { arith } { assumption } }
    have dl "DIFF (x0 selr) 1 < WORD" { arith }
    clear dd
    obtain "?u. u = UPDATE x0 selr (DIFF (x0 selr) 1)" { exists "UPDATE x0 selr (DIFF (x0 selr) 1)"; simp }
    have ud "u = UPDATE x0 selr (DIFF (x0 selr) 1)" { assumption }
    have back "UPDATE x0 selr (DIFF (x0 selr) 1) = u" { rewrite [ud] }
    unfold_at yy [back]
    have uo "!y. ~(y = selr) ==> u y = x0 y" { intro; rewrite [ud]; apply update_same; assumption }
    have u31 "u 31 = x0 31" { apply uo; arith }
    have u30 "u 30 = x0 30" { apply uo; arith }
    have fu "fine u x4"
      { unfold_at fn [fine_def]; unfold [fine_def]; split
        { intro; cases "y = selr"
          { have e "y = selr" { assumption }; rewrite [e, ud, update_at]; assumption }
          { note e uo "y"; rewrite [e]; apply words } }
        { assumption } }
    have su "stack R W u n" { unfold_at st [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
    have abu "abi u x0" { rewrite [ud]; apply abi_upd; arith }
    clear ud
    have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
    have w3 "WADD (q + 8) (4 + s) = q + 12 + s" { apply wadd_small { arith } { assumption } }
    have no "x0 selr = 0 <=> F" { split { intro; absurd } { intro; absurd } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 4) x4 x5 x6" { rewrite [step_def, i1, go_def, no, cond_false, w1] }
    have s2 "step (Mach x0 x1 x2 (q + 4) x4 x5 x6) f R W = Mach u x1 x2 (q + 8) x4 x5 x6" { rewrite [step_def, i2, go_def, sub, back, w2] }
    have s3 "step (Mach u x1 x2 (q + 8) x4 x5 x6) f R W = Mach u x1 x2 (q + 12 + s) x4 x5 x6" { rewrite [step_def, i3, go_def, w3] }
    have ev "evs (tlog R W) (anyl u x4 t) (\v t1. X2 u x4 t t1 \/ ((mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p))) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t"
      { have a "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) t) (\v t1. X2 (c_args (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) t t1 \/ (c_leave (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) v /\ (Q:num -> (num -> num) -> elog -> bool) (c_result (sys_conv lo hi m0) v) (c_mem (sys_conv lo hi m0) v) t1 /\ (!p. ~c_own (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) n p /\ ~M2 (c_args (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) p ==> c_mem (sys_conv lo hi m0) v p = c_mem (sys_conv lo hi m0) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) p))) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t"
          { apply meets2x_at "tlog" "sys_conv lo hi m0" "n" "M2" "anyl" "Y" "X2" "q + 12 + s" "R" "W" "Mach u x1 x2 (q + 12 + s) x4 x5 x6" "t" "Q"
            { assumption }
            { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] | { intro; apply ag >> assumption } } }
            { unfold [sys_conv_parts]; rewrite [regs_def, u31]; conjs >> assumption }
            { unfold [sys_conv_parts]; rewrite [regs_def, memory_def, u31]; assumption } }
        unfold_at a [sys_conv_parts, regs_def, memory_def]; assumption }
    rewrite [te]
    apply seg_go2 "R" "W" "lo" "hi" "m0" "Mach x0 x1 x2 q x4 x5 x6" "anyl x0 x4 (elog_of t0)" "\v t1. route_exit selr X1 X2 x0 x4 (elog_of t0) t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p))" "t0" >> { assumption | { intro; rewrite [memory_def]; apply ag >> assumption } | { unfold [anyl_def] } | {
      exists "Mach u x1 x2 (q + 12 + s) x4 x5 x6"; split { rewrite [fback]; apply reaches_rule2; rewrite [s1]; apply reaches_rule2; rewrite [s2]; apply reaches_rule2; rewrite [s3]; apply reaches_rule1 }
      unfold [evg_def]; intro
      have ev0 "evs (tlog R W) (anyl u x4 (elog_of t0)) (\v t1. X2 u x4 (elog_of t0) t1 \/ ((mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p))) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) (elog_of t0)" { have a "evs (tlog R W) (anyl u x4 t) (\v t1. X2 u x4 t t1 \/ ((mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p))) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t" { assumption }; unfold_at a [te]; assumption }
      apply evs_weak "tlog R W" "anyl u x4 (elog_of t0)" "anyl x0 x4 (elog_of t0)" "\v t1. X2 u x4 (elog_of t0) t1 \/ ((mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p))" "\v t1. route_exit selr X1 X2 x0 x4 (elog_of t0) t1 \/ ((mpc v = x0 30 /\ abi (regs v) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~(route_writes selr (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool)) x0 p ==> memory v p = x4 p))" >> { assumption | { intro; unfold [anyl_def] } | {
        intro_as "v" "t1"; intro
        have d "X2 u x4 (elog_of t0) t1 \/ ((mpc v = u 30 /\ abi (regs v) u) /\ (Q:num -> (num -> num) -> elog -> bool) (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M2) u p ==> memory v p = x4 p))" { assumption }
        cases d
        { left; unfold [route_exit_def]; right; split { assumption } { rewrite [back]; assumption } }
        { right
        have pc "mpc v = u 30" { assumption }
        have fr "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p" { assumption }
        conjs
        { rewrite [pc, u30] }
        { apply abi_link "regs v" "u" "x0" >> assumption }
        { assumption }
        { intro1; intro; apply fr { rewrite [u31]; assumption } { intro; have np "~route_writes selr M1 M2 x0 p" { assumption }; have yes "route_writes selr M1 M2 x0 p" { unfold [route_writes_def]; right; split { assumption } { rewrite [back]; assumption } }; absurd } } } } } } }
  }
qed

theorem tlog_pickx: !lo hi m0 q s n (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (X1:(num -> num) -> (num -> num) -> elog -> elog -> bool) (X2:(num -> num) -> (num -> num) -> elog -> elog -> bool).
  selector s (within lo hi (fetch m0)) q /\ q + 12 + s < WORD /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) /\
  meets2x tlog (sys_conv lo hi m0) n M1 anyl Z X1 (q + 12) /\ meets2x tlog (sys_conv lo hi m0) n M2 anyl Y X2 (q + 12 + s) ==>
  meets2x tlog (sys_conv lo hi m0) n (pickm M1 M2) anyl (pick2 Z Y) (pickA X1 X2) q
proof
  intro
  have z "pick2 Z Y = route_event 7 Z Y" { ext; ext; ext; ext; ext; ext; simp [pick2_def, route_event_def] }
  have m "pickm M1 M2 = route_writes 7 M1 M2" { ext; ext; simp [pickm_def, route_writes_def] }
  have x "pickA X1 X2 = route_exit 7 X1 X2" { ext; ext; ext; ext; simp [pickA_def, route_exit_def] }
  rewrite [m, z, x]
  apply tlog_routex "7" "lo" "hi" "m0" "q" "s" >> { assumption | simp | { unfold [route_code_def]; have i "selector s (within lo hi (fetch m0)) q" { assumption }; unfold_at i [selector_def]; assumption } }
qed

theorem tlog_pick8x: !lo hi m0 q s n (M1:(num -> num) -> num -> bool) (M2:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (X1:(num -> num) -> (num -> num) -> elog -> elog -> bool) (X2:(num -> num) -> (num -> num) -> elog -> elog -> bool).
  selector8 s (within lo hi (fetch m0)) q /\ q + 12 + s < WORD /\
  (!U V r h t Q. Z U V r h t Q ==> ?t0. t = elog_of t0) /\ (!U V r h t Q. Y U V r h t Q ==> ?t0. t = elog_of t0) /\
  meets2x tlog (sys_conv lo hi m0) n M1 anyl Z X1 (q + 12) /\ meets2x tlog (sys_conv lo hi m0) n M2 anyl Y X2 (q + 12 + s) ==>
  meets2x tlog (sys_conv lo hi m0) n (pickm8 M1 M2) anyl (pick2_8 Z Y) (pickA8 X1 X2) q
proof
  intro
  have z "pick2_8 Z Y = route_event 8 Z Y" { ext; ext; ext; ext; ext; ext; simp [pick2_8_def, route_event_def] }
  have m "pickm8 M1 M2 = route_writes 8 M1 M2" { ext; ext; simp [pickm8_def, route_writes_def] }
  have x "pickA8 X1 X2 = route_exit 8 X1 X2" { ext; ext; ext; ext; simp [pickA8_def, route_exit_def] }
  rewrite [m, z, x]
  apply tlog_routex "8" "lo" "hi" "m0" "q" "s" >> { assumption | simp | { unfold [route_code_def]; have i "selector8 s (within lo hi (fetch m0)) q" { assumption }; unfold_at i [selector8_def]; assumption } }
qed

theorem any_ext: !w e t lg y. y = eapp w lg ==> io_only w ==> lg = eapp e t ==> io_only e ==> io_any t y
proof
  intro
  have ye "y = eapp w lg" { assumption }
  have le "lg = eapp e t" { assumption }
  unfold [io_any_def]
  exists "eapp w e"
  split { rewrite [ye, le, eapp_assoc] } { apply any_app >> assumption }
qed

theorem any_trans: !t lg y. io_any t lg ==> io_any lg y ==> io_any t y
proof
  intro
  have a "io_any t lg" { assumption }
  have b "io_any lg y" { assumption }
  unfold_at a [io_any_def]
  have le "lg = eapp e t" { assumption }
  have ie "io_only e" { assumption }
  unfold_at b [io_any_def]
  have ye "y = eapp e' lg" { assumption }
  have iw "io_only e'" { assumption }
  apply any_ext "e'" "e" "t" "lg" "y" >> assumption
qed

theorem exit_any: !e lg t b y P. lg = eapp e t ==> io_only e ==> (P ==> io_any lg y) ==> espent b y /\ P ==> espent b y /\ io_any t y
proof
  intro
  have le "lg = eapp e t" { assumption }
  have ie "io_only e" { assumption }
  have k "io_any lg y" { apply h3; assumption }
  split { assumption }
  apply any_trans "t" "lg" "y" >> { assumption | { unfold [io_any_def]; exists "e"; split >> assumption } }
qed

theorem exit_any2: !e lg t b y P. lg = eapp e t ==> io_only e ==> (P ==> io_any lg y) ==> espent b y /\ P ==> io_any t y
proof
  intro
  have k "espent b y /\ io_any t y" { apply exit_any "e" "lg" "t" "b" "y" "P" >> assumption }
  cases k; assumption
qed

primrec kcount_r:
  (!K. kcount_r Enil K = 0) /\
  (!k n (b:num -> num) e K. kcount_r (Ev k n b e) K = kcount_r e K + (if k = K then 1 else 0));

primrec klen_r:
  (!K. klen_r Enil K = 0) /\
  (!k n (b:num -> num) e K. klen_r (Ev k n b e) K = klen_r e K + (if k = K then n else 0));

primrec kat_r:
  (!K i. kat_r Enil K i = 0) /\
  (!k n (b:num -> num) e K i. kat_r (Ev k n b e) K i = (if k = K then (if i < klen_r e K then kat_r e K i else b (DIFF i (klen_r e K))) else kat_r e K i));

define kcount K (e:elog) = kcount_r e K;

define klen K (e:elog) = klen_r e K;

define kat K (e:elog) i = kat_r e K i;

define kseq K (e:elog) = sq_of (klen K e) (kat K e);

theorem kcount_eq: (!K. kcount K Enil = 0) /\ (!K k n (b:num -> num) e. kcount K (Ev k n b e) = kcount K e + (if k = K then 1 else 0))
proof split >> { intro; unfold [kcount_def]; rewrite [kcount_r_def] } qed

theorem klen_eq: (!K. klen K Enil = 0) /\ (!K k n (b:num -> num) e. klen K (Ev k n b e) = klen K e + (if k = K then n else 0))
proof split >> { intro; unfold [klen_def]; rewrite [klen_r_def] } qed

theorem kat_eq: (!K i. kat K Enil i = 0) /\ (!K k n (b:num -> num) e i. kat K (Ev k n b e) i = (if k = K then (if i < klen K e then kat K e i else b (DIFF i (klen K e))) else kat K e i))
proof split >> { intro; unfold [kat_def, klen_def]; rewrite [kat_r_def] } qed

primrec sys_only:
  (sys_only Enil <=> T) /\
  (!k n (b:num -> num) e. sys_only (Ev k n b e) <=> ~(k = 2) /\ sys_only e);


theorem kcount_app: !K a b. kcount K (eapp a b) = kcount K a + kcount K b
proof intro1; apply elog_induct { intro; rewrite [eapp_def, kcount_eq]; arith } { intro; rewrite [eapp_def, kcount_eq, h1]; arith } qed


theorem kseq_len: !K e. sq_len (kseq K e) = klen K e
proof intro; unfold [kseq_def, sq_len_of] qed


theorem klen_app: !K a b. klen K (eapp a b) = klen K a + klen K b
proof intro1; apply elog_induct { intro; rewrite [eapp_def, klen_eq]; arith } { intro; rewrite [eapp_def, klen_eq, h1]; arith } qed


theorem kat_pre: !K a b i. i < klen K b ==> kat K (eapp a b) i = kat K b i
proof
  intro1; apply elog_induct
  { intro; simp [eapp_def] }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < klen K b ==> kat K (eapp d b) i = kat K b i" { assumption }
    have la "klen K (eapp d b) = klen K d + klen K b" { apply klen_app }
    have l2 "i < klen K (eapp d b)" { arith }
    have g "kat K (eapp d b) i = kat K b i" { apply ih; assumption }
    have l3 "i < klen K d + klen K b" { arith }
    simp [eapp_def, kat_eq, l2, g, la, l3] }
qed


theorem kat_new: !K a b i. i < klen K a ==> kat K (eapp a b) (klen K b + i) = kat K a i
proof
  intro1; apply elog_induct
  { intro; have a "i < klen K Enil" { assumption }; simp_at a [klen_eq]; arith }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < klen K d ==> kat K (eapp d b) (klen K b + i) = kat K d i" { assumption }
    have la "klen K (eapp d b) = klen K d + klen K b" { apply klen_app }
    cases "k = K"
    { have kz "k = K" { assumption }
      cases "i < klen K d"
      { have il "i < klen K d" { assumption }
        have g "kat K (eapp d b) (klen K b + i) = kat K d i" { apply ih; assumption }
        have l1 "klen K b + i < klen K (eapp d b)" { arith }
        have l3 "klen K b + i < klen K d + klen K b" { arith }
        simp [eapp_def, kat_eq, kz, l1, il, g, la, l3] }
      { have il "~(i < klen K d)" { assumption }
        have l1 "~(klen K b + i < klen K (eapp d b))" { intro; arith }
        have e2 "i = klen K d + DIFF i (klen K d)" { apply diff_spec; arith }
        have e1 "klen K b + i = klen K (eapp d b) + DIFF i (klen K d)" { rewrite [la]; arith }
        have d0 "DIFF (klen K b + i) (klen K d + klen K b) = DIFF i (klen K d)" { have e3 "klen K b + i = klen K d + klen K b + DIFF i (klen K d)" { arith }; rewrite [e3]; apply diff_cancel }
        have l3 "~(klen K b + i < klen K d + klen K b)" { intro; arith }
        have l4 "~(klen K d + klen K b + DIFF i (klen K d) < klen K d + klen K b)" { intro; arith }
        have d5 "DIFF (klen K d + klen K b + DIFF i (klen K d)) (klen K d + klen K b) = DIFF i (klen K d)" { apply diff_cancel }
        simp [eapp_def, kat_eq, kz, l3, il, d0]
        simp [l4, d5] } }
    { have kn "~(k = K)" { assumption }
      have hi "i < klen K (Ev k n c d)" { assumption }
      simp_at hi [klen_eq, kn]
      have il "i < klen K d" { arith }
      have g "kat K (eapp d b) (klen K b + i) = kat K d i" { apply ih; assumption }
      simp [eapp_def, kat_eq, kn, g] } }
qed


theorem kseq_pre: !K a b i. i < klen K b ==> sq_at (kseq K (eapp a b)) i = sq_at (kseq K b) i
proof
  intro
  have la "klen K (eapp a b) = klen K a + klen K b" { apply klen_app }
  have l2 "i < klen K (eapp a b)" { arith }
  have g "kat K (eapp a b) i = kat K b i" { apply kat_pre; assumption }
  have l3 "i < klen K a + klen K b" { arith }
  unfold [kseq_def]; simp [l2, g, h1, la, l3]
qed


theorem kseq_new: !K a b i. i < klen K a ==> sq_at (kseq K (eapp a b)) (klen K b + i) = sq_at (kseq K a) i
proof
  intro
  have la "klen K (eapp a b) = klen K a + klen K b" { apply klen_app }
  have l2 "klen K b + i < klen K (eapp a b)" { arith }
  have g "kat K (eapp a b) (klen K b + i) = kat K a i" { apply kat_new; assumption }
  have l3 "klen K b + i < klen K a + klen K b" { arith }
  unfold [kseq_def]; simp [l2, g, h1, la, l3]
qed


theorem kseq_split: !K a b j. sq_at (kseq K (eapp a b)) j = (if j < klen K b then sq_at (kseq K b) j else sq_at (kseq K a) (DIFF j (klen K b)))
proof
  intro
  cases "j < klen K b"
  { have l "j < klen K b" { assumption }; simp [l]; apply kseq_pre; assumption }
  { have l "~(j < klen K b)" { assumption }; simp [l]
    have e0 "j = klen K b + DIFF j (klen K b)" { apply diff_spec; arith }
    have e "klen K b + DIFF j (klen K b) = j" { arith }
    cases "DIFF j (klen K b) < klen K a"
    { have g "sq_at (kseq K (eapp a b)) (klen K b + DIFF j (klen K b)) = sq_at (kseq K a) (DIFF j (klen K b))" { apply kseq_new; assumption }
      simp_at g [e]; assumption }
    { have n1 "~(DIFF j (klen K b) < klen K a)" { assumption }
      have la "klen K (eapp a b) = klen K a + klen K b" { apply klen_app }
      have n2 "~(j < klen K a + klen K b)" { intro; arith }
      unfold [kseq_def]; simp [sq_at_of_if, la, n1, n2] } }
qed


theorem kseq_app: !K a b. kseq K (eapp a b) = sq_cat (kseq K b) (kseq K a)
proof
  intro
  apply sq_ext >> { { simp [sq_len_cat, kseq_len, klen_app]; arith } | { intro; intro; simp [kseq_split, sq_at_cat, kseq_len] } }
qed


theorem kseq_quiet: !K a b. klen K a <= 0 ==> kseq K (eapp a b) = kseq K b
proof
  intro
  intro
  have z "klen K a = 0" { arith }
  apply sq_ext >> { { simp [kseq_len, klen_app, z] } | { intro; intro; have i1 "i < klen K b" { simp_at h2 [kseq_len, klen_app, z]; assumption }; simp [kseq_split, i1] } }
qed


theorem kcount_le: !K k n (b:num -> num) e. kcount K e <= kcount K (Ev k n b e)
proof
  intro; cases "k = K"
  { { simp [kcount_eq, h1]; arith } | { simp [kcount_eq, h1] } }
  { { simp [kcount_eq, h1]; arith } | { simp [kcount_eq, h1] } }
qed


theorem klen_le: !K k n (b:num -> num) e. klen K e <= klen K (Ev k n b e)
proof
  intro; cases "k = K"
  { { simp [klen_eq, h1]; arith } | { simp [klen_eq, h1] } }
  { { simp [klen_eq, h1]; arith } | { simp [klen_eq, h1] } }
qed


theorem kcount_nil: !K. kcount K Enil = 0
proof intro; simp [kcount_eq] qed


theorem klen_nil: !K. klen K Enil = 0
proof intro; simp [klen_eq] qed


theorem kseq_nil: !K. sq_len (kseq K Enil) = 0
proof intro; unfold [kseq_def, sq_len_of]; simp [klen_eq] qed

theorem ecount_k: !e. ecount e = kcount 0 e
proof apply elog_induct { rewrite [ecount_def, kcount_eq] } { intro; rewrite [ecount_def, kcount_eq, h1] } qed

theorem elen_k: !e. elen e = klen 0 e
proof apply elog_induct { rewrite [elen_def, klen_eq] } { intro; rewrite [elen_def, klen_eq, h1] } qed

theorem wcount_k: !e. wcount e = kcount 1 e
proof apply elog_induct { rewrite [wcount_def, kcount_eq] } { intro; rewrite [wcount_def, kcount_eq, h1] } qed

theorem wlen_k: !e. wlen e = klen 1 e
proof apply elog_induct { rewrite [wlen_def, klen_eq] } { intro; rewrite [wlen_def, klen_eq, h1] } qed

theorem gat_k: !e i. gat e i = kat 0 e i
proof apply elog_induct { intro; rewrite [gat_def, kat_eq] } { intro; rewrite [gat_def, kat_eq, elen_k, h1] } qed

theorem wat_k: !e i. wat e i = kat 1 e i
proof apply elog_induct { intro; rewrite [wat_def, kat_eq] } { intro; rewrite [wat_def, kat_eq, wlen_k, h1] } qed

theorem gread_k: !e. gread e = kseq 0 e
proof intro; apply sq_ext >> { { unfold [gread_def, kseq_def, sq_len_of]; rewrite [elen_k] } | { intro; intro; unfold [gread_def, kseq_def]; simp [sq_at_of_if, elen_k, gat_k] } } qed

theorem gwrote_k: !e. gwrote e = kseq 1 e
proof intro; apply sq_ext >> { { unfold [gwrote_def, kseq_def, sq_len_of]; rewrite [wlen_k] } | { intro; intro; unfold [gwrote_def, kseq_def]; simp [sq_at_of_if, wlen_k, wat_k] } } qed

theorem sys_app_eq: !a b. sys_only (eapp a b) <=> sys_only a /\ sys_only b
proof apply elog_induct { intro; simp [eapp_def, sys_only_def] } { intro; simp [eapp_def, sys_only_def, h1]; auto } qed

theorem sys_nil: sys_only Enil
proof simp [sys_only_def] qed

theorem io_sys: !e. io_only e ==> sys_only e
proof
  apply elog_induct
  { intro; simp [sys_only_def] }
  { intro
    have a "io_only (Ev x0 x1 x2 x3)" { assumption }
    simp_at a [io_only_def]
    have s "sys_only x3" { apply h1; assumption }
    have n "~(x0 = 2)" { intro; have d "x0 = 0 \/ x0 = 1" { assumption }; cases d { arith } { arith } }
    simp [sys_only_def, s, n] }
qed

theorem io_none: !e. io_only e ==> !K. 2 <= K ==> kcount K e = 0 /\ klen K e = 0
proof
  apply elog_induct
  { intro; simp [kcount_eq, klen_eq] }
  { intro
    have a "io_only (Ev x0 x1 x2 x3)" { assumption }
    simp_at a [io_only_def]
    have ih "kcount K x3 = 0 /\ klen K x3 = 0" { apply h1 >> assumption }
    have n "~(x0 = K)" { intro; have d "x0 = 0 \/ x0 = 1" { assumption }; cases d { arith } { arith } }
    simp [kcount_eq, klen_eq, n, ih] }
qed

theorem kseq_one: !K n (b:num -> num). sq_len (kseq K (Ev K n b Enil)) = n /\ (!i. i < n ==> sq_at (kseq K (Ev K n b Enil)) i = b i)
proof
  intro; split
  { unfold [kseq_def, sq_len_of]; simp [klen_eq] }
  { intro; have d "DIFF i 0 = i" { note e diff_cancel "0" "i"; simp_at e []; assumption }; unfold [kseq_def]; simp [sq_at_of_if, klen_eq, kat_eq, h1, d] }
qed

theorem kcount_one: !K n (b:num -> num). kcount K (Ev K n b Enil) = 1 /\ klen K (Ev K n b Enil) = n
proof intro; simp [kcount_eq, klen_eq] qed

theorem k_other: !K k n (b:num -> num) e. ~(k = K) ==> kcount K (Ev k n b e) = kcount K e /\ klen K (Ev k n b e) = klen K e /\ (!i. kat K (Ev k n b e) i = kat K e i)
proof intro; simp [kcount_eq, klen_eq, kat_eq, h1] qed

define sys_any (t:elog) (t1:elog) = ?e. t1 = eapp e t /\ sys_only e;

define sview (e:elog) (d:num) = kseq d e;

define scount (e:elog) (d:num) = kcount d e;

primrec cut:
  (!d i. cut Enil d i = Enil) /\
  (!k n (b:num -> num) e d i. cut (Ev k n b e) d i =
    (if k = 16 * d + 5 then (if kcount (16 * d + 5) e = i then Ev k n b Enil else cut e d i)
     else (if kcount (16 * d + 5) e = i + 1 /\ kcount (16 * d + 6) (cut e d i) = 0 then Ev k n b (cut e d i) else cut e d i)));

primrec live:
  (!d. live Enil d = Enil) /\
  (!k n (b:num -> num) e d. live (Ev k n b e) d =
    (if kcount (16 * d + 5) e = 0 /\ kcount (16 * d + 6) e = 0 /\ ~(k = 16 * d + 5) then Ev k n b (live e d) else live e d));

define alive (e:elog) (d:num) (i:num) = (kcount (16 * d + 5) e = i + 1 /\ kcount (16 * d + 6) (cut e d i) = 0);

define zview (e:elog) (d:num) (i:num) (K:num) = kseq K (cut e d i);

define zcount (e:elog) (d:num) (i:num) (K:num) = kcount K (cut e d i);

define zheld (e:elog) (d:num) = (d + 4095 < WORD /\ eheld e d);

define contract_sys P (E:'a -> num -> seq -> num -> seq -> num -> (num -> seq) -> (num -> num) -> (num -> num -> num -> seq) -> (num -> num -> num -> num) -> elog -> elog -> bool) (t:elog) (Q:num -> 'a -> elog -> bool) =
  P /\ (!e w v. sys_only e /\ E w v (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) t e ==> Q v w (eapp e t));

theorem sys_app: !a b. sys_only a /\ sys_only b ==> sys_only (eapp a b)
proof intro; rewrite [sys_app_eq]; split >> assumption qed

theorem sys_put: !t k n (b:num -> num). ~(k = 2) ==> sys_any t (Ev k n b t)
proof
  intro; unfold [sys_any_def]; exists "Ev k n b Enil"; conjs
  { rewrite [eapp_def] }
  { simp [sys_only_def, h1] }
qed

theorem io_sys_of: !t t1. io_any t t1 ==> sys_any t t1
proof
  intro; unfold_at h1 [io_any_def]
  unfold [sys_any_def]; exists "e"; conjs >> { assumption | { apply io_sys; assumption } }
qed


theorem sys_refl: !t. sys_any t t
proof
  intro; unfold [sys_any_def]; exists "Enil"; conjs { rewrite [eapp_def] } { simp [sys_only_def] }
qed


theorem sys_back: !t0 e k m (c:num -> num). sys_any t0 (Ev k m c (eapp e t0)) ==> sys_any t0 (eapp e t0)
proof
  intro; unfold_at h1 [sys_any_def]
  have eq "Ev k m c (eapp e t0) = eapp e' t0" { assumption }
  have eq2 "eapp (Ev k m c e) t0 = eapp e' t0" { rewrite [eapp_def, eq] }
  have ee "Ev k m c e = e'" { apply eapp_cancel "Ev k m c e" "e'" "t0"; assumption }
  have io "sys_only e'" { assumption }
  have ee2 "e' = Ev k m c e" { rewrite [ee] }
  unfold_at io [ee2, sys_only_def]
  unfold [sys_any_def]; exists "e"; conjs >> { simp [] | assumption }
qed


theorem sys_back_any: !t0 e. (?k m (c:num -> num). sys_any t0 (Ev k m c (eapp e t0))) ==> sys_any t0 (eapp e t0)
proof intro; apply sys_back "t0" "e" "k" "m" "c"; assumption qed


theorem contract_sys_more: !P E t (Q:num -> 'a -> elog -> bool) Q1.
  (!v w e. sys_only e /\ Q v w (eapp e t) ==> Q1 v w (eapp e t)) ==> contract_sys P E t Q ==> contract_sys P E t Q1
proof
  intro; have c "contract_sys P E t (Q:num -> 'a -> elog -> bool)" { assumption }; unfold_at c [contract_sys_def]
  unfold [contract_sys_def]; split { assumption }
  intro; apply h1; conjs >> { assumption | { apply h4; conjs >> assumption } }
qed


theorem sys_ext: !w e t lg y. y = eapp w lg ==> sys_only w ==> lg = eapp e t ==> sys_only e ==> sys_any t y
proof
  intro
  have ye "y = eapp w lg" { assumption }
  have le "lg = eapp e t" { assumption }
  unfold [sys_any_def]
  exists "eapp w e"
  split { rewrite [ye, le, eapp_assoc] } { apply sys_app >> assumption }
qed


theorem sys_trans: !t lg y. sys_any t lg ==> sys_any lg y ==> sys_any t y
proof
  intro
  have a "sys_any t lg" { assumption }
  have b "sys_any lg y" { assumption }
  unfold_at a [sys_any_def]
  have le "lg = eapp e t" { assumption }
  have ie "sys_only e" { assumption }
  unfold_at b [sys_any_def]
  have ye "y = eapp e' lg" { assumption }
  have iw "sys_only e'" { assumption }
  apply sys_ext "e'" "e" "t" "lg" "y" >> assumption
qed


theorem exit_sys: !e lg t b y P. lg = eapp e t ==> sys_only e ==> (P ==> sys_any lg y) ==> espent b y /\ P ==> espent b y /\ sys_any t y
proof
  intro
  have le "lg = eapp e t" { assumption }
  have ie "sys_only e" { assumption }
  have k "sys_any lg y" { apply h3; assumption }
  split { assumption }
  apply sys_trans "t" "lg" "y" >> { assumption | { unfold [sys_any_def]; exists "e"; split >> assumption } }
qed


theorem exit_sys2: !e lg t b y P. lg = eapp e t ==> sys_only e ==> (P ==> sys_any lg y) ==> espent b y /\ P ==> sys_any t y
proof
  intro
  have k "espent b y /\ sys_any t y" { apply exit_sys "e" "lg" "t" "b" "y" "P" >> assumption }
  cases k; assumption
qed

theorem sys_any_refl: !t. sys_any t t
proof intro; apply sys_refl qed

theorem sys_any_back_any: !t0 e. (?k m (c:num -> num). sys_any t0 (Ev k m c (eapp e t0))) ==> sys_any t0 (eapp e t0)
proof intro; apply sys_back "t0" "e" "k" "m" "c"; assumption qed

theorem io_quiet12: !e. io_only e ==> kcount 12 e = 0 /\ klen 12 e = 0
proof
  intro; have a "!K. 2 <= K ==> kcount K e = 0 /\ klen K e = 0" { apply io_none; assumption }
  apply a; arith
qed

theorem ro_quiet12: !e. reads_only e ==> kcount 12 e = 0 /\ klen 12 e = 0
proof intro; apply io_quiet12; apply ro_io1; assumption qed

theorem ro_sys: !e. reads_only e ==> sys_only e
proof intro; apply io_sys; apply ro_io1; assumption qed

theorem rd_sys_of: !K N t t1. rd_ok K N t t1 ==> sys_any t t1
proof intro; apply io_sys_of; apply rd_any "K" "N"; assumption qed

theorem ok_sys_of: !K N t t1. io_ok K N t t1 ==> sys_any t t1
proof intro; apply io_sys_of; apply io_any_of "K" "N"; assumption qed

theorem klen_none: !K e. kcount K e = 0 ==> klen K e = 0
proof
  intro1
  apply elog_induct
  { intro; simp [klen_eq] }
  { intro; cases "x0 = K"
    { have a "kcount K (Ev x0 x1 x2 x3) = 0" { assumption }; have k "x0 = K" { assumption }; simp_at a [kcount_eq, k]; arith }
    { have a "kcount K (Ev x0 x1 x2 x3) = 0" { assumption }; have k "~(x0 = K)" { assumption }; simp_at a [kcount_eq, k]; have z "klen K x3 = 0" { apply h1; assumption }; simp [klen_eq, k, z] } }
qed

theorem klen_some: !K e. klen K e = 0 \/ 0 < kcount K e
proof
  intro
  cases "kcount K e = 0"
  { left; apply klen_none; assumption }
  { right; arith }
qed

theorem kcount_size: !K e. kcount K e <= esize e
proof
  intro1
  apply elog_induct
  { simp [kcount_eq, esize_def] }
  { intro; have ih "kcount K x3 <= esize x3" { assumption }
    cases "x0 = K"
    { have k "x0 = K" { assumption }; simp [kcount_eq, esize_def, k]; arith }
    { have k "~(x0 = K)" { assumption }; simp [kcount_eq, esize_def, k]; arith } }
qed

theorem count_size: !e. ecount e + wcount e <= esize e
proof
  apply elog_induct
  { simp [ecount_def, wcount_def, esize_def] }
  { intro; have ih "ecount x3 + wcount x3 <= esize x3" { assumption }
    cases "x0 = 0"
    { have k "x0 = 0" { assumption }; simp [ecount_def, wcount_def, esize_def, k]; arith }
    { have k "~(x0 = 0)" { assumption }
      cases "x0 = 1"
      { have k1 "x0 = 1" { assumption }; simp [ecount_def, wcount_def, esize_def, k1]; arith }
      { have k1 "~(x0 = 1)" { assumption }; simp [ecount_def, wcount_def, esize_def, k, k1]; arith } } }
qed

theorem io_quietk: !K e. io_only e /\ 2 <= K ==> kcount K e = 0 /\ klen K e = 0
proof
  intro; have a "!K. 2 <= K ==> kcount K e = 0 /\ klen K e = 0" { apply io_none; assumption }
  apply a; assumption
qed

theorem ro_quietk: !K e. reads_only e /\ 2 <= K ==> kcount K e = 0 /\ klen K e = 0
proof intro; apply io_quietk >> { { apply ro_io1; assumption } | assumption } qed

theorem cut_none: !d i e. kcount (16 * d + 5) e <= i ==> cut e d i = Enil
proof
  intro1; intro1
  apply elog_induct
  { intro; rewrite [cut_def] }
  { intro
    have a "kcount (16 * d + 5) (Ev x0 x1 x2 x3) <= i" { assumption }
    cases "x0 = 16 * d + 5"
    { have k "x0 = 16 * d + 5" { assumption }; simp_at a [kcount_eq, k]
      have n "~(kcount (16 * d + 5) x3 = i)" { arith }
      have z "cut x3 d i = Enil" { apply h1; arith }
      simp [cut_def, k, n, z] }
    { have k "~(x0 = 16 * d + 5)" { assumption }; simp_at a [kcount_eq, k]
      have n "~(kcount (16 * d + 5) x3 = i + 1)" { arith }
      have z "cut x3 d i = Enil" { apply h1; assumption }
      simp [cut_def, k, n, z] } }
qed

theorem cut_some: !d i e K. ~(kcount K (cut e d i) = 0) ==> i < kcount (16 * d + 5) e
proof
  intro
  cases "i < kcount (16 * d + 5) e"
  { assumption }
  { have z "cut e d i = Enil" { apply cut_none; arith }
    have y "kcount K (cut e d i) = 0" { simp [z, kcount_eq] }
    arith }
qed

theorem cut_new: !d b j a. cut (eapp a b) d (kcount (16 * d + 5) b + j) = cut a d j
proof
  intro1; intro1; intro1
  apply elog_induct
  { simp [eapp_def, cut_def]; apply cut_none; arith }
  { intro
    have e1 "(kcount (16 * d + 5) x3 + kcount (16 * d + 5) b = kcount (16 * d + 5) b + j) <=> (kcount (16 * d + 5) x3 = j)" { split { intro; arith } { intro; arith } }
    have e2 "(kcount (16 * d + 5) x3 + kcount (16 * d + 5) b = kcount (16 * d + 5) b + j + 1) <=> (kcount (16 * d + 5) x3 = j + 1)" { split { intro; arith } { intro; arith } }
    cases "x0 = 16 * d + 5"
    { have k "x0 = 16 * d + 5" { assumption }
      simp [eapp_def, cut_def, kcount_app, k, e1, h1] }
    { have k "~(x0 = 16 * d + 5)" { assumption }
      simp [eapp_def, cut_def, kcount_app, k, e2, h1] } }
qed

theorem kcount_ev0: !K k n (b:num -> num) e. kcount K (Ev k n b e) = 0 ==> ~(k = K) /\ kcount K e = 0
proof
  intro
  have a "kcount K (Ev k n b e) = 0" { assumption }
  cases "k = K"
  { have kk "k = K" { assumption }; simp_at a [kcount_eq, kk]; arith }
  { have kk "~(k = K)" { assumption }; simp_at a [kcount_eq, kk]; split >> assumption }
qed

theorem live_all: !d e. kcount (16 * d + 5) e = 0 /\ kcount (16 * d + 6) e = 0 ==> live e d = e
proof
  intro1
  apply elog_induct
  { intro; rewrite [live_def] }
  { intro
    have a "~(x0 = 16 * d + 5) /\ kcount (16 * d + 5) x3 = 0" { apply kcount_ev0 "16 * d + 5" "x0" "x1" "x2" "x3"; assumption }
    have a2 "~(x0 = 16 * d + 6) /\ kcount (16 * d + 6) x3 = 0" { apply kcount_ev0 "16 * d + 6" "x0" "x1" "x2" "x3"; assumption }
    cases a; cases a2
    have nk "~(x0 = 16 * d + 5)" { assumption }
    have z "kcount (16 * d + 5) x3 = 0" { assumption }
    have z2 "kcount (16 * d + 6) x3 = 0" { assumption }
    have ih "live x3 d = x3" { apply h1 >> assumption }
    simp [live_def, nk, z, z2, ih] }
qed

theorem live_quiet: !K d e. kcount K e = 0 ==> kcount K (live e d) = 0 /\ klen K (live e d) = 0
proof
  intro1; intro1
  have main "!e. kcount K e = 0 ==> kcount K (live e d) = 0"
  { apply elog_induct
    { intro; simp [live_def, kcount_eq] }
    { intro
      have a "~(x0 = K) /\ kcount K x3 = 0" { apply kcount_ev0 "K" "x0" "x1" "x2" "x3"; assumption }
      cases a
      have nk "~(x0 = K)" { assumption }
      have ih "kcount K (live x3 d) = 0" { apply h1; assumption }
      cases "kcount (16 * d + 5) x3 = 0 /\ kcount (16 * d + 6) x3 = 0 /\ ~(x0 = 16 * d + 5)"
      { have c "kcount (16 * d + 5) x3 = 0 /\ kcount (16 * d + 6) x3 = 0 /\ ~(x0 = 16 * d + 5)" { conjs >> assumption }; simp [live_def, c, kcount_eq, nk, ih] }
      { have c "~(kcount (16 * d + 5) x3 = 0 /\ kcount (16 * d + 6) x3 = 0 /\ ~(x0 = 16 * d + 5))" { assumption }; simp [live_def, c, ih] } } }
  intro
  have z "kcount K (live e d) = 0" { apply main; assumption }
  split { assumption } { apply klen_none; assumption }
qed

theorem live_close: !d e. kcount (16 * d + 5) e = 0 ==> kcount (16 * d + 6) (live e d) = (if kcount (16 * d + 6) e = 0 then 0 else 1)
proof
  intro1
  apply elog_induct
  { intro; simp [live_def, kcount_eq] }
  { intro
    have a "~(x0 = 16 * d + 5) /\ kcount (16 * d + 5) x3 = 0" { apply kcount_ev0 "16 * d + 5" "x0" "x1" "x2" "x3"; assumption }
    cases a
    have nk "~(x0 = 16 * d + 5)" { assumption }
    have z "kcount (16 * d + 5) x3 = 0" { assumption }
    have ih "kcount (16 * d + 6) (live x3 d) = (if kcount (16 * d + 6) x3 = 0 then 0 else 1)" { apply h1; assumption }
    cases "kcount (16 * d + 6) x3 = 0"
    { have c "kcount (16 * d + 6) x3 = 0" { assumption }
      have l0 "kcount (16 * d + 6) (live x3 d) = 0" { simp [ih, c] }
      cases "x0 = 16 * d + 6"
      { have kc "x0 = 16 * d + 6" { assumption }; simp [live_def, z, c, kcount_eq, kc, l0] }
      { have kc "~(x0 = 16 * d + 6)" { assumption }; simp [live_def, z, c, nk, kcount_eq, kc, l0] } }
    { have c "~(kcount (16 * d + 6) x3 = 0)" { assumption }
      have l1 "kcount (16 * d + 6) (live x3 d) = 1" { simp [ih, c] }
      have n1 "~(kcount (16 * d + 6) x3 + 1 = 0)" { arith }
      cases "x0 = 16 * d + 6"
      { have kc "x0 = 16 * d + 6" { assumption }; simp [live_def, c, kcount_eq, kc, n1, l1] }
      { have kc "~(x0 = 16 * d + 6)" { assumption }; simp [live_def, c, kcount_eq, kc, l1] } } }
qed

theorem cut_sealed: !d i b. ~(kcount (16 * d + 6) (cut b d i) = 0) ==> (!a. cut (eapp a b) d i = cut b d i)
proof
  intro1; intro1; intro1; intro1
  have s "~(kcount (16 * d + 6) (cut b d i) = 0)" { assumption }
  have lt "i < kcount (16 * d + 5) b" { apply cut_some "d" "i" "b" "16 * d + 6"; assumption }
  apply elog_induct
  { simp [eapp_def] }
  { intro
    cases "x0 = 16 * d + 5"
    { have k "x0 = 16 * d + 5" { assumption }
      have n "~(kcount (16 * d + 5) x3 + kcount (16 * d + 5) b = i)" { arith }
      simp [eapp_def, cut_def, kcount_app, k, n, h1] }
    { have k "~(x0 = 16 * d + 5)" { assumption }
      simp [eapp_def, cut_def, kcount_app, k, h1, s] } }
qed

theorem cut_keep: !d i b. ~(alive b d i) ==> (!a. kcount (16 * d + 5) a = 0 ==> cut (eapp a b) d i = cut b d i)
proof
  intro1; intro1; intro1; intro1
  have na "~(kcount (16 * d + 5) b = i + 1 /\ kcount (16 * d + 6) (cut b d i) = 0)" { have x "~(alive b d i)" { assumption }; unfold_at x [alive_def]; assumption }
  apply elog_induct
  { intro; simp [eapp_def] }
  { intro
    have a "~(x0 = 16 * d + 5) /\ kcount (16 * d + 5) x3 = 0" { apply kcount_ev0 "16 * d + 5" "x0" "x1" "x2" "x3"; assumption }
    cases a
    have nk "~(x0 = 16 * d + 5)" { assumption }
    have z "kcount (16 * d + 5) x3 = 0" { assumption }
    have ih "cut (eapp x3 b) d i = cut b d i" { apply h2; assumption }
    have e3 "(kcount (16 * d + 5) x3 + kcount (16 * d + 5) b = i + 1) <=> (kcount (16 * d + 5) b = i + 1)" { split { intro; arith } { intro; arith } }
    simp [eapp_def, cut_def, kcount_app, nk, e3, ih, na] }
qed

theorem cut_ext: !d i b. alive b d i ==> (!a. cut (eapp a b) d i = eapp (live a d) (cut b d i))
proof
  intro1; intro1; intro1; intro1
  have al "kcount (16 * d + 5) b = i + 1 /\ kcount (16 * d + 6) (cut b d i) = 0" { have x "alive b d i" { assumption }; unfold_at x [alive_def]; split >> assumption }
  cases al
  have o "kcount (16 * d + 5) b = i + 1" { assumption }
  have c0 "kcount (16 * d + 6) (cut b d i) = 0" { assumption }
  apply elog_induct
  { simp [eapp_def, live_def] }
  { intro
    cases "x0 = 16 * d + 5"
    { have k "x0 = 16 * d + 5" { assumption }
      have n "~(kcount (16 * d + 5) x3 + kcount (16 * d + 5) b = i)" { arith }
      have ih "cut (eapp x3 b) d i = eapp (live x3 d) (cut b d i)" { assumption }
      only [k, n, ih]
      simp [eapp_def, cut_def, live_def, kcount_app, k, n, ih] }
    { have nk "~(x0 = 16 * d + 5)" { assumption }
      have ih "cut (eapp x3 b) d i = eapp (live x3 d) (cut b d i)" { assumption }
      have eA "(kcount (16 * d + 5) x3 + kcount (16 * d + 5) b = i + 1) <=> (kcount (16 * d + 5) x3 = 0)" { split { intro; arith } { intro; arith } }
      have eB "(kcount (16 * d + 6) (live x3 d) + kcount (16 * d + 6) (cut b d i) = 0) <=> (kcount (16 * d + 6) (live x3 d) = 0)" { split { intro; arith } { intro; arith } }
      only [nk, ih, eA, eB]
      simp [eapp_def, cut_def, live_def, kcount_app, nk, ih, eA, eB]
      cases "kcount (16 * d + 5) x3 = 0"
      { have z "kcount (16 * d + 5) x3 = 0" { assumption }
        have lc "kcount (16 * d + 6) (live x3 d) = (if kcount (16 * d + 6) x3 = 0 then 0 else 1)" { apply live_close; assumption }
        cases "kcount (16 * d + 6) x3 = 0"
        { have cz "kcount (16 * d + 6) x3 = 0" { assumption }
          have l0 "kcount (16 * d + 6) (live x3 d) = 0" { simp [lc, cz] }
          simp [z, cz, l0, eapp_def] }
        { have cz "~(kcount (16 * d + 6) x3 = 0)" { assumption }
          have l1 "~(kcount (16 * d + 6) (live x3 d) = 0)" { simp [lc, cz] }
          simp [z, cz, l1] } }
      { have z "~(kcount (16 * d + 5) x3 = 0)" { assumption }
        simp [z] } } }
qed

theorem cut_step: !d i b a. kcount (16 * d + 5) a = 0 ==> cut (eapp a b) d i = (if alive b d i then eapp (live a d) (cut b d i) else cut b d i)
proof
  intro
  cases "alive b d i"
  { have al "alive b d i" { assumption }
    have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
    simp [al, x] }
  { have al "~(alive b d i)" { assumption }
    have x "!a. kcount (16 * d + 5) a = 0 ==> cut (eapp a b) d i = cut b d i" { apply cut_keep; assumption }
    have y "cut (eapp a b) d i = cut b d i" { apply x; assumption }
    simp [al, y] }
qed

theorem alive_new: !d b j a. alive (eapp a b) d (kcount (16 * d + 5) b + j) <=> alive a d j
proof
  intro
  have e "(kcount (16 * d + 5) a + kcount (16 * d + 5) b = kcount (16 * d + 5) b + j + 1) <=> (kcount (16 * d + 5) a = j + 1)" { split { intro; arith } { intro; arith } }
  simp [alive_def, cut_new, kcount_app, e]
qed

theorem alive_keep: !d i b a. kcount (16 * d + 5) a = 0 /\ kcount (16 * d + 6) a = 0 ==> (alive (eapp a b) d i <=> alive b d i)
proof
  intro
  have z "kcount (16 * d + 5) a = 0" { assumption }
  have z2 "kcount (16 * d + 6) a = 0" { assumption }
  have st "cut (eapp a b) d i = (if alive b d i then eapp (live a d) (cut b d i) else cut b d i)" { apply cut_step; assumption }
  have la "live a d = a" { apply live_all >> assumption }
  cases "alive b d i"
  { have al "alive b d i" { assumption }
    have al2 "kcount (16 * d + 5) b = i + 1 /\ kcount (16 * d + 6) (cut b d i) = 0" { have x "alive b d i" { assumption }; unfold_at x [alive_def]; split >> assumption }
    cases al2
    have y "cut (eapp a b) d i = eapp a (cut b d i)" { simp [st, al, la] }
    simp [al]
    unfold [alive_def]; rewrite [y, kcount_app]; split >> arith }
  { have al "~(alive b d i)" { assumption }
    have y "cut (eapp a b) d i = cut b d i" { simp [st, al] }
    have na "~(kcount (16 * d + 5) b = i + 1 /\ kcount (16 * d + 6) (cut b d i) = 0)" { have x "~(alive b d i)" { assumption }; unfold_at x [alive_def]; assumption }
    have e3 "(kcount (16 * d + 5) a + kcount (16 * d + 5) b = i + 1) <=> (kcount (16 * d + 5) b = i + 1)" { split { intro; arith } { intro; arith } }
    simp [al]
    unfold [alive_def]; simp [y, kcount_app, e3, na] }
qed

theorem alive_shut: !d i b a. kcount (16 * d + 5) a = 0 /\ ~(kcount (16 * d + 6) a = 0) ==> ~(alive (eapp a b) d i)
proof
  intro
  have z "kcount (16 * d + 5) a = 0" { assumption }
  have z2 "~(kcount (16 * d + 6) a = 0)" { assumption }
  have x "kcount (16 * d + 5) (eapp a b) = i + 1 /\ kcount (16 * d + 6) (cut (eapp a b) d i) = 0" { have w "alive (eapp a b) d i" { assumption }; unfold_at w [alive_def]; split >> assumption }
  cases x
  have xo "kcount (16 * d + 5) (eapp a b) = i + 1" { assumption }
  have xc "kcount (16 * d + 6) (cut (eapp a b) d i) = 0" { assumption }
  have st "cut (eapp a b) d i = (if alive b d i then eapp (live a d) (cut b d i) else cut b d i)" { apply cut_step; assumption }
  have lc "kcount (16 * d + 6) (live a d) = (if kcount (16 * d + 6) a = 0 then 0 else 1)" { apply live_close; assumption }
  have l1 "kcount (16 * d + 6) (live a d) = 1" { simp [lc, z2] }
  cases "alive b d i"
  { have al "alive b d i" { assumption }
    have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { simp [st, al] }
    have c2 "kcount (16 * d + 6) (cut (eapp a b) d i) = kcount (16 * d + 6) (live a d) + kcount (16 * d + 6) (cut b d i)" { rewrite [y, kcount_app] }
    arith }
  { have al "~(alive b d i)" { assumption }
    have y "cut (eapp a b) d i = cut b d i" { simp [st, al] }
    have o2 "kcount (16 * d + 5) (eapp a b) = kcount (16 * d + 5) a + kcount (16 * d + 5) b" { rewrite [kcount_app] }
    have ob "kcount (16 * d + 5) b = i + 1" { arith }
    have c3 "kcount (16 * d + 6) (cut (eapp a b) d i) = kcount (16 * d + 6) (cut b d i)" { rewrite [y] }
    have cb "kcount (16 * d + 6) (cut b d i) = 0" { arith }
    apply al
    unfold [alive_def]; split >> assumption }
qed

theorem cut_quiet: !K d i e. kcount K e = 0 ==> kcount K (cut e d i) = 0 /\ klen K (cut e d i) = 0
proof
  intro1; intro1; intro1
  have main "!e. kcount K e = 0 ==> kcount K (cut e d i) = 0"
  { apply elog_induct
    { intro; simp [cut_def, kcount_eq] }
    { intro
      have a "~(x0 = K) /\ kcount K x3 = 0" { apply kcount_ev0 "K" "x0" "x1" "x2" "x3"; assumption }
      cases a
      have nk "~(x0 = K)" { assumption }
      have ih "kcount K (cut x3 d i) = 0" { apply h1; assumption }
      cases "x0 = 16 * d + 5"
      { have k "x0 = 16 * d + 5" { assumption }
        have k2 "~(16 * d + 5 = K)" { intro; arith }
        cases "kcount (16 * d + 5) x3 = i"
        { have c "kcount (16 * d + 5) x3 = i" { assumption }; only [k, k2, c]; simp [cut_def, k, c, kcount_eq, k2] }
        { have c "~(kcount (16 * d + 5) x3 = i)" { assumption }; only [k, c, ih]; simp [cut_def, k, c, ih] } }
      { have k "~(x0 = 16 * d + 5)" { assumption }
        cases "kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0"
        { have c "kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0" { conjs >> assumption }; only [k, nk, c, ih]; simp [cut_def, k, c, kcount_eq, nk, ih] }
        { have c "~(kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0)" { assumption }; only [k, c, ih]; simp [cut_def, k, c, ih] } } } }
  intro
  have z "kcount K (cut e d i) = 0" { apply main; assumption }
  split { assumption } { apply klen_none; assumption }
qed

theorem cut_opens: !d i e. kcount (16 * d + 5) (cut e d i) = (if i < kcount (16 * d + 5) e then 1 else 0)
proof
  intro1; intro1
  apply elog_induct
  { simp [cut_def, kcount_eq] }
  { intro
    have ih "kcount (16 * d + 5) (cut x3 d i) = (if i < kcount (16 * d + 5) x3 then 1 else 0)" { assumption }
    cases "x0 = 16 * d + 5"
    { have k "x0 = 16 * d + 5" { assumption }
      cases "kcount (16 * d + 5) x3 = i"
      { have c "kcount (16 * d + 5) x3 = i" { assumption }
        have lt "i < kcount (16 * d + 5) x3 + 1" { arith }
        only [k, c, lt]
        have lt2 "i < i + 1" { arith }
        simp [cut_def, k, c, kcount_eq, lt2] }
      { have c "~(kcount (16 * d + 5) x3 = i)" { assumption }
        have e "(i < kcount (16 * d + 5) x3 + 1) <=> (i < kcount (16 * d + 5) x3)" { split { intro; arith } { intro; arith } }
        only [k, c, e, ih]
        simp [cut_def, k, c, kcount_eq, e, ih] } }
    { have k "~(x0 = 16 * d + 5)" { assumption }
      cases "kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0"
      { have c "kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0" { conjs >> assumption }
        have ih2 "kcount (16 * d + 5) (cut x3 d i) = (if i < kcount (16 * d + 5) x3 then 1 else 0)" { assumption }
        have v "kcount (16 * d + 5) (cut (Ev x0 x1 x2 x3) d i) = kcount (16 * d + 5) (cut x3 d i)" { only [k, c]; simp [cut_def, k, c, kcount_eq] }
        have w "kcount (16 * d + 5) (Ev x0 x1 x2 x3) = kcount (16 * d + 5) x3" { only [k]; simp [kcount_eq, k] }
        only [v, w, ih2]
        rewrite [v, w]; assumption }
      { have c "~(kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0)" { assumption }
        only [k, c, ih]; simp [cut_def, k, c, kcount_eq, ih] } } }
qed

theorem cut_first: !d n (b:num -> num). cut (Ev (16 * d + 5) n b Enil) d 0 = Ev (16 * d + 5) n b Enil
proof intro; simp [cut_def, kcount_eq] qed

theorem cut_nil: !d i. cut Enil d i = Enil
proof intro; rewrite [cut_def] qed

theorem live_nil: !d. live Enil d = Enil
proof intro; rewrite [live_def] qed

theorem sealed_keep: !d i b a. ~(kcount (16 * d + 6) (cut b d i) = 0) ==> ~(kcount (16 * d + 6) (cut (eapp a b) d i) = 0) /\ ~(alive (eapp a b) d i) /\ cut (eapp a b) d i = cut b d i
proof
  intro
  have s "~(kcount (16 * d + 6) (cut b d i) = 0)" { assumption }
  have x "!a. cut (eapp a b) d i = cut b d i" { apply cut_sealed; assumption }
  have y "cut (eapp a b) d i = cut b d i" { apply x }
  conjs
  { rewrite [y]; assumption }
  { unfold [alive_def]; rewrite [y]; intro; arith }
  { assumption }
qed

theorem shut_sealed: !d i b a. alive b d i /\ kcount (16 * d + 5) a = 0 /\ ~(kcount (16 * d + 6) a = 0) ==> ~(kcount (16 * d + 6) (cut (eapp a b) d i) = 0)
proof
  intro
  have al "alive b d i" { assumption }
  have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
  have lc "kcount (16 * d + 6) (live a d) = (if kcount (16 * d + 6) a = 0 then 0 else 1)" { apply live_close; assumption }
  have z2 "~(kcount (16 * d + 6) a = 0)" { assumption }
  have l1 "kcount (16 * d + 6) (live a d) = 1" { simp [lc, z2] }
  have c2 "kcount (16 * d + 6) (cut (eapp a b) d i) = kcount (16 * d + 6) (live a d) + kcount (16 * d + 6) (cut b d i)" { rewrite [x, kcount_app] }
  arith
qed

theorem last_alive: !d e. kcount (16 * d + 6) e = 0 /\ ~(kcount (16 * d + 5) (cut e d (DIFF (kcount (16 * d + 5) e) 1)) = 0) ==> alive e d (DIFF (kcount (16 * d + 5) e) 1)
proof
  intro
  have lt "DIFF (kcount (16 * d + 5) e) 1 < kcount (16 * d + 5) e" { apply cut_some "d" "DIFF (kcount (16 * d + 5) e) 1" "e" "16 * d + 5"; assumption }
  have q "kcount (16 * d + 6) (cut e d (DIFF (kcount (16 * d + 5) e) 1)) = 0 /\ klen (16 * d + 6) (cut e d (DIFF (kcount (16 * d + 5) e) 1)) = 0" { apply cut_quiet; assumption }
  cases q
  unfold [alive_def]; split { { arith | { diffs; arith } } } { assumption }
qed

theorem last_dead: !d e. kcount (16 * d + 5) (cut e d (DIFF (kcount (16 * d + 5) e) 1)) = 0 ==> ~(alive e d (DIFF (kcount (16 * d + 5) e) 1))
proof
  intro
  have x "kcount (16 * d + 5) e = DIFF (kcount (16 * d + 5) e) 1 + 1" { have w "alive e d (DIFF (kcount (16 * d + 5) e) 1)" { assumption }; unfold_at w [alive_def]; assumption }
  have co "kcount (16 * d + 5) (cut e d (DIFF (kcount (16 * d + 5) e) 1)) = (if DIFF (kcount (16 * d + 5) e) 1 < kcount (16 * d + 5) e then 1 else 0)" { apply cut_opens }
  have lt "DIFF (kcount (16 * d + 5) e) 1 < kcount (16 * d + 5) e" { arith }
  have one "kcount (16 * d + 5) (cut e d (DIFF (kcount (16 * d + 5) e) 1)) = 1" { simp [co, lt] }
  arith
qed

theorem cut_last_one: !d n (b:num -> num). cut (Ev (16 * d + 5) n b Enil) d (DIFF (kcount (16 * d + 5) (Ev (16 * d + 5) n b Enil)) 1) = Ev (16 * d + 5) n b Enil
proof
  intro
  have c "kcount (16 * d + 5) (Ev (16 * d + 5) n b Enil) = 1" { simp [kcount_eq] }
  have dd "DIFF 1 1 = 0" { { arith | { diffs; arith } } }
  rewrite [c, dd]; apply cut_first
qed

theorem cut_diff_one: !d n (b:num -> num). cut (Ev (16 * d + 5) n b Enil) d (DIFF 1 1) = Ev (16 * d + 5) n b Enil
proof
  intro
  have dd "DIFF 1 1 = 0" { { arith | { diffs; arith } } }
  rewrite [dd]; apply cut_first
qed

theorem live_one: !d e. kcount (16 * d + 5) e = 0 /\ kcount (16 * d + 6) e <= 1 ==> kcount (16 * d + 6) (live e d) = kcount (16 * d + 6) e /\ klen (16 * d + 6) (live e d) = klen (16 * d + 6) e /\ (!i. kat (16 * d + 6) (live e d) i = kat (16 * d + 6) e i)
proof
  intro1
  apply elog_induct
  { intro; simp [live_def] }
  { intro
    have a "~(x0 = 16 * d + 5) /\ kcount (16 * d + 5) x3 = 0" { apply kcount_ev0 "16 * d + 5" "x0" "x1" "x2" "x3"; assumption }
    cases a
    have nk "~(x0 = 16 * d + 5)" { assumption }
    have z "kcount (16 * d + 5) x3 = 0" { assumption }
    have a2 "kcount (16 * d + 6) (Ev x0 x1 x2 x3) <= 1" { assumption }
    cases "kcount (16 * d + 6) x3 = 0"
    { have cz "kcount (16 * d + 6) x3 = 0" { assumption }
      have la "live x3 d = x3" { apply live_all >> assumption }
      only [nk, z, cz, la]
      simp [live_def, nk, z, cz, la] }
    { have cz "~(kcount (16 * d + 6) x3 = 0)" { assumption }
      cases "x0 = 16 * d + 6"
      { have kc "x0 = 16 * d + 6" { assumption }; simp_at a2 [kcount_eq, kc]; arith }
      { have kc "~(x0 = 16 * d + 6)" { assumption }
        simp_at a2 [kcount_eq, kc]
        have ih "kcount (16 * d + 6) (live x3 d) = kcount (16 * d + 6) x3 /\ klen (16 * d + 6) (live x3 d) = klen (16 * d + 6) x3 /\ (!i. kat (16 * d + 6) (live x3 d) i = kat (16 * d + 6) x3 i)" { apply h1 >> { assumption | arith } }
        cases ih
        simp [live_def, cz, kcount_eq, klen_eq, kat_eq, kc] } } }
qed

theorem cut_quiet_step: !K d i b a. kcount (16 * d + 5) a = 0 /\ kcount K a = 0 ==> kcount K (cut (eapp a b) d i) = kcount K (cut b d i) /\ klen K (cut (eapp a b) d i) = klen K (cut b d i) /\ kseq K (cut (eapp a b) d i) = kseq K (cut b d i)
proof
  intro
  have st "cut (eapp a b) d i = (if alive b d i then eapp (live a d) (cut b d i) else cut b d i)" { apply cut_step; assumption }
  have q "kcount K (live a d) = 0 /\ klen K (live a d) = 0" { apply live_quiet; assumption }
  cases q
  have q1 "kcount K (live a d) = 0" { assumption }
  have q2 "klen K (live a d) = 0" { assumption }
  cases "alive b d i"
  { have al "alive b d i" { assumption }
    have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { simp [st, al] }
    have ks "kseq K (eapp (live a d) (cut b d i)) = kseq K (cut b d i)" { apply kseq_quiet; arith }
    rewrite [y, kcount_app, klen_app, ks, q1, q2]; conjs >> { arith | { simp [] } } }
  { have al "~(alive b d i)" { assumption }
    have y "cut (eapp a b) d i = cut b d i" { simp [st, al] }
    rewrite [y]; conjs >> { arith | { simp [] } } }
qed

theorem dead_keep: !d i b a. ~(alive b d i) /\ kcount (16 * d + 5) a = 0 ==> ~(alive (eapp a b) d i) /\ cut (eapp a b) d i = cut b d i
proof
  intro
  have al "~(alive b d i)" { assumption }
  have z "kcount (16 * d + 5) a = 0" { assumption }
  have x "!a. kcount (16 * d + 5) a = 0 ==> cut (eapp a b) d i = cut b d i" { apply cut_keep; assumption }
  have y "cut (eapp a b) d i = cut b d i" { apply x; assumption }
  have na "~(kcount (16 * d + 5) b = i + 1 /\ kcount (16 * d + 6) (cut b d i) = 0)" { have w "~(alive b d i)" { assumption }; unfold_at w [alive_def]; assumption }
  have e3 "(kcount (16 * d + 5) a + kcount (16 * d + 5) b = i + 1) <=> (kcount (16 * d + 5) b = i + 1)" { split { intro; arith } { intro; arith } }
  split
  { unfold [alive_def]; simp [y, kcount_app, e3, na] }
  { assumption }
qed

theorem alive_kept: !d i b a. alive b d i /\ kcount (16 * d + 5) a = 0 /\ kcount (16 * d + 6) a = 0 ==> alive (eapp a b) d i
proof
  intro
  have k "alive (eapp a b) d i <=> alive b d i" { apply alive_keep >> assumption }
  rewrite [k]; assumption
qed

theorem alive_at: !d a b. kcount (16 * d + 6) a = 0 /\ ~(kcount (16 * d + 5) (cut a d (DIFF (kcount (16 * d + 5) a) 1)) = 0) ==> alive (eapp a b) d (kcount (16 * d + 5) b + DIFF (kcount (16 * d + 5) a) 1)
proof
  intro
  have x "alive a d (DIFF (kcount (16 * d + 5) a) 1)" { apply last_alive >> assumption }
  rewrite [alive_new]; assumption
qed

theorem dead_at: !d a b. kcount (16 * d + 5) (cut a d (DIFF (kcount (16 * d + 5) a) 1)) = 0 ==> ~(alive (eapp a b) d (kcount (16 * d + 5) b + DIFF (kcount (16 * d + 5) a) 1))
proof
  intro1; intro1; intro1; intro1
  have x "~(alive a d (DIFF (kcount (16 * d + 5) a) 1))" { apply last_dead; assumption }
  rewrite [alive_new]; assumption
qed

theorem live_shut3: !d e. kcount (16 * d + 5) e = 0 /\ kcount (16 * d + 6) e <= 1 ==> kcount (16 * d + 6) (live e d) = kcount (16 * d + 6) e /\ klen (16 * d + 6) (live e d) = klen (16 * d + 6) e /\ kseq (16 * d + 6) (live e d) = kseq (16 * d + 6) e
proof
  intro
  have x "kcount (16 * d + 6) (live e d) = kcount (16 * d + 6) e /\ klen (16 * d + 6) (live e d) = klen (16 * d + 6) e /\ (!i. kat (16 * d + 6) (live e d) i = kat (16 * d + 6) e i)" { apply live_one >> assumption }
  cases x
  have l "klen (16 * d + 6) (live e d) = klen (16 * d + 6) e" { assumption }
  have pt "!i. kat (16 * d + 6) (live e d) i = kat (16 * d + 6) e i" { assumption }
  conjs
  { assumption }
  { assumption }
  { unfold [kseq_def]; rewrite [l]; apply sq_of_cong; intro; apply pt }
qed

theorem live_no_open: !d e. kcount (16 * d + 5) (live e d) = 0 /\ klen (16 * d + 5) (live e d) = 0
proof
  intro1
  have main "!e. kcount (16 * d + 5) (live e d) = 0"
  { apply elog_induct
    { simp [live_def, kcount_eq] }
    { intro
      have ih "kcount (16 * d + 5) (live x3 d) = 0" { assumption }
      cases "kcount (16 * d + 5) x3 = 0 /\ kcount (16 * d + 6) x3 = 0 /\ ~(x0 = 16 * d + 5)"
      { have nk "~(x0 = 16 * d + 5)" { assumption }
        have c "kcount (16 * d + 5) x3 = 0 /\ kcount (16 * d + 6) x3 = 0 /\ ~(x0 = 16 * d + 5)" { conjs >> assumption }
        only [c, nk, ih]; simp [live_def, c, kcount_eq, nk, ih] }
      { have c "~(kcount (16 * d + 5) x3 = 0 /\ kcount (16 * d + 6) x3 = 0 /\ ~(x0 = 16 * d + 5))" { assumption }
        only [c, ih]; simp [live_def, c, ih] } } }
  intro
  have z "kcount (16 * d + 5) (live e d) = 0" { apply main }
  split { assumption } { apply klen_none; assumption }
qed

theorem cut_live_step: !K d i b a. alive b d i /\ kcount K a = 0 ==> kcount K (cut (eapp a b) d i) = kcount K (cut b d i) /\ klen K (cut (eapp a b) d i) = klen K (cut b d i) /\ kseq K (cut (eapp a b) d i) = kseq K (cut b d i)
proof
  intro
  have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
  have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply x }
  have q "kcount K (live a d) = 0 /\ klen K (live a d) = 0" { apply live_quiet; assumption }
  cases q
  have q1 "kcount K (live a d) = 0" { assumption }
  have q2 "klen K (live a d) = 0" { assumption }
  have ks "kseq K (eapp (live a d) (cut b d i)) = kseq K (cut b d i)" { apply kseq_quiet; arith }
  rewrite [y, kcount_app, klen_app, ks, q1, q2]; conjs >> { arith | { simp [] } }
qed

theorem cut_live_open: !d i b a. alive b d i ==> kcount (16 * d + 5) (cut (eapp a b) d i) = kcount (16 * d + 5) (cut b d i) /\ klen (16 * d + 5) (cut (eapp a b) d i) = klen (16 * d + 5) (cut b d i) /\ kseq (16 * d + 5) (cut (eapp a b) d i) = kseq (16 * d + 5) (cut b d i)
proof
  intro
  have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
  have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply x }
  have q "kcount (16 * d + 5) (live a d) = 0 /\ klen (16 * d + 5) (live a d) = 0" { apply live_no_open }
  cases q
  have q1 "kcount (16 * d + 5) (live a d) = 0" { assumption }
  have q2 "klen (16 * d + 5) (live a d) = 0" { assumption }
  have ks "kseq (16 * d + 5) (eapp (live a d) (cut b d i)) = kseq (16 * d + 5) (cut b d i)" { apply kseq_quiet; arith }
  rewrite [y, kcount_app, klen_app, ks, q1, q2]; conjs >> { arith | { simp [] } }
qed

theorem kseq_tail: !K a b. klen K b = 0 ==> kseq K (eapp a b) = kseq K a
proof
  intro
  have e "sq_len (kseq K (eapp a b)) = klen K a + klen K b" { rewrite [kseq_len, klen_app] }
  have e2 "sq_len (kseq K a) = klen K a" { rewrite [kseq_len] }
  apply sq_ext >> { arith | { intro
    have sp "sq_at (kseq K (eapp a b)) i = (if i < klen K b then sq_at (kseq K b) i else sq_at (kseq K a) (DIFF i (klen K b)))" { apply kseq_split }
    have z "klen K b = 0" { assumption }
    have n "~(i < 0)" { arith }
    rewrite [sp, z, diff_none]; simp [n] } }
qed

theorem cut_live_only: !K d i b a. alive b d i /\ kcount (16 * d + 5) a = 0 /\ kcount (16 * d + 6) a = 0 /\ kcount K (cut b d i) = 0 ==> kcount K (cut (eapp a b) d i) = kcount K a /\ klen K (cut (eapp a b) d i) = klen K a /\ kseq K (cut (eapp a b) d i) = kseq K a
proof
  intro
  have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
  have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply x }
  have la "live a d = a" { apply live_all >> assumption }
  have z "kcount K (cut b d i) = 0" { assumption }
  have zl "klen K (cut b d i) = 0" { apply klen_none; assumption }
  have kt "kseq K (eapp a (cut b d i)) = kseq K a" { apply kseq_tail; assumption }
  rewrite [y, la, kcount_app, klen_app, kt, z, zl]; conjs >> { arith | { simp [] } }
qed

theorem cut_live_shut: !d i b a. alive b d i /\ kcount (16 * d + 5) a = 0 /\ kcount (16 * d + 6) a <= 1 ==> kcount (16 * d + 6) (cut (eapp a b) d i) = kcount (16 * d + 6) a /\ klen (16 * d + 6) (cut (eapp a b) d i) = klen (16 * d + 6) a /\ kseq (16 * d + 6) (cut (eapp a b) d i) = kseq (16 * d + 6) a
proof
  intro
  have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
  have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply x }
  have z "kcount (16 * d + 6) (cut b d i) = 0" { have w "alive b d i" { assumption }; unfold_at w [alive_def]; assumption }
  have zl "klen (16 * d + 6) (cut b d i) = 0" { apply klen_none; assumption }
  have ls "kcount (16 * d + 6) (live a d) = kcount (16 * d + 6) a /\ klen (16 * d + 6) (live a d) = klen (16 * d + 6) a /\ kseq (16 * d + 6) (live a d) = kseq (16 * d + 6) a" { apply live_shut3 >> assumption }
  cases ls
  have l1 "kcount (16 * d + 6) (live a d) = kcount (16 * d + 6) a" { assumption }
  have l2 "klen (16 * d + 6) (live a d) = klen (16 * d + 6) a" { assumption }
  have l3 "kseq (16 * d + 6) (live a d) = kseq (16 * d + 6) a" { assumption }
  have kt "kseq (16 * d + 6) (eapp (live a d) (cut b d i)) = kseq (16 * d + 6) (live a d)" { apply kseq_tail; assumption }
  rewrite [y, kcount_app, klen_app, kt, l1, l2, l3, z, zl]; conjs >> { arith | { simp [] } }
qed

theorem eheld_app: !d b. !a. eheld a d ==> eheld (eapp a b) d
proof
  intro1; intro1
  apply elog_induct
  { intro; unfold_at h1 [eheld_def]; absurd }
  { intro; unfold_at h2 [eheld_def]; rewrite [eapp_def, eheld_def]
    cases h2
    { left; assumption }
    { right; split { assumption } { apply h1; assumption } } }
qed

theorem alive_held: !d. !e. !i. alive e d i ==> eheld e d
proof
  intro1
  apply elog_induct
  { intro; unfold_at h1 [alive_def, kcount_eq]; contradiction; arith }
  { intro
    have al "alive (Ev x0 x1 x2 x3) d i" { assumption }
    unfold_at al [alive_def, cut_def, kcount_eq]
    rewrite [eheld_def]
    cases "x0 = 16 * d + 5"
    { left; assumption }
    { right
      have ne "~(x0 = 16 * d + 5)" { assumption }
      have c1 "kcount (16 * d + 5) x3 + (if x0 = 16 * d + 5 then 1 else 0) = i + 1" { assumption }
      have c2 "kcount (16 * d + 5) x3 = i + 1" { have x "(if x0 = 16 * d + 5 then 1 else 0) = 0" { simp [ne] }; arith }
      have c3 "kcount (16 * d + 6) (if x0 = 16 * d + 5 then (if kcount (16 * d + 5) x3 = i then Ev x0 x1 x2 Enil else cut x3 d i) else (if kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0 then Ev x0 x1 x2 (cut x3 d i) else cut x3 d i)) = 0" { assumption }
      cases "kcount (16 * d + 6) (cut x3 d i) = 0"
      { have z "kcount (16 * d + 6) (cut x3 d i) = 0" { assumption }
        have c4 "kcount (16 * d + 6) (Ev x0 x1 x2 (cut x3 d i)) = 0" { have q "(if x0 = 16 * d + 5 then (if kcount (16 * d + 5) x3 = i then Ev x0 x1 x2 Enil else cut x3 d i) else (if kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0 then Ev x0 x1 x2 (cut x3 d i) else cut x3 d i)) = Ev x0 x1 x2 (cut x3 d i)" { simp [ne, c2, z] }; have y "kcount (16 * d + 6) (if x0 = 16 * d + 5 then (if kcount (16 * d + 5) x3 = i then Ev x0 x1 x2 Enil else cut x3 d i) else (if kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0 then Ev x0 x1 x2 (cut x3 d i) else cut x3 d i)) = 0" { assumption }; unfold_at y [q]; assumption }
        have c5 "~(x0 = 16 * d + 6) /\ kcount (16 * d + 6) (cut x3 d i) = 0" { apply kcount_ev0 "16 * d + 6" "x0" "x1" "x2" "cut x3 d i"; assumption }
        cases c5
        split { assumption } { apply h1 "i"; unfold [alive_def]; split >> assumption } }
      { have nz "~(kcount (16 * d + 6) (cut x3 d i) = 0)" { assumption }
        have q "(if x0 = 16 * d + 5 then (if kcount (16 * d + 5) x3 = i then Ev x0 x1 x2 Enil else cut x3 d i) else (if kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0 then Ev x0 x1 x2 (cut x3 d i) else cut x3 d i)) = cut x3 d i" { simp [ne, c2, nz] }
        have y "kcount (16 * d + 6) (if x0 = 16 * d + 5 then (if kcount (16 * d + 5) x3 = i then Ev x0 x1 x2 Enil else cut x3 d i) else (if kcount (16 * d + 5) x3 = i + 1 /\ kcount (16 * d + 6) (cut x3 d i) = 0 then Ev x0 x1 x2 (cut x3 d i) else cut x3 d i)) = 0" { assumption }
        unfold_at y [q]; { absurd | { contradiction; assumption } } } } }
qed

theorem zheld_local: !d i a b. alive a d i /\ d + 4095 < WORD ==> zheld (eapp a b) d
proof
  intro; unfold [zheld_def]; split { assumption } { apply eheld_app; apply alive_held "d" "a" "i"; assumption }
qed

theorem held_differs: !e a b. zheld e a /\ ~zheld e b ==> ~(b = a)
proof
  intro; intro; have x "zheld e b" { rewrite [h3]; assumption }; absurd
qed

theorem held_apart: !a d i b L x. alive a d i /\ d + 4095 < WORD /\ L = eapp a b /\ ~zheld L x ==> ~(x = d)
proof
  intro; intro
  have z "zheld (eapp a b) d" { apply zheld_local "d" "i" "a" "b" >> assumption }
  have le "L = eapp a b" { assumption }
  have xd "x = d" { assumption }
  have y "~zheld L x" { assumption }
  unfold_at y [le, xd]
  absurd
qed

primrec kpre_r:
  (!K J. kpre_r Enil K J = 0) /\
  (!k n (b:num -> num) e K J. kpre_r (Ev k n b e) K J = (if k = J then klen K e else kpre_r e K J));

define kpre K J (e:elog) = kpre_r e K J;

theorem kpre_eq: (!K J. kpre K J Enil = 0) /\ (!K J k n (b:num -> num) e. kpre K J (Ev k n b e) = (if k = J then klen K e else kpre K J e))
proof split >> { intro; unfold [kpre_def]; rewrite [kpre_r_def] } qed

theorem kpre_none: !K J e. kcount J e = 0 ==> kpre K J e = 0
proof
  intro1; intro1
  apply elog_induct { intro; rewrite [kpre_eq] } { intro
    have c "kcount J x3 + (if x0 = J then 1 else 0) = 0" { have a "kcount J (Ev x0 x1 x2 x3) = 0" { assumption }; unfold_at a [kcount_eq]; assumption }
    have no "~(x0 = J)" { cases "x0 = J" { have y "(if x0 = J then 1 else 0) = 1" { simp [h3] }; arith } { assumption } }
    have z "kcount J x3 = 0" { arith }
    rewrite [kpre_eq]; simp [no]; apply h1; assumption }
qed

theorem kpre_low: !K J e. kpre K J e <= klen K e
proof
  intro1; intro1
  apply elog_induct { rewrite [kpre_eq, klen_eq]; arith } { intro
    rewrite [kpre_eq, klen_eq]
    cases "x0 = J" { simp [h2]; arith } { simp [h2]; arith } }
qed

theorem kpre_quiet: !K J e. kcount K e = 0 ==> kpre K J e = 0
proof
  intro
  have a "kpre K J e <= klen K e" { apply kpre_low }
  have b "klen K e = 0" { apply klen_none; assumption }
  arith
qed

theorem kpre_app: !K J b. !a. kpre K J (eapp a b) = (if kcount J a = 0 then kpre K J b else klen K b + kpre K J a)
proof
  intro1; intro1; intro1
  apply elog_induct { rewrite [eapp_def, kcount_eq, kpre_eq]; simp [] } { intro
    rewrite [eapp_def, kpre_eq, kcount_eq]
    cases "x0 = J"
    { have nz "~(kcount J x3 + 1 = 0)" { arith }; simp [h2, nz, klen_app]; arith }
    { simp [h2, h1] } }
qed

theorem pre_quiet_step: !K J d i b a. kcount (16 * d + 5) a = 0 /\ kcount J a = 0 ==> kpre K J (cut (eapp a b) d i) = kpre K J (cut b d i)
proof
  intro
  have x "cut (eapp a b) d i = (if alive b d i then eapp (live a d) (cut b d i) else cut b d i)" { apply cut_step; assumption }
  have q "kcount J (live a d) = 0 /\ klen J (live a d) = 0" { apply live_quiet; assumption }
  cases q
  cases "alive b d i" { simp [x, h5, kpre_app, h3] } { simp [x, h5] }
qed

theorem pre_live_step: !K J d i b a. alive b d i /\ kcount J a = 0 ==> kpre K J (cut (eapp a b) d i) = kpre K J (cut b d i)
proof
  intro
  have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
  have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply x }
  have q "kcount J (live a d) = 0 /\ klen J (live a d) = 0" { apply live_quiet; assumption }
  cases q
  simp [y, kpre_app, h3]
qed

theorem pre_live_app: !K J d i b a. alive b d i /\ kcount (16 * d + 5) a = 0 /\ kcount (16 * d + 6) a = 0 ==> kpre K J (cut (eapp a b) d i) = (if kcount J a = 0 then kpre K J (cut b d i) else klen K (cut b d i) + kpre K J a)
proof
  intro
  have x "!a. cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply cut_ext; assumption }
  have y "cut (eapp a b) d i = eapp (live a d) (cut b d i)" { apply x }
  have l "live a d = a" { apply live_all >> assumption }
  rewrite [y, l, kpre_app]
qed

theorem pre_cut_none: !K J d i e. kcount J e = 0 ==> kpre K J (cut e d i) = 0
proof
  intro
  have q "kcount J (cut e d i) = 0 /\ klen J (cut e d i) = 0" { apply cut_quiet; assumption }
  cases q
  apply kpre_none; assumption
qed

theorem kpre_nil: !K J. kpre K J Enil = 0
proof intro; rewrite [kpre_eq] qed

define sq_fit (c:seq) (L:num) = sq_of L (sq_at c);

define sq_over (c:seq) (o:num) (n:num) (b:num -> num) = (if n = 0 then c else sq_of (if sq_len c < o + n then o + n else sq_len c) (\i. if o <= i /\ i < o + n then b (DIFF i o) else sq_at c i));

primrec foff_r:
  (!d. foff_r Enil d = 0) /\
  (!k n (b:num -> num) e d. foff_r (Ev k n b e) d = foff_r e d + (if k = 16 * d + 3 \/ k = 16 * d + 4 then n else 0));

primrec fimg_r:
  (!d (init:seq). fimg_r Enil d init = init) /\
  (!k n (b:num -> num) e d (init:seq). fimg_r (Ev k n b e) d init = (if k = 16 * d + 4 then sq_over (fimg_r e d init) (foff_r e d) n b else (if k = 16 * d + 8 then sq_fit (fimg_r e d init) (b 0) else fimg_r e d init)));

define foff (e:elog) (d:num) = foff_r e d;

define fimg (e:elog) (d:num) (init:seq) = fimg_r e d init;

theorem foff_eq: (!d. foff Enil d = 0) /\ (!k n (b:num -> num) e d. foff (Ev k n b e) d = foff e d + (if k = 16 * d + 3 \/ k = 16 * d + 4 then n else 0))
proof split >> { intro; unfold [foff_def]; rewrite [foff_r_def] } qed

theorem fimg_eq: (!d (init:seq). fimg Enil d init = init) /\ (!k n (b:num -> num) e d (init:seq). fimg (Ev k n b e) d init = (if k = 16 * d + 4 then sq_over (fimg e d init) (foff e d) n b else (if k = 16 * d + 8 then sq_fit (fimg e d init) (b 0) else fimg e d init)))
proof split >> { intro; unfold [fimg_def, foff_def]; rewrite [fimg_r_def] } qed

theorem foff_zero: !d e. klen (16 * d + 3) e = 0 /\ klen (16 * d + 4) e = 0 ==> foff e d = 0
proof
  intro1
  apply elog_induct { intro; rewrite [foff_eq] } { intro
    have a3 "klen (16 * d + 3) x3 + (if x0 = 16 * d + 3 then x1 else 0) = 0" { have a "klen (16 * d + 3) (Ev x0 x1 x2 x3) = 0" { assumption }; unfold_at a [klen_eq]; assumption }
    have a4 "klen (16 * d + 4) x3 + (if x0 = 16 * d + 4 then x1 else 0) = 0" { have a "klen (16 * d + 4) (Ev x0 x1 x2 x3) = 0" { assumption }; unfold_at a [klen_eq]; assumption }
    have z3 "klen (16 * d + 3) x3 = 0" { arith }
    have z4 "klen (16 * d + 4) x3 = 0" { arith }
    have ih "foff x3 d = 0" { apply h1 >> assumption }
    have z "(if x0 = 16 * d + 3 \/ x0 = 16 * d + 4 then x1 else 0) = 0" {
      cases "x0 = 16 * d + 3" { have y "(if x0 = 16 * d + 3 then x1 else 0) = x1" { simp [h4] }; have c "x0 = 16 * d + 3 \/ x0 = 16 * d + 4" { left; assumption }; simp [c]; arith }
      { cases "x0 = 16 * d + 4" { have y "(if x0 = 16 * d + 4 then x1 else 0) = x1" { simp [h5] }; have c "x0 = 16 * d + 3 \/ x0 = 16 * d + 4" { right; assumption }; simp [c]; arith } { have c "~(x0 = 16 * d + 3 \/ x0 = 16 * d + 4)" { arith }; simp [c] } } }
    rewrite [foff_eq, ih, z] }
qed

theorem kseq_skip: !K k n (b:num -> num) e. ~(k = K) ==> kseq K (Ev k n b e) = kseq K e
proof
  intro
  apply sq_ext >> { { simp [kseq_def, klen_eq, h1] } | { intro; intro; simp [kseq_def, klen_eq, kat_eq, h1] } }
qed

theorem kseq_zero: !K (b:num -> num) e. kseq K (Ev K 0 b e) = kseq K e
proof
  intro
  apply sq_ext >> { { simp [kseq_def, klen_eq] } | { intro; intro
    have lt "i < klen K e" { simp_at h1 [kseq_def, klen_eq]; assumption }
    simp [kseq_def, klen_eq, kat_eq, lt] } }
qed

theorem fimg_whole: !d (init:seq). !e. klen (16 * d + 3) e = 0 /\ kcount (16 * d + 8) e = 1 /\ klen (16 * d + 8) e = 1 /\ sq_at (kseq (16 * d + 8) e) 0 = 0 /\ kpre (16 * d + 4) (16 * d + 8) e = 0 ==> fimg e d init = kseq (16 * d + 4) e /\ foff e d = klen (16 * d + 4) e
proof
  intro1; intro1
  apply elog_induct { intro; have z "kcount (16 * d + 8) Enil = 1" { assumption }; unfold_at z [kcount_eq]; arith } { intro
    have a3 "klen (16 * d + 3) x3 + (if x0 = 16 * d + 3 then x1 else 0) = 0" { have a "klen (16 * d + 3) (Ev x0 x1 x2 x3) = 0" { assumption }; unfold_at a [klen_eq]; assumption }
    have c8 "kcount (16 * d + 8) x3 + (if x0 = 16 * d + 8 then 1 else 0) = 1" { have a "kcount (16 * d + 8) (Ev x0 x1 x2 x3) = 1" { assumption }; unfold_at a [kcount_eq]; assumption }
    have l8 "klen (16 * d + 8) x3 + (if x0 = 16 * d + 8 then x1 else 0) = 1" { have a "klen (16 * d + 8) (Ev x0 x1 x2 x3) = 1" { assumption }; unfold_at a [klen_eq]; assumption }
    have v8 "sq_at (kseq (16 * d + 8) (Ev x0 x1 x2 x3)) 0 = 0" { assumption }
    have p8 "(if x0 = 16 * d + 8 then klen (16 * d + 4) x3 else kpre (16 * d + 4) (16 * d + 8) x3) = 0" { have a "kpre (16 * d + 4) (16 * d + 8) (Ev x0 x1 x2 x3) = 0" { assumption }; unfold_at a [kpre_eq]; assumption }
    have z3 "klen (16 * d + 3) x3 = 0" { arith }
    cases "x0 = 16 * d + 8"
    { have is8 "x0 = 16 * d + 8" { assumption }
      have n4 "~(x0 = 16 * d + 4)" { arith }
      have n3 "~(x0 = 16 * d + 3)" { arith }
      have y1 "(if x0 = 16 * d + 8 then 1 else 0) = 1" { simp [is8] }
      have y2 "(if x0 = 16 * d + 8 then x1 else 0) = x1" { simp [is8] }
      have k0 "kcount (16 * d + 8) x3 = 0" { arith }
      have l0 "klen (16 * d + 8) x3 = 0" { apply klen_none; assumption }
      have n1 "x1 = 1" { arith }
      have w0 "klen (16 * d + 4) x3 = 0" { simp_at p8 [is8]; assumption }
      have o0 "foff x3 d = 0" { apply foff_zero >> assumption }
      have b0 "x2 0 = 0" { simp_at v8 [kseq_def, klen_eq, kat_eq, is8, l0, n1]; assumption }
      have no "~(x0 = 16 * d + 3 \/ x0 = 16 * d + 4)" { arith }
      split
      { apply sq_ext >> { { simp [fimg_eq, n4, is8, sq_fit_def, b0, kseq_def, klen_eq, w0] } | { intro; intro; simp_all [fimg_eq, n4, is8, sq_fit_def, b0, kseq_def, klen_eq, w0]; arith } } }
      { simp [foff_eq, klen_eq, no, n4, o0, w0] } }
    { have no8 "~(x0 = 16 * d + 8)" { assumption }
      have y1 "(if x0 = 16 * d + 8 then 1 else 0) = 0" { simp [no8] }
      have y2 "(if x0 = 16 * d + 8 then x1 else 0) = 0" { simp [no8] }
      have k1 "kcount (16 * d + 8) x3 = 1" { arith }
      have l1 "klen (16 * d + 8) x3 = 1" { arith }
      have sk "kseq (16 * d + 8) (Ev x0 x1 x2 x3) = kseq (16 * d + 8) x3" { apply kseq_skip; assumption }
      have v1 "sq_at (kseq (16 * d + 8) x3) 0 = 0" { unfold_at v8 [sk]; assumption }
      have p1 "kpre (16 * d + 4) (16 * d + 8) x3 = 0" { simp_at p8 [no8]; assumption }
      have ih "fimg x3 d init = kseq (16 * d + 4) x3 /\ foff x3 d = klen (16 * d + 4) x3" { apply h1 >> assumption }
      cases ih
      have i1 "fimg x3 d init = kseq (16 * d + 4) x3" { assumption }
      have i2 "foff x3 d = klen (16 * d + 4) x3" { assumption }
      cases "x0 = 16 * d + 4"
      { have is4 "x0 = 16 * d + 4" { assumption }
        have c "x0 = 16 * d + 3 \/ x0 = 16 * d + 4" { right; assumption }
        split
        { rewrite [fimg_eq]; simp [is4, i1, i2, sq_over_def]
          cases "x1 = 0"
          { have zz "kseq (16 * d + 4) (Ev (16 * d + 4) 0 x2 x3) = kseq (16 * d + 4) x3" { apply kseq_zero }; simp [h9, zz] }
          { simp [h9]; apply sq_ext >> { { simp [kseq_def, klen_eq, is4]; ifs; { arith | { simp [] } } } | { intro; intro; simp [kseq_def, klen_eq, is4]
            have ke "kat (16 * d + 4) (Ev (16 * d + 4) x1 x2 x3) i = (if i < klen (16 * d + 4) x3 then kat (16 * d + 4) x3 i else x2 (DIFF i (klen (16 * d + 4) x3)))" { rewrite [kat_eq]; simp [] }
            rewrite [ke]
            have lenq "(if klen (16 * d + 4) x3 < klen (16 * d + 4) x3 + x1 then klen (16 * d + 4) x3 + x1 else klen (16 * d + 4) x3) = klen (16 * d + 4) x3 + x1" { have c2 "klen (16 * d + 4) x3 < klen (16 * d + 4) x3 + x1" { arith }; simp [c2] }
            rewrite [lenq]
            cases "i < klen (16 * d + 4) x3 + x1"
            { cases "i < klen (16 * d + 4) x3"
              { have nle "~(klen (16 * d + 4) x3 <= i)" { arith }; have nb "~(klen (16 * d + 4) x3 <= i /\ i < klen (16 * d + 4) x3 + x1)" { arith }; simp [h12, h13, nle, nb] }
              { have le "klen (16 * d + 4) x3 <= i" { arith }; have ib "klen (16 * d + 4) x3 <= i /\ i < klen (16 * d + 4) x3 + x1" { arith }; simp [h12, h13, le, ib] } }
            { simp [h12] } } } } }
        { simp [foff_eq, klen_eq, c, is4, i2] } }
      { have n4 "~(x0 = 16 * d + 4)" { assumption }
        have s4 "kseq (16 * d + 4) (Ev x0 x1 x2 x3) = kseq (16 * d + 4) x3" { apply kseq_skip; assumption }
        have z "(if x0 = 16 * d + 3 \/ x0 = 16 * d + 4 then x1 else 0) = 0" {
          cases "x0 = 16 * d + 3" { have y "(if x0 = 16 * d + 3 then x1 else 0) = x1" { simp [h10] }; have c "x0 = 16 * d + 3 \/ x0 = 16 * d + 4" { left; assumption }; simp [c]; arith }
          { have c "~(x0 = 16 * d + 3 \/ x0 = 16 * d + 4)" { arith }; simp [c] } }
        split
        { rewrite [fimg_eq]; simp [n4, no8, i1, s4] }
        { rewrite [foff_eq, z, klen_eq]; simp [n4, i2] } } } }
qed

theorem kpre_single: !K e. kcount K e <= 1 ==> kpre K K e = 0
proof
  intro1
  apply elog_induct { intro; rewrite [kpre_eq] } { intro
    have c "kcount K x3 + (if x0 = K then 1 else 0) <= 1" { have a "kcount K (Ev x0 x1 x2 x3) <= 1" { assumption }; unfold_at a [kcount_eq]; assumption }
    rewrite [kpre_eq]
    cases "x0 = K"
    { have y "(if x0 = K then 1 else 0) = 1" { simp [h3] }
      have z "kcount K x3 = 0" { arith }
      have l "klen K x3 = 0" { apply klen_none; assumption }
      simp [h3, l] }
    { have y "(if x0 = K then 1 else 0) = 0" { simp [h3] }
      have z "kcount K x3 <= 1" { arith }
      simp [h3]; apply h1; assumption } }
qed

theorem k0_count: !e. kcount 0 e = ecount e
proof intro; rewrite [ecount_k] qed

theorem k0_len: !e. klen 0 e = elen e
proof intro; rewrite [elen_k] qed

theorem k1_count: !e. kcount 1 e = wcount e
proof intro; rewrite [wcount_k] qed

theorem k1_len: !e. klen 1 e = wlen e
proof intro; rewrite [wlen_k] qed

theorem kpre_single_read: !e. ecount e <= 1 ==> kpre 0 0 e = 0
proof intro; apply kpre_single; rewrite [k0_count]; assumption qed

theorem kpre_single_write: !e. wcount e <= 1 ==> kpre 1 1 e = 0
proof intro; apply kpre_single; rewrite [k1_count]; assumption qed

primrec vcount_r:
  (!(P:num -> bool). vcount_r Enil P = 0) /\
  (!k n (b:num -> num) e P. vcount_r (Ev k n b e) P = vcount_r e P + (if P k then 1 else 0));

primrec vlen_r:
  (!(P:num -> bool). vlen_r Enil P = 0) /\
  (!k n (b:num -> num) e P. vlen_r (Ev k n b e) P = vlen_r e P + (if P k then n else 0));

primrec vat_r:
  (!(P:num -> bool) i. vat_r Enil P i = 0) /\
  (!k n (b:num -> num) e P i. vat_r (Ev k n b e) P i = (if P k then (if i < vlen_r e P then vat_r e P i else b (DIFF i (vlen_r e P))) else vat_r e P i));

define vcount (P:num -> bool) (e:elog) = vcount_r e P;

define vlen (P:num -> bool) (e:elog) = vlen_r e P;

define vat (P:num -> bool) (e:elog) i = vat_r e P i;

define vseq (P:num -> bool) (e:elog) = sq_of (vlen P e) (vat P e);

theorem vcount_eq: (!(P:num -> bool). vcount P Enil = 0) /\ (!(P:num -> bool) k n (b:num -> num) e. vcount P (Ev k n b e) = vcount P e + (if P k then 1 else 0))
proof split >> { intro; unfold [vcount_def]; rewrite [vcount_r_def] } qed

theorem vlen_eq: (!(P:num -> bool). vlen P Enil = 0) /\ (!(P:num -> bool) k n (b:num -> num) e. vlen P (Ev k n b e) = vlen P e + (if P k then n else 0))
proof split >> { intro; unfold [vlen_def]; rewrite [vlen_r_def] } qed

theorem vat_eq: (!(P:num -> bool) i. vat P Enil i = 0) /\ (!(P:num -> bool) k n (b:num -> num) e i. vat P (Ev k n b e) i = (if P k then (if i < vlen P e then vat P e i else b (DIFF i (vlen P e))) else vat P e i))
proof split >> { intro; unfold [vat_def, vlen_def]; rewrite [vat_r_def] } qed

theorem vcount_app: !(P:num -> bool) a b. vcount P (eapp a b) = vcount P a + vcount P b
proof intro1; apply elog_induct { intro; rewrite [eapp_def, vcount_eq]; arith } { intro; rewrite [eapp_def, vcount_eq, h1]; arith } qed


theorem vseq_len: !(P:num -> bool) e. sq_len (vseq P e) = vlen P e
proof intro; unfold [vseq_def, sq_len_of] qed


theorem vlen_app: !(P:num -> bool) a b. vlen P (eapp a b) = vlen P a + vlen P b
proof intro1; apply elog_induct { intro; rewrite [eapp_def, vlen_eq]; arith } { intro; rewrite [eapp_def, vlen_eq, h1]; arith } qed


theorem vat_pre: !(P:num -> bool) a b i. i < vlen P b ==> vat P (eapp a b) i = vat P b i
proof
  intro1; apply elog_induct
  { intro; simp [eapp_def] }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < vlen P b ==> vat P (eapp d b) i = vat P b i" { assumption }
    have la "vlen P (eapp d b) = vlen P d + vlen P b" { apply vlen_app }
    have l2 "i < vlen P (eapp d b)" { arith }
    have g "vat P (eapp d b) i = vat P b i" { apply ih; assumption }
    have l3 "i < vlen P d + vlen P b" { arith }
    simp [eapp_def, vat_eq, l2, g, la, l3] }
qed


theorem vat_new: !(P:num -> bool) a b i. i < vlen P a ==> vat P (eapp a b) (vlen P b + i) = vat P a i
proof
  intro1; apply elog_induct
  { intro; have a "i < vlen P Enil" { assumption }; simp_at a [vlen_eq]; arith }
  { intro_as "k" "n" "c" "d"; intro
    have ih "!b i. i < vlen P d ==> vat P (eapp d b) (vlen P b + i) = vat P d i" { assumption }
    have la "vlen P (eapp d b) = vlen P d + vlen P b" { apply vlen_app }
    cases "P k"
    { have kz "P k" { assumption }
      cases "i < vlen P d"
      { have il "i < vlen P d" { assumption }
        have g "vat P (eapp d b) (vlen P b + i) = vat P d i" { apply ih; assumption }
        have l1 "vlen P b + i < vlen P (eapp d b)" { arith }
        have l3 "vlen P b + i < vlen P d + vlen P b" { arith }
        simp [eapp_def, vat_eq, kz, l1, il, g, la, l3] }
      { have il "~(i < vlen P d)" { assumption }
        have l1 "~(vlen P b + i < vlen P (eapp d b))" { intro; arith }
        have e2 "i = vlen P d + DIFF i (vlen P d)" { apply diff_spec; arith }
        have e1 "vlen P b + i = vlen P (eapp d b) + DIFF i (vlen P d)" { rewrite [la]; arith }
        have d0 "DIFF (vlen P b + i) (vlen P d + vlen P b) = DIFF i (vlen P d)" { have e3 "vlen P b + i = vlen P d + vlen P b + DIFF i (vlen P d)" { arith }; rewrite [e3]; apply diff_cancel }
        have l3 "~(vlen P b + i < vlen P d + vlen P b)" { intro; arith }
        have l4 "~(vlen P d + vlen P b + DIFF i (vlen P d) < vlen P d + vlen P b)" { intro; arith }
        have d5 "DIFF (vlen P d + vlen P b + DIFF i (vlen P d)) (vlen P d + vlen P b) = DIFF i (vlen P d)" { apply diff_cancel }
        simp [eapp_def, vat_eq, kz, l3, il, d0]
        simp [l4, d5] } }
    { have kn "~(P k)" { assumption }
      have hi "i < vlen P (Ev k n c d)" { assumption }
      simp_at hi [vlen_eq, kn]
      have il "i < vlen P d" { arith }
      have g "vat P (eapp d b) (vlen P b + i) = vat P d i" { apply ih; assumption }
      simp [eapp_def, vat_eq, kn, g] } }
qed


theorem vseq_pre: !(P:num -> bool) a b i. i < vlen P b ==> sq_at (vseq P (eapp a b)) i = sq_at (vseq P b) i
proof
  intro
  have la "vlen P (eapp a b) = vlen P a + vlen P b" { apply vlen_app }
  have l2 "i < vlen P (eapp a b)" { arith }
  have g "vat P (eapp a b) i = vat P b i" { apply vat_pre; assumption }
  have l3 "i < vlen P a + vlen P b" { arith }
  unfold [vseq_def]; simp [l2, g, h1, la, l3]
qed


theorem vseq_new: !(P:num -> bool) a b i. i < vlen P a ==> sq_at (vseq P (eapp a b)) (vlen P b + i) = sq_at (vseq P a) i
proof
  intro
  have la "vlen P (eapp a b) = vlen P a + vlen P b" { apply vlen_app }
  have l2 "vlen P b + i < vlen P (eapp a b)" { arith }
  have g "vat P (eapp a b) (vlen P b + i) = vat P a i" { apply vat_new; assumption }
  have l3 "vlen P b + i < vlen P a + vlen P b" { arith }
  unfold [vseq_def]; simp [l2, g, h1, la, l3]
qed


theorem vseq_split: !(P:num -> bool) a b j. sq_at (vseq P (eapp a b)) j = (if j < vlen P b then sq_at (vseq P b) j else sq_at (vseq P a) (DIFF j (vlen P b)))
proof
  intro
  cases "j < vlen P b"
  { have l "j < vlen P b" { assumption }; simp [l]; apply vseq_pre; assumption }
  { have l "~(j < vlen P b)" { assumption }; simp [l]
    have e0 "j = vlen P b + DIFF j (vlen P b)" { apply diff_spec; arith }
    have e "vlen P b + DIFF j (vlen P b) = j" { arith }
    cases "DIFF j (vlen P b) < vlen P a"
    { have g "sq_at (vseq P (eapp a b)) (vlen P b + DIFF j (vlen P b)) = sq_at (vseq P a) (DIFF j (vlen P b))" { apply vseq_new; assumption }
      simp_at g [e]; assumption }
    { have n1 "~(DIFF j (vlen P b) < vlen P a)" { assumption }
      have la "vlen P (eapp a b) = vlen P a + vlen P b" { apply vlen_app }
      have n2 "~(j < vlen P a + vlen P b)" { intro; arith }
      unfold [vseq_def]; simp [sq_at_of_if, la, n1, n2] } }
qed


theorem vseq_app: !(P:num -> bool) a b. vseq P (eapp a b) = sq_cat (vseq P b) (vseq P a)
proof
  intro
  apply sq_ext >> { { simp [sq_len_cat, vseq_len, vlen_app]; arith } | { intro; intro; simp [vseq_split, sq_at_cat, vseq_len] } }
qed


define anyk (c:num) (k:num) = (3 <= k /\ MOD k 16 = c);

theorem anyk_kind: !d c. 3 <= c /\ c < 16 ==> anyk c (16 * d + c)
proof
  intro
  have m "MOD (16 * d + c) 16 = c" { apply arith_mod "16 * d + c" "16" "d" "c" >> arith }
  unfold [anyk_def]; split >> { arith | assumption }
qed

theorem anyk_only: !c c2 d. c2 < 16 /\ anyk c (16 * d + c2) ==> c2 = c
proof
  intro
  have m "MOD (16 * d + c2) 16 = c2" { apply arith_mod "16 * d + c2" "16" "d" "c2" >> arith }
  have k "anyk c (16 * d + c2)" { assumption }
  unfold_at k [anyk_def]; arith
qed

theorem anyk_low: !c k. k < 3 ==> ~(anyk c k)
proof intro; have a "anyk c k" { assumption }; unfold_at a [anyk_def]; arith qed


theorem vcount_none: !(P:num -> bool) e. (!k. P k ==> kcount k e = 0) ==> vcount P e = 0
proof
  intro1
  apply elog_induct { intro; rewrite [vcount_eq] } { intro
    have all "!k. P k ==> kcount k (Ev x0 x1 x2 x3) = 0" { assumption }
    have rest "!k. P k ==> kcount k x3 = 0" { intro; have a "kcount k (Ev x0 x1 x2 x3) = 0" { apply all; assumption }; unfold_at a [kcount_eq]; arith }
    have ih "vcount P x3 = 0" { apply h1; assumption }
    have no "~(P x0)" { cases "P x0" { have a "kcount x0 (Ev x0 x1 x2 x3) = 0" { apply all; assumption }; unfold_at a [kcount_eq]; have y "(if x0 = x0 then 1 else 0) = 1" { simp [] }; arith } { assumption } }
    rewrite [vcount_eq, ih]; simp [no] }
qed

theorem vone: !(P:num -> bool) K e. P K /\ (!k. P k /\ ~(k = K) ==> kcount k e = 0) ==> vcount P e = kcount K e /\ vlen P e = klen K e /\ vseq P e = kseq K e
proof
  intro1; intro1
  have step "!e. P K /\ (!k. P k /\ ~(k = K) ==> kcount k e = 0) ==> vcount P e = kcount K e /\ vlen P e = klen K e /\ (!i. vat P e i = kat K e i)" {
    apply elog_induct { intro; rewrite [vcount_eq, vlen_eq, kcount_eq, klen_eq]; conjs >> { arith | { intro; rewrite [vat_eq, kat_eq] } } } { intro
      have isk "P K" { assumption }
      have all "!k. P k /\ ~(k = K) ==> kcount k (Ev x0 x1 x2 x3) = 0" { assumption }
      have rest "!k. P k /\ ~(k = K) ==> kcount k x3 = 0" { intro; have a "kcount k (Ev x0 x1 x2 x3) = 0" { apply all >> assumption }; unfold_at a [kcount_eq]; arith }
      have ih "vcount P x3 = kcount K x3 /\ vlen P x3 = klen K x3 /\ (!i. vat P x3 i = kat K x3 i)" { apply h1 >> assumption }
      cases ih
      have same "P x0 <=> x0 = K" { split { intro; cases "x0 = K" { assumption } { have a "kcount x0 (Ev x0 x1 x2 x3) = 0" { apply all >> assumption }; unfold_at a [kcount_eq]; have y "(if x0 = x0 then 1 else 0) = 1" { simp [] }; arith } } { intro; simp [h7]; assumption } }
      conjs >> { { rewrite [vcount_eq, kcount_eq, same]; simp [h4] } | { rewrite [vlen_eq, klen_eq, same]; simp [h5] } | { intro; rewrite [vat_eq, kat_eq, same]; simp [h5, h6] } } } }
  intro
  have got "vcount P e = kcount K e /\ vlen P e = klen K e /\ (!i. vat P e i = kat K e i)" { apply step >> assumption }
  cases got
  conjs >> { assumption | { apply sq_ext >> { { simp [vseq_def, kseq_def]; assumption } | { intro; intro; simp [vseq_def, kseq_def, h3, h4, h5] } } } }
qed

define anycount (c:num) (e:elog) = vcount (anyk c) e;

define anylen (c:num) (e:elog) = vlen (anyk c) e;

define anyseq (c:num) (e:elog) = vseq (anyk c) e;

theorem anycount_app: !c a b. anycount c (eapp a b) = anycount c a + anycount c b
proof intro; unfold [anycount_def]; apply vcount_app qed

theorem anylen_app: !c a b. anylen c (eapp a b) = anylen c a + anylen c b
proof intro; unfold [anylen_def]; apply vlen_app qed

theorem anyseq_len: !c e. sq_len (anyseq c e) = anylen c e
proof intro; unfold [anyseq_def, anylen_def]; apply vseq_len qed

theorem anyseq_app: !c a b. anyseq c (eapp a b) = sq_cat (anyseq c b) (anyseq c a)
proof intro; unfold [anyseq_def]; apply vseq_app qed

theorem anyseq_split: !c a b j. sq_at (anyseq c (eapp a b)) j = (if j < anylen c b then sq_at (anyseq c b) j else sq_at (anyseq c a) (DIFF j (anylen c b)))
proof intro; unfold [anyseq_def, anylen_def]; apply vseq_split qed

theorem anyseq_quiet: !c a b. anylen c a <= 0 ==> anyseq c (eapp a b) = anyseq c b
proof
  intro
  intro
  have z "anylen c a = 0" { arith }
  apply sq_ext >> { { simp [anyseq_len, anylen_app, z] } | { intro; intro; have i1 "i < anylen c b" { simp_at h2 [anyseq_len, anylen_app, z]; assumption }; simp [anyseq_split, i1] } }
qed

theorem anyview_nil: !c. anycount c Enil = 0 /\ anylen c Enil = 0
proof intro; unfold [anycount_def, anylen_def]; rewrite [vcount_eq, vlen_eq]; simp [] qed

theorem anyview_none: !c e. (!k. anyk c k ==> kcount k e = 0) ==> anycount c e = 0
proof intro; unfold [anycount_def]; apply vcount_none; assumption qed

theorem anyview_one: !c d e. 3 <= c /\ c < 16 /\ (!k. anyk c k /\ ~(k = 16 * d + c) ==> kcount k e = 0) ==> anycount c e = kcount (16 * d + c) e /\ anylen c e = klen (16 * d + c) e /\ anyseq c e = kseq (16 * d + c) e
proof
  intro
  have isk "anyk c (16 * d + c)" { apply anyk_kind >> assumption }
  unfold [anycount_def, anylen_def, anyseq_def]; apply vone >> assumption
qed

theorem anyk_ge: !c k. anyk c k ==> 3 <= k
proof intro; have a "anyk c k" { assumption }; unfold_at a [anyk_def]; arith qed

theorem anyk_ne: !c k c2 d. anyk c k /\ c2 < 16 /\ ~(c2 = c) ==> ~(k = 16 * d + c2)
proof
  intro
  have a "anyk c (16 * d + c2)" { have b "anyk c k" { assumption }; unfold_at b [h4]; assumption }
  have e "c2 = c" { apply anyk_only "c" "c2" "d" >> assumption }
  arith
qed

theorem anyk_out: !c k d. 3 <= c /\ c < 16 /\ ~(anyk c k) ==> ~(k = 16 * d + c)
proof
  intro
  have a "anyk c (16 * d + c)" { apply anyk_kind >> assumption }
  have b "anyk c k" { rewrite [h4]; assumption }
  absurd
qed

theorem vlen_none: !(P:num -> bool) e. (!k. P k ==> kcount k e = 0) ==> vlen P e = 0
proof
  intro1
  apply elog_induct { intro; rewrite [vlen_eq] } { intro
    have all "!k. P k ==> kcount k (Ev x0 x1 x2 x3) = 0" { assumption }
    have rest "!k. P k ==> kcount k x3 = 0" { intro; have a "kcount k (Ev x0 x1 x2 x3) = 0" { apply all; assumption }; unfold_at a [kcount_eq]; arith }
    have ih "vlen P x3 = 0" { apply h1; assumption }
    have no "~(P x0)" { cases "P x0" { have a "kcount x0 (Ev x0 x1 x2 x3) = 0" { apply all; assumption }; unfold_at a [kcount_eq]; have y "(if x0 = x0 then 1 else 0) = 1" { simp [] }; arith } { assumption } }
    rewrite [vlen_eq, ih]; simp [no] }
qed

theorem anyview_quiet: !c e. (!k. anyk c k ==> kcount k e = 0) ==> anycount c e = 0 /\ anylen c e = 0
proof
  intro; split { unfold [anycount_def]; apply vcount_none; assumption } { unfold [anylen_def]; apply vlen_none; assumption }
qed

theorem anyview_single: !c k n (b:num -> num). anycount c (Ev k n b Enil) = (if anyk c k then 1 else 0) /\ anylen c (Ev k n b Enil) = (if anyk c k then n else 0)
proof
  intro; unfold [anycount_def, anylen_def]; rewrite [vcount_eq, vlen_eq]; split >> { arith }
qed

theorem anyseq_single: !c k n (b:num -> num). anyk c k ==> anyseq c (Ev k n b Enil) = kseq k (Ev k n b Enil)
proof
  intro
  have a "anyk c k" { assumption }
  have l1 "anylen c (Ev k n b Enil) = n" { simp [anyview_single, a] }
  have l2 "klen k (Ev k n b Enil) = n" { simp [klen_eq] }
  apply sq_ext >> { { simp [anyseq_len, kseq_len, l1, l2] } | { intro; intro; unfold [anyseq_def, vseq_def, kseq_def]; simp [vlen_eq, vat_eq, klen_eq, kat_eq, a] } }
qed

theorem anyk_other: !c c2 k. anyk c k /\ ~(c = c2) ==> ~(anyk c2 k)
proof
  intro; intro
  have a "anyk c k" { assumption }
  have b "anyk c2 k" { assumption }
  unfold_at a [anyk_def]; unfold_at b [anyk_def]; arith
qed

theorem anyk_k3: !d. anyk 3 (16 * d + 3) proof intro; apply anyk_kind; arith qed
theorem anyk_k4: !d. anyk 4 (16 * d + 4) proof intro; apply anyk_kind; arith qed
theorem anyk_k5: !d. anyk 5 (16 * d + 5) proof intro; apply anyk_kind; arith qed
theorem anyk_k6: !d. anyk 6 (16 * d + 6) proof intro; apply anyk_kind; arith qed
theorem anyk_k7: !d. anyk 7 (16 * d + 7) proof intro; apply anyk_kind; arith qed
theorem anyk_k8: !d. anyk 8 (16 * d + 8) proof intro; apply anyk_kind; arith qed

theorem sq_len_zero_nil: !s. sq_len s = 0 ==> s = SNil
proof
  intro; apply sq_ext >> { { simp [sq_len_nil]; assumption } | { intro; intro; arith } }
qed

theorem sq_prefix_frame: !s x n m l.
  sq_len x = n /\ sq_len s = m /\
  (!j. l <= j /\ j < n ==> sq_at x j = sq_at (sq_sub s 0 n) j) ==>
  (!j. l <= j /\ j < sq_len s ==> sq_at (sq_cat x (sq_sub s n m)) j = sq_at s j)
proof
  intro
  have len "sq_len x = n" { assumption }
  have inside "!j. l <= j /\ j < n ==> sq_at x j = sq_at (sq_sub s 0 n) j" { assumption }
  cases "j < n"
  { have lo "j < n" { assumption }
    have at "sq_at x j = sq_at (sq_sub s 0 n) j" { apply inside >> assumption }
    simp [sq_at_cat, len, lo, at, sq_at_sub, diff_none] }
  { have hi "~(j < n)" { assumption }
    have sub "DIFF j n < DIFF m n" { diffs; arith }
    have to "n + DIFF j n = j" { diffs; arith }
    simp [sq_at_cat, len, hi, sq_at_sub, sub, to] }
qed

theorem sq_nil_cat: !a. sq_cat SNil a = a
proof
  intro; apply sq_ext >> { { simp [sq_len_cat, sq_len_nil] } | { intro; intro; simp [sq_at_cat, sq_len_nil]; have d "DIFF i 0 = i" { diffs; arith }; rewrite [d] } }
qed

theorem gwrote_none: !e. wlen e = 0 ==> gwrote e = SNil
proof intro; apply sq_len_zero_nil; rewrite [gwrote_len]; assumption qed

theorem gread_none: !e. elen e = 0 ==> gread e = SNil
proof intro; apply sq_len_zero_nil; rewrite [gread_len]; assumption qed

primrec prefixes:
  (!K L (P:seq -> seq -> bool). prefixes Enil K L P <=> T) /\
  (!k n (c:num -> num) e K L (P:seq -> seq -> bool). prefixes (Ev k n c e) K L P <=>
    prefixes e K L P /\ (k = K \/ k = L ==> P (kseq K (Ev k n c e)) (kseq L (Ev k n c e))));

theorem prefixes_back: !a b K L P. prefixes (eapp a b) K L P ==> prefixes b K L P
proof
  apply elog_induct
  { intro; unfold_at h1 [eapp_def]; assumption }
  { intro
    have p "prefixes (eapp (Ev x0 x1 x2 x3) b) K L P" { assumption }
    unfold_at p [eapp_def, prefixes_def]
    apply h1; assumption }
qed

theorem kseq_absent: !K k m c e. ~(k = K) ==> kseq K (Ev k m c e) = kseq K e
proof
  intro
  have z "klen K (Ev k m c Enil) = 0" { simp [klen_eq, h1] }
  have q "kseq K (eapp (Ev k m c Enil) e) = kseq K e" { apply kseq_quiet; arith }
  unfold_at q [eapp_def]; assumption
qed

theorem prefixes_keep: !a b K L P. prefixes b K L P ==> kcount K a + kcount L a = 0 ==> prefixes (eapp a b) K L P
proof
  apply elog_induct
  { intro; unfold [eapp_def]; assumption }
  { intro
    have z "kcount K (Ev x0 x1 x2 x3) + kcount L (Ev x0 x1 x2 x3) = 0" { assumption }
    have u "~(x0 = K) /\ kcount K x3 = 0" { apply kcount_ev0 "K" "x0" "x1" "x2" "x3"; arith }
    have v "~(x0 = L) /\ kcount L x3 = 0" { apply kcount_ev0 "L" "x0" "x1" "x2" "x3"; arith }
    unfold [eapp_def, prefixes_def]
    split { apply h1 >> { assumption | arith } } { intro; cases h4 >> arith } }
qed

theorem prefixes_once: !a b K L P.
  prefixes b K L P ==> kcount K a + kcount L a <= 1 ==>
  P (kseq K (eapp a b)) (kseq L (eapp a b)) ==> prefixes (eapp a b) K L P
proof
  apply elog_induct
  { intro; unfold [eapp_def]; assumption }
  { intro
    have z "kcount K (Ev x0 x1 x2 x3) + kcount L (Ev x0 x1 x2 x3) <= 1" { assumption }
    have p "(P:seq -> seq -> bool) (kseq K (eapp (Ev x0 x1 x2 x3) b)) (kseq L (eapp (Ev x0 x1 x2 x3) b))" { assumption }
    unfold_at p [eapp_def]
    unfold [eapp_def, prefixes_def]; split
    { cases "x0 = K"
      { have y "x0 = K" { assumption }
        have v "kcount L x3 <= kcount L (Ev x0 x1 x2 x3)" { apply kcount_le }
        have u "kcount K (Ev x0 x1 x2 x3) = kcount K x3 + 1" { simp [kcount_eq, y] }
        apply prefixes_keep >> { assumption | arith } }
      { cases "x0 = L"
        { have y "x0 = L" { assumption }
          have v "kcount K x3 <= kcount K (Ev x0 x1 x2 x3)" { apply kcount_le }
          have u "kcount L (Ev x0 x1 x2 x3) = kcount L x3 + 1" { simp [kcount_eq, y] }
          apply prefixes_keep >> { assumption | arith } }
        { have u "~(x0 = K)" { assumption }
          have v "~(x0 = L)" { assumption }
          have a "kseq K (Ev x0 x1 x2 (eapp x3 b)) = kseq K (eapp x3 b)" { apply kseq_absent; assumption }
          have d "kseq L (Ev x0 x1 x2 (eapp x3 b)) = kseq L (eapp x3 b)" { apply kseq_absent; assumption }
          have p1 "(P:seq -> seq -> bool) (kseq K (Ev x0 x1 x2 (eapp x3 b))) (kseq L (Ev x0 x1 x2 (eapp x3 b)))" { assumption }
          unfold_at p1 [a, d]
          simp_at z [kcount_eq, u, v]
          apply h1 >> { assumption | arith } } } }
    { intro; assumption } }
qed

theorem prefixes_step: !a b K L P.
  kcount K a + kcount L a <= 1 ==>
  (0 < kcount K a + kcount L a ==> P (kseq K (eapp a b)) (kseq L (eapp a b))) ==>
  prefixes b K L P ==> prefixes (eapp a b) K L P
proof
  intro
  cases "kcount K a + kcount L a = 0"
  { apply prefixes_keep >> assumption }
  { apply prefixes_once >> { assumption | { apply h2; arith } } }
qed

define watches K L P t t1 = ?e. t1 = eapp e t /\ prefixes e K L P;

theorem watch_ok: !K L P t e. prefixes e K L P ==> watches K L P t (eapp e t)
proof intro; unfold [watches_def]; exists "e"; split { simp } { assumption } qed

theorem watch_empty: !K L P t. watches K L P t t
proof intro; unfold [watches_def]; exists "Enil"; simp [eapp_def, prefixes_def] qed

theorem watch_back: !K L P t e k n c.
  watches K L P t (Ev k n c (eapp e t)) ==> watches K L P t (eapp e t)
proof
  intro; unfold_at h1 [watches_def]
  have a "Ev k n c (eapp e t) = eapp e' t" { assumption }
  have b "eapp (Ev k n c e) t = eapp e' t" { rewrite [eapp_def, a] }
  have d "e' = Ev k n c e" { apply eapp_cancel "e'" "Ev k n c e" "t"; rewrite [b] }
  have p "prefixes e' K L P" { assumption }
  unfold_at p [d, prefixes_def]
  apply watch_ok; assumption
qed

theorem contract_sys_observed: !P E t (Q:num -> 'a -> elog -> bool) Q1.
  (!v w e. sys_only e /\ E w v (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) t e /\ Q v w (eapp e t) ==> Q1 v w (eapp e t)) ==>
  contract_sys P E t Q ==> contract_sys P E t Q1
proof
  intro; have c "contract_sys P E t (Q:num -> 'a -> elog -> bool)" { assumption }; unfold_at c [contract_sys_def]
  unfold [contract_sys_def]; split { assumption }
  intro; apply h1; conjs >> { assumption | { apply h4; conjs >> assumption } }
qed

theorem prefixes_now: !e K L P. prefixes e K L P ==> 0 < kcount K e + kcount L e ==> P (kseq K e) (kseq L e)
proof
  apply elog_induct
  { intro; simp_at h2 [kcount_eq]; absurd }
  { intro
    have p "prefixes (Ev x0 x1 x2 x3) K L P" { assumption }
    unfold_at p [prefixes_def]
    have q "x0 = K \/ x0 = L ==> (P:seq -> seq -> bool) (kseq K (Ev x0 x1 x2 x3)) (kseq L (Ev x0 x1 x2 x3))" { assumption }
    cases "x0 = K"
    { apply q; left; assumption }
    { cases "x0 = L"
      { apply q; right; assumption }
      { have u "~(x0 = K)" { assumption }
        have v "~(x0 = L)" { assumption }
        have a "kseq K (Ev x0 x1 x2 x3) = kseq K x3" { apply kseq_absent; assumption }
        have d "kseq L (Ev x0 x1 x2 x3) = kseq L x3" { apply kseq_absent; assumption }
        rewrite [a, d]
        simp_at h3 [kcount_eq, u, v]
        apply h1 >> { assumption | arith } } } }
qed

theorem watch_prefix: !K L P t a b. watches K L P t (eapp (eapp a b) t) ==>
  0 < kcount K b + kcount L b ==> P (kseq K b) (kseq L b)
proof
  intro; unfold_at h1 [watches_def]
  have q "e = eapp a b" { apply eapp_cancel "e" "eapp a b" "t"; simp [] }
  have p "prefixes e K L P" { assumption }
  unfold_at p [q]
  apply prefixes_now >> { { apply prefixes_back "a"; assumption } | assumption }
qed

theorem prefixes_idle: !a K L P. kcount K a + kcount L a = 0 ==> prefixes a K L P
proof
  intro
  have q "prefixes (eapp a Enil) K L P" { apply prefixes_keep >> { assumption | { simp [prefixes_def] } } }
  unfold_at q [eapp_nil]; assumption
qed

theorem prefixes_single: !a K L P. kcount K a + kcount L a <= 1 ==> P (kseq K a) (kseq L a) ==> prefixes a K L P
proof
  intro
  have q "prefixes (eapp a Enil) K L P" { apply prefixes_once >> { assumption | { simp [prefixes_def] } | { rewrite [eapp_nil]; assumption } } }
  unfold_at q [eapp_nil]; assumption
qed
