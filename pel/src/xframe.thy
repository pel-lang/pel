define xsame W (H:num -> num) h = !i. ~W i ==> h i = H i;

define xbelow sp n i = sp <= i + n /\ i < sp;

define xstack R W sp n =
  n <= sp /\ sp + 8 < WORD /\ MOD sp 16 = 8 /\ (!j. j < 8 ==> R (sp + j)) /\
  (!i. xbelow sp n i ==> R i /\ W i);

define xpres (r:num -> num) (k:num -> num) =
  k 3 = r 3 /\ k 5 = r 5 /\ k 12 = r 12 /\ k 13 = r 13 /\ k 14 = r 14 /\ k 15 = r 15;

define xwrites sp n (h:num -> num) g =
  !i. ~xbelow sp n i ==> g i = h i;

define xexit (r:num -> num) h n (E:(num -> num) -> num -> bool) u =
  E r (regs u 0) /\ xwrites (r 4) n h (memory u) /\
  mpc u = load 8 h (r 4) /\ regs u 4 = r 4 + 8 /\ xpres r (regs u) /\ fines u;

define xproc R W H p n (P:(num -> num) -> bool) E =
  !r h z c nf vf. fine r h /\ xstack R W (r 4) n /\ xsame W H h /\ P r ==>
    ?u. xtrail R W (Mach r z c p h nf vf) u /\ xexit r h n E u;

define xop W H p i = !h. xsame W H h ==> xread h p = i;

define xslots a b v (h:num -> num) =
  !j. 8 * j + 8 <= b ==> load 8 h (a + 8 * j) = v j;

define xinv R W H (r:num -> num) h n a b v k g =
  fine k g /\ xstack R W (r 4) n /\ xsame W H g /\ xwrites (r 4) n h g /\
  xpres r k /\ xslots a b v g /\ k 4 = a /\ a + b = r 4 /\ b <= n /\ MOD b 16 = 8;

define xgoal R W H r h n a b v k p (Q:mach -> bool) =
  !g z c nf vf. xinv R W H r h n a b v k g ==>
    ?u. xtrail R W (Mach k z c p g nf vf) u /\ Q u;

theorem xgoal_start: !R W H r h n a b v k p Q g z c nf vf.
  xgoal R W H r h n a b v k p Q /\ xinv R W H r h n a b v k g ==>
    ?u. xtrail R W (Mach k z c p g nf vf) u /\ Q u
proof unfold [xgoal_def]; intro; apply h1; assumption qed

theorem xgoal_state: !R W H r h n a b v p Q s.
  xgoal R W H r h n a b v (regs s) p Q /\
  xinv R W H r h n a b v (regs s) (memory s) /\ mpc s = p ==>
    ?u. xtrail R W s u /\ Q u
proof
  intro; use mach_cases "s"
  unfold_at h1 [h4, regs_def]
  unfold_at h2 [h4, regs_def, memory_def]
  unfold_at h3 [h4, mpc_def]
  rewrite [h4, h3]
  apply xgoal_start "R" "W" "H" "r" "h" "n" "a" "b" "v" >> assumption
qed

theorem xtrail_then: !R W s t (Q:mach -> bool).
  xtrail R W s t /\ (?u. xtrail R W t u /\ Q u) ==> ?u. xtrail R W s u /\ Q u
proof
  intro; exists "u"; split
  { apply xtrail_trans "R" "W" "s" "t" >> assumption }
  { assumption }
qed

theorem xop_step: !R W H p i k g z c nf vf (Q:mach -> bool).
  xop W H p i /\ xsame W H g /\ (?u. xtrail R W (xact i R W k z c p g nf vf) u /\ Q u) ==>
    ?u. xtrail R W (Mach k z c p g nf vf) u /\ Q u
proof
  unfold [xop_def]
  intro; exists "u"; split
  { apply xtrail_rule2; note op h1 "g"; simp [xnext_def] }
  { assumption }
qed

theorem xstack_same: !R W H sp n h g.
  xstack R W sp n /\ xsame W H h /\ xwrites sp n h g ==> xsame W H g
proof
  unfold [xstack_def, xsame_def, xwrites_def]
  intro
  have u "~xbelow sp n i" { cases "xbelow sp n i" { note t h5 "i"; auto } { assumption } }
  note b h6 "i"; note a h7 "i"; simp
qed

theorem xstack_child: !R W sp n a b m.
  xstack R W sp n /\ a + b = sp /\ MOD b 16 = 8 /\ b + 8 + m <= n ==>
  8 <= a /\ DIFF a 8 + 8 = a /\ xstack R W (DIFF a 8) m /\
  (!j. j < 8 ==> W (DIFF a 8 + j))
proof
  unfold [xstack_def]
  intro
  have lo "8 <= a" { arith }
  note d diff_spec "a" "8"
  have packed "!i. DIFF a 8 <= i + m /\ i < a ==> R i /\ W i"
  { intro; apply h5; unfold [xbelow_def]; split >> arith }
  have room "!j. j < 8 ==> R (DIFF a 8 + j) /\ W (DIFF a 8 + j)"
  { intro; apply packed >> arith }
  conjs
  { assumption }
  { arith }
  { arith }
  { arith }
  { have pos "0 < 16" { simp }
    note s div_mod "sp" "16"
    note f div_mod "b" "16"
    note c div_mod "DIFF a 8" "16"
    arith }
  { intro; note t room "j"; auto }
  { intro; unfold_at h9 [xbelow_def]; apply packed >> arith }
  { intro; note t room "j"; auto }
qed

theorem xstack_slot: !R W sp n a b i.
  xstack R W sp n /\ a + b = sp /\ b <= n /\ 8 * i + 8 <= b ==>
  a + 8 * i + 8 < WORD /\
  (!j. j < 8 ==> R (a + 8 * i + j)) /\ (!j. j < 8 ==> W (a + 8 * i + j))
proof
  unfold [xstack_def]
  intro
  have rw "!j. j < 8 ==> R (a + 8 * i + j) /\ W (a + 8 * i + j)"
  { intro; apply h5; unfold [xbelow_def]; split >> arith }
  conjs { arith } { intro; note t rw "j"; auto } { intro; note t rw "j"; auto }
qed

theorem xwrites_save: !sp n h g a v.
  xwrites sp n h g /\ sp <= a + n /\ a + 8 <= sp ==> xwrites sp n h (store 8 g a v)
proof
  unfold [xwrites_def, xbelow_def]
  intro
  have eq "store 8 g a v i = g i"
  { apply store_outside
    cases "sp <= i + n" { have hi "~(i < sp)" { auto }; arith } { arith } }
  rewrite [eq]; apply h1; assumption
qed

theorem xwrites_child: !sp n h g l a m.
  xwrites sp n h g /\ xwrites a m g l /\ sp + m <= a + n /\ a <= sp ==> xwrites sp n h l
proof
  unfold [xwrites_def, xbelow_def]
  intro
  have eq "l i = g i"
  { apply h2; cases "a <= i + m /\ i < a"
    { have inside "sp <= i + n /\ i < sp" { split >> arith }; auto }
    { assumption } }
  rewrite [eq]; apply h1; assumption
qed

theorem xslots_save: !a b v g i w.
  xslots a b v g /\ w < WORD ==> xslots a b (UPDATE v i w) (store 8 g (a + 8 * i) w)
proof
  unfold [xslots_def]
  intro; cases "j = i"
  { rewrite [h4, update_at]; apply storeq_hit; assumption }
  { note eq update_same "v" "i" "w" "j"
    rewrite [eq]
    have keep "load 8 (store 8 g (a + 8 * i) w) (a + 8 * j) = load 8 g (a + 8 * j)"
    { apply storeq_away; arith }
    rewrite [keep]; apply h1; assumption }
qed

theorem xslots_child: !a b v g l t m addr.
  xslots a b v g /\ t + 8 = a /\ xwrites t m (store 8 g t addr) l ==> xslots a b v l
proof
  unfold [xslots_def, xwrites_def, xbelow_def]
  intro
  have keep "load 8 l (a + 8 * j) = load 8 g (a + 8 * j)"
  { apply load_same; intro
    have eq "l j' = store 8 g t addr j'" { apply h3; arith }
    rewrite [eq]; apply store_outside; arith }
  rewrite [keep]; apply h1; assumption
qed

define xvolatile d =
  ~(d = 4) /\ ~(d = 3) /\ ~(d = 5) /\ ~(d = 12) /\ ~(d = 13) /\ ~(d = 14) /\ ~(d = 15);

theorem xpres_put: !r k d w.
  xpres r k /\ xvolatile d ==> xpres r (UPDATE k d w)
proof
  unfold [xpres_def, xvolatile_def]
  intro
  conjs >> { unfold [UPDATE_def]; simp }
qed

theorem xinv_put: !R W H r h n a b v k g d w.
  xinv R W H r h n a b v k g /\ xvolatile d /\ w < WORD ==>
  xinv R W H r h n a b v (UPDATE k d w) g
proof
  unfold [xinv_def]
  intro
  conjs
  { apply fine_update >> assumption }
  { assumption } { assumption } { assumption }
  { apply xpres_put >> assumption }
  { assumption }
  { have eq "~(4 = d)" { unfold_at h11 [xvolatile_def]; arith }
    note q update_same "k" "d" "w" "4"; simp }
  { assumption } { assumption } { assumption }
qed

theorem xgoal_intro: !R W H r h n a b v k p (Q:mach -> bool).
  (!g z c nf vf. xinv R W H r h n a b v k g ==>
    ?u. xtrail R W (Mach k z c p g nf vf) u /\ Q u) ==> xgoal R W H r h n a b v k p Q
proof unfold [xgoal_def]; intro; apply h1; assumption qed

theorem xsave: !d i R W H r h n a b v k p Q.
  xop W H p (XSave d (8 * i)) /\ p + 5 < WORD /\ 8 * i + 8 <= b /\
  xgoal R W H r h n a b (UPDATE v i (k d)) k (p + 5) Q ==>
  xgoal R W H r h n a b v k p Q
proof
  intro; apply xgoal_intro; intro
  unfold_at h5 [xinv_def]
  apply xop_step "R" "W" "H" "p" "XSave d (8 * i)" { assumption } { assumption }
  note room xstack_slot "R" "W" "r 4" "n" "a" "b" "i"
  have ok "a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> W (a + 8 * i + j))" { auto }
  note pc wadd_plus "p" "5"
  simp [xact_def]
  apply xgoal_start "R" "W" "H" "r" "h" "n" "a" "b" "UPDATE v i (k d)" { assumption }
  have w "k d < WORD" { have f "fine k g" { assumption }; unfold_at f [fine_def]; auto }
  have written "xwrites (r 4) n h (store 8 g (a + 8 * i) (k d))"
  { apply xwrites_save { assumption } { arith } { arith } }
  unfold [xinv_def]
  conjs
  { apply fine_store; assumption }
  { assumption }
  { apply xstack_same "R" "W" "H" "r 4" "n" "g" { assumption } { assumption }
    apply xwrites_save { unfold [xwrites_def]; simp } { arith } { arith } }
  { assumption } { assumption }
  { apply xslots_save >> assumption }
  { assumption } { assumption } { assumption } { assumption }
qed

theorem xfill: !d i R W H r h n a b v k p Q.
  xop W H p (XFill d (8 * i)) /\ p + 5 < WORD /\ 8 * i + 8 <= b /\ xvolatile d /\
  xgoal R W H r h n a b v (UPDATE k d (v i)) (p + 5) Q ==>
  xgoal R W H r h n a b v k p Q
proof
  intro; apply xgoal_intro; intro
  have inv "xinv R W H r h n a b v k g" { assumption }
  unfold_at h6 [xinv_def]
  apply xop_step "R" "W" "H" "p" "XFill d (8 * i)" { assumption } { assumption }
  note room xstack_slot "R" "W" "r 4" "n" "a" "b" "i"
  have ok "a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> R (a + 8 * i + j))" { auto }
  have slot "xslots a b v g" { assumption }
  unfold_at slot [xslots_def]
  have read "load 8 g (a + 8 * i) = v i" { apply h16; assumption }
  note pc wadd_plus "p" "5"
  simp [xact_def]
  apply xgoal_start "R" "W" "H" "r" "h" "n" "a" "b" "v" { assumption }
  apply xinv_put { assumption } { assumption }
  note bound xread_bound "k" "g" "a + 8 * i"
  simp_at bound [read]; assumption
qed

define xassign i d len (f:(num -> num) -> num) = xtame i /\
  (!R W k z c p g nf vf. ?z' c'. xgo i R W k z c p g nf vf =
    Mach (UPDATE k d (f k)) z' c' (WADD p len) g nf vf);

theorem xput: !i d len f R W H r h n a b v k p Q.
  xop W H p (XPlain i) /\ p + len < WORD /\ xvolatile d /\ xassign i d len f /\
  xgoal R W H r h n a b v (UPDATE k d (f k)) (p + len) Q ==>
  xgoal R W H r h n a b v k p Q
proof
  intro; apply xgoal_intro; intro
  have inv "xinv R W H r h n a b v k g" { assumption }
  unfold_at h6 [xinv_def]
  unfold_at h4 [xassign_def]
  apply xop_step "R" "W" "H" "p" "XPlain i" { assumption } { assumption }
  obtain "?z' c'. xgo i R W k z c p g nf vf = Mach (UPDATE k d (f k)) z' c' (WADD p len) g nf vf"
  { apply h16 }
  note pc wadd_plus "p" "len"
  simp [xact_def]
  apply xgoal_start "R" "W" "H" "r" "h" "n" "a" "b" "v" { assumption }
  apply xinv_put { assumption } { assumption }
  note rbound xgo_fine "i" "R" "W" "k" "z" "c" "p" "g" "nf" "vf"
  simp_at rbound [fines_def, fine_def]
  have nums "!y. UPDATE k d (f k) y < WORD" { assumption }
  note wd nums "d"; simp_at wd [update_at]; assumption
qed

theorem xleave: !R W H r h n a b v k p E.
  xop W H p (XPlain (XAddi 4 b)) /\ xop W H (p + 4) (XPlain XRet) /\
  p + 4 < WORD /\ E r (k 0) ==>
  xgoal R W H r h n a b v k p (xexit r h n E)
proof
  intro; apply xgoal_intro; intro
  unfold_at h5 [xinv_def]
  have stack "xstack R W (r 4) n" { assumption }
  unfold_at stack [xstack_def]
  have ok "r 4 + 8 < WORD /\ (!j. j < 8 ==> R (r 4 + j))" { split >> assumption }
  have fr "a + b < WORD" { arith }
  note sp wadd_plus "a" "b"
  note pc wadd_plus "p" "4"
  apply xop_step "R" "W" "H" "p" "XPlain (XAddi 4 b)" { assumption } { assumption }
  simp [xact_def, xgo_def]
  apply xop_step "R" "W" "H" "p + 4" "XPlain XRet" { assumption } { assumption }
  simp [xact_def, xgo_def, update_at]
  have intact "load 8 g (r 4) = load 8 h (r 4)"
  { have writes "xwrites (r 4) n h g" { assumption }
    unfold_at writes [xwrites_def, xbelow_def]
    apply load_same; intro; apply h20; arith }
  exists "Mach (UPDATE (UPDATE k 4 (r 4)) 4 (r 4 + 8)) (r 4 = 0) (WORD <= r 4) (load 8 g (r 4)) g nf vf"
  split { apply xtrail_rule1 }
  have keep "xpres r k" { assumption }
  unfold_at keep [xpres_def]
  simp [xexit_def, xpres_def, update_at, update_same]
  apply fine_update { apply fine_update { assumption } { arith } } { arith }
qed

theorem xenter: !b R W H p n P E.
  xop W H p (XFrame b) /\ b <= n /\ MOD b 16 = 8 /\ p + 4 < WORD /\
  (!r h a. fine r h /\ xstack R W (r 4) n /\ xsame W H h /\ a + b = r 4 /\ P r ==>
    xgoal R W H r h n a b (\j. load 8 h (a + 8 * j)) (UPDATE r 4 a) (p + 4) (xexit r h n E)) ==>
  xproc R W H p n P E
proof
  intro; unfold [xproc_def]; intro
  have stack "xstack R W (r 4) n" { assumption }
  unfold_at stack [xstack_def]
  have space "b <= r 4" { arith }
  have hi "r 4 < WORD" { arith }
  note bound diff_spec "r 4" "b"
  obtain "?a. a + b = r 4" { exists "DIFF (r 4) b"; arith }
  have sp "WSUB (r 4) b = a"
  { note step wsub_diff "r 4" "b"; rewrite [step]; apply arith_diff; arith }
  note pc wadd_plus "p" "4"
  apply xop_step "R" "W" "H" "p" "XFrame b" { assumption } { assumption }
  rewrite [xact_def, sp, pc]
  apply xgoal_start "R" "W" "H" "r" "h" "n" "a" "b" "\j. load 8 h (a + 8 * j)"
  { apply h5 >> assumption }
  unfold [xinv_def]
  conjs
  { apply fine_update { assumption } { arith } }
  { assumption } { assumption }
  { simp [xwrites_def] }
  { simp [xpres_def, update_same] }
  { simp [xslots_def] }
  { simp [update_at] }
  { assumption } { assumption } { assumption }
qed

define xsite W H p q = ?k. xop W H p (XCall k) /\ WADD (p + 5) k = q;

theorem xinvoke: !R W H p t m P E k g z c nf vf ret.
  xproc R W H p m P E /\ fine k g /\ xsame W H g /\ xstack R W t m /\
  (!j. j < 8 ==> W (t + j)) /\ P (UPDATE k 4 t) ==>
  ?u. xtrail R W (Mach (UPDATE k 4 t) z c p (store 8 g t ret) nf vf) u /\
    xexit (UPDATE k 4 t) (store 8 g t ret) m E u
proof
  unfold [xproc_def]
  intro; apply h1
  { apply fine_store; apply fine_update { assumption } { unfold_at h4 [xstack_def]; arith } }
  { rewrite [update_at]; assumption }
  { unfold_at h3 [xsame_def]
    unfold [xsame_def]; intro
    have away "i < t \/ t + 8 <= i"
    { cases "t <= i"
      { cases "i < t + 8"
        { note e diff_spec "i" "t"
          have small "DIFF i t < 8" { arith }
          note wt h5 "DIFF i t"
          have at "t + DIFF i t = i" { arith }
          simp_at wt [at]; auto }
        { arith } }
      { arith } }
    note keep store_outside "8" "g" "t" "ret" "i"
    rewrite [keep]; apply h3; assumption }
  { assumption }
qed

theorem xresume: !R W H r h n a b v k g t m E ret u.
  xinv R W H r h n a b v k g /\ ret < WORD /\ t + 8 = a /\ b + 8 + m <= n /\
  xexit (UPDATE k 4 t) (store 8 g t ret) m E u ==>
  xinv R W H r h n a b v (regs u) (memory u) /\ mpc u = ret /\ E (UPDATE k 4 t) (regs u 0)
proof
  intro
  unfold_at h1 [xinv_def]
  unfold_at h5 [xexit_def, update_at]
  have saved "xwrites (r 4) n g (store 8 g t ret)"
  { apply xwrites_save { simp [xwrites_def] } { arith } { arith } }
  have written "xwrites (r 4) n g (memory u)"
  { apply xwrites_child "r 4" "n" "g" "store 8 g t ret" "memory u" "t" "m"
    { assumption } { assumption } { arith } { arith } }
  conjs
  { unfold [xinv_def]
    conjs
    { have bounded "fines u" { assumption }
      use mach_cases "u"
      simp [regs_def, memory_def]
      simp_at bounded [fines_def]; assumption }
    { assumption }
    { apply xstack_same "R" "W" "H" "r 4" "n" "g" >> assumption }
    { apply xwrites_child "r 4" "n" "h" "g" "memory u" "r 4" "n"
      { assumption } { assumption } { arith } { arith } }
    { have before "xpres r k" { assumption }
      have after "xpres (UPDATE k 4 t) (regs u)" { assumption }
      unfold_at before [xpres_def]
      simp_at after [xpres_def, update_same]
      simp [xpres_def] }
    { apply xslots_child "a" "b" "v" "g" "memory u" "t" "m" "ret" >> assumption }
    { arith }
    { assumption } { assumption } { assumption } }
  { note landed storeq_hit "g" "t" "ret"; simp }
  { assumption }
qed

define xargument (P:(num -> num) -> bool) r = P r;

theorem xcall: !q m P E R W H r h n a b v k p Q.
  xsite W H p q /\ p + 5 < WORD /\ b + 8 + m <= n /\ xproc R W H q m P E /\
  xargument P (UPDATE k 4 (DIFF a 8)) /\
  (!j. E (UPDATE k 4 (DIFF a 8)) (j 0) ==> xgoal R W H r h n a b v j (p + 5) Q) ==>
  xgoal R W H r h n a b v k p Q
proof
  intro; apply xgoal_intro; intro
  have inv "xinv R W H r h n a b v k g" { assumption }
  unfold_at h7 [xinv_def]
  unfold_at h5 [xargument_def]
  note stack xstack_child "R" "W" "r 4" "n" "a" "b" "m"
  have ok "8 <= a /\ (!j. j < 8 ==> W (DIFF a 8 + j))" { auto }
  have pos "DIFF a 8 + 8 = a" { auto }
  have room "xstack R W (DIFF a 8) m" { auto }
  unfold_at h1 [xsite_def]
  apply xop_step "R" "W" "H" "p" "XCall k'" { assumption } { assumption }
  note pc wadd_plus "p" "5"
  simp [xact_def]
  obtain "?u. xtrail R W (Mach (UPDATE k 4 (DIFF a 8)) z c q (store 8 g (DIFF a 8) (p + 5)) nf vf) u /\ xexit (UPDATE k 4 (DIFF a 8)) (store 8 g (DIFF a 8) (p + 5)) m E u"
  { apply xinvoke "R" "W" "H" "q" "DIFF a 8" "m" "P" "E"
    { assumption } { assumption } { assumption } { assumption } { auto } { assumption } }
  note back xresume "R" "W" "H" "r" "h" "n" "a" "b" "v" "k" "g" "DIFF a 8" "m" "E" "p + 5" "u"
  apply xtrail_then "R" "W" "Mach (UPDATE k 4 (DIFF a 8)) z c q (store 8 g (DIFF a 8) (p + 5)) nf vf" "u"
  { assumption }
  apply xgoal_state "R" "W" "H" "r" "h" "n" "a" "b" "v" "p + 5"
  { apply h6; auto } { auto } { auto }
qed

theorem assign_xmov: !d s. xassign (XMov d s) d 3 (\k. k s)
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "z" "c"; simp [xgo_def] } qed

theorem assign_xmovi: !d w. w < WORD ==> xassign (XMovi d w) d 5 (\k. w)
proof unfold [xassign_def, xtame_def]; intro; split { assumption } { intro; exists "z" "c"; simp [xgo_def] } qed

theorem assign_xmov64: !d w. w < WORD ==> xassign (XMov64 d w) d 10 (\k. w)
proof unfold [xassign_def, xtame_def]; intro; split { assumption } { intro; exists "z" "c"; simp [xgo_def] } qed

theorem assign_xadd: !d s. xassign (XAdd d s) d 3 (\k. WADD (k d) (k s))
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "WADD (k d) (k s) = 0" "WORD <= k d + k s"; simp [xgo_def] } qed

theorem assign_xsub: !d s. xassign (XSub d s) d 3 (\k. WSUB (k d) (k s))
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "k d = k s" "k d < k s"; simp [xgo_def] } qed

theorem assign_xand: !d s. xassign (XAnd d s) d 3 (\k. BAND (k d) (k s))
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "BAND (k d) (k s) = 0" "F"; simp [xgo_def] } qed

theorem assign_xor: !d s. xassign (XOr d s) d 3 (\k. BOR (k d) (k s))
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "BOR (k d) (k s) = 0" "F"; simp [xgo_def] } qed

theorem assign_xxor: !d s. xassign (XXor d s) d 3 (\k. BXOR (k d) (k s))
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "BXOR (k d) (k s) = 0" "F"; simp [xgo_def] } qed

theorem assign_xbyte: !d s. xassign (XByte d s) d 4 (\k. MOD (k s) 256)
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "z" "c"; simp [xgo_def] } qed

theorem assign_xhalf: !d s. xassign (XHalf d s) d 4 (\k. MOD (k s) 65536)
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "z" "c"; simp [xgo_def] } qed

theorem assign_xmov32: !d s. xassign (XMov32 d s) d 3 (\k. MOD (k s) 4294967296)
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "z" "c"; simp [xgo_def] } qed

theorem assign_xshl: !d s. xassign (XShl d s) d 4 (\k. WMUL (k d) (pow2 s))
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "WMUL (k d) (pow2 s) = 0" "MOD (DIV (k d) (pow2 (DIFF 64 s))) 2 = 1"; simp [xgo_def] } qed

theorem assign_xshr: !d s. xassign (XShr d s) d 4 (\k. DIV (k d) (pow2 s))
proof unfold [xassign_def, xtame_def]; intro; split { simp } { intro; exists "DIV (k d) (pow2 s) = 0" "MOD (DIV (k d) (pow2 (DIFF s 1))) 2 = 1"; simp [xgo_def] } qed

theorem xplus: !d s R W H r h n a b v k p Q.
  xop W H p (XPlain (XAdd d s)) /\ p + 3 < WORD /\ xvolatile d /\ k d + k s < WORD /\
  xgoal R W H r h n a b v (UPDATE k d (k d + k s)) (p + 3) Q ==>
  xgoal R W H r h n a b v k p Q
proof
  intro; apply xput "XAdd d s" "d" "3" "\k. WADD (k d) (k s)"
  { assumption } { assumption } { assumption } { apply assign_xadd }
  note eq wadd_plus "k d" "k s"; rewrite [eq]; assumption
qed

theorem xminus: !d s R W H r h n a b v k p Q.
  xop W H p (XPlain (XSub d s)) /\ p + 3 < WORD /\ xvolatile d /\ k s <= k d /\ k d < WORD /\
  xgoal R W H r h n a b v (UPDATE k d (DIFF (k d) (k s))) (p + 3) Q ==>
  xgoal R W H r h n a b v k p Q
proof
  intro; apply xput "XSub d s" "d" "3" "\k. WSUB (k d) (k s)"
  { assumption } { assumption } { assumption } { apply assign_xsub }
  note eq wsub_diff "k d" "k s"; rewrite [eq]; assumption
qed
