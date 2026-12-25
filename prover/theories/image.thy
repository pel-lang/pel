primrec join:
  (!y. join End y = y) /\
  (!b x y. join (Byte b x) y = Byte b (join x y));

theorem loaded_join: !x y mem p.
  loaded (join x y) mem p <=> loaded x mem p /\ loaded y mem (p + blen x)
proof
  apply bytes_induct
  { intro; simp [join_def, blen_def] }
  { intro; rewrite [join_def, loaded_def, blen_def, h1]
    have e "p + (blen x1 + 1) = p + 1 + blen x1" { arith }
    rewrite [e]; split >> intro >> conjs >> assumption }
qed

theorem aligned_size: !c p. aligned p ==> aligned (p + size c)
proof
  apply code_induct
  { intro; have e "p + size Nil = p" { simp }; rewrite [e]; assumption }
  { intro; rewrite [size_def]
    note a aligned_next "p"
    note b h1 "p + 4"
    have e "p + (4 + size x1) = p + 4 + size x1" { arith }
    have e2 "p + (size x1 + 4) = p + 4 + size x1" { arith }
    rewrite [e, e2]; assumption }
qed

define stub = split_word (encode (Branch 4)) End;

theorem stub_installed: !mem p. aligned p /\ loaded stub mem p ==>
  installed (Cons (Branch 4) Nil) (fetch mem) p
proof
  have e "stub = Byte 1 (Byte 0 (Byte 0 (Byte 20 End)))" { simp [stub_def, split_word_def] }
  rewrite [e]
  apply load_word { apply dec_by { simp [word_def, encode_def, vencode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { { apply trip_mov >> simp [sext_def] } | { apply trip_addi >> simp [sext_def] } | { apply trip_strx >> simp [sext_def] } | { apply trip_movz >> simp [sext_def] } | { apply trip_add >> simp [sext_def] } | { apply trip_mul >> simp [sext_def] } | { apply trip_lsr8 >> simp [sext_def] } | { apply trip_cmp >> simp [sext_def] } | { apply trip_cseteq >> simp [sext_def] } | { apply trip_csetlo >> simp [sext_def] } | { apply trip_ldrb >> simp [sext_def] } | { apply trip_strb >> simp [sext_def] } | { apply trip_subi >> simp [sext_def] } | { apply trip_subsp >> simp [sext_def] } | { apply trip_addsp >> simp [sext_def] } | { apply trip_blr >> simp [sext_def] } | { apply trip_ret >> simp [sext_def] } | { apply trip_vceq >> simp [sext_def] } | { apply trip_vmin >> simp [sext_def] } | { apply trip_vminv >> simp [sext_def] } | { apply trip_vmov >> simp [sext_def] } | { apply trip_vldr1 >> simp [sext_def] } | { apply trip_vldr4 >> simp [sext_def] } | { apply trip_vldr8 >> simp [sext_def] } | { apply trip_vldr16 >> simp [sext_def] } | { apply trip_ldrx >> simp [sext_def] } | { apply trip_adr >> simp [sext_def] } | { apply trip_cbz >> simp [sext_def] } | { apply trip_branch >> simp [sext_def] } | { apply trip_bne >> simp [sext_def] } | { apply trip_blo >> simp [sext_def] } } }
  intro; apply load_nil >> assumption
qed

theorem stub_size: blen stub = 4
proof simp [stub_def, split_word_def, blen_def] qed

theorem stub_next: !f q n M Z. installed (Cons (Branch 4) Nil) f q /\ q + 4 < WORD /\
  meets f (q + 4) n M Z ==> meets f q n M Z
proof
  intro; unfold_at h1 [installed_def]
  apply stub_meets "f" "q" "4" "q + 4"
  { assumption }
  { apply wadd_small { simp } { assumption } }
  { assumption }
qed

theorem meets_runs: !R W h p e n M Z r z w Q nf vf.
  meets (within p e (fetch h)) p n M Z /\ untouched W p e /\ fine r h /\ stack R W r n /\
  Z (safe R r n) (safe W r n) r h Q ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\
    (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~M r x ==> h1 x = h x)
proof
  intro
  have mt "meets (within p e (fetch h)) p n M Z" { assumption }
  unfold_at mt [meets_def]
  have call "!R W r z c g (Q:num -> (num -> num) -> bool) nf vf. fine r g /\ stack R W r n /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) r g Q ==> (?k z1 c1 h1 nf1 vf1. reaches (within p e (fetch h)) R W (Mach r z c p g nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = g p))" { assumption }
  obtain "?k z1 c1 h1 nf1 vf1. reaches (within p e (fetch h)) R W (Mach r z w p h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = h p)"
    { apply call >> assumption }
  exists "k" "z1" "c1" "h1" "nf1" "vf1"; conjs
  { note dyn reaches_runs "within p e (fetch h)" "R" "W" "Mach r z w p h nf vf" "Mach k z1 c1 (r 30) h1 nf1 vf1"
    apply dyn "h"
    { intro; simp }
    { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
  { assumption }
  { assumption }
  { assumption }
qed

define route_spec selr (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V (r:num -> num) h Q =
  (r selr = 0 /\ Z U V r h Q) \/ (~(r selr = 0) /\ Y U V (UPDATE r selr (DIFF (r selr) 1)) h Q);

define route_writes selr (A:(num -> num) -> num -> bool) (B:(num -> num) -> num -> bool) (r:num -> num) q =
  (r selr = 0 /\ A r q) \/ (~(r selr = 0) /\ B (UPDATE r selr (DIFF (r selr) 1)) q);

define route_code selr s f q = installed (Cons (Cbz selr 12) (Cons (Subi selr selr 1) (Cons (Branch (4 + s)) Nil))) f q;

theorem route_meets: !selr f q s n A B Z Y. selr < 16 /\
  route_code selr s f q /\ q + 12 + s < WORD /\
  meets f (q + 12) n A Z /\ meets f (q + 12 + s) n B Y ==> meets f q n (route_writes selr A B) (route_spec selr Z Y)
proof
  intro
  have code "route_code selr s f q" { assumption }
  unfold_at code [route_code_def, installed_def]
  have i1 "f q = Cbz selr 12" { assumption }
  have e2 "q + 4 + 4 = q + 8" { arith }
  have i2 "f (q + 4) = Subi selr selr 1" { assumption }
  have i3a "f (q + 4 + 4) = Branch (4 + s)" { assumption }
  unfold_at i3a [e2]
  have i3 "f (q + 8) = Branch (4 + s)" { assumption }
  have mz "meets f (q + 12) n A Z" { assumption }
  have my "meets f (q + 12 + s) n B Y" { assumption }
  unfold_at mz [meets_def]
  unfold_at my [meets_def]
  have cz "!R W r z c h (Q:num -> (num -> num) -> bool) nf vf. fine r h /\ stack R W r n /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) r h Q ==> (?k z1 c1 h1 nf1 vf1. reaches f R W (Mach r z c (q + 12) h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(A:(num -> num) -> num -> bool) r p ==> h1 p = h p))" { assumption }
  have cy "!R W r z c h (Q:num -> (num -> num) -> bool) nf vf. fine r h /\ stack R W r n /\ (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) r h Q ==> (?k z1 c1 h1 nf1 vf1. reaches f R W (Mach r z c (q + 12 + s) h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(B:(num -> num) -> num -> bool) r p ==> h1 p = h p))" { assumption }
  clear mz my
  unfold [meets_def]; intro
  have fn "fine r h" { assumption }
  have st "stack R W r n" { assumption }
  have pk "route_spec selr Z Y (safe R r n) (safe W r n) r h Q" { assumption }
  unfold_at pk [route_spec_def]
  have either "(r selr = 0 /\ Z (safe R r n) (safe W r n) r h Q) \/ (~(r selr = 0) /\ Y (safe R r n) (safe W r n) (UPDATE r selr (DIFF (r selr) 1)) h Q)" { assumption }
  have words "!y. (r:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  note source words "selr"
  cases "r selr = 0"
  { have zero "r selr = 0" { assumption }
    have zz "Z (safe R r n) (safe W r n) r h Q" { cases either { assumption } { absurd } }
    obtain "?k z1 c1 h1 nf1 vf1. reaches f R W (Mach r z c (q + 12) h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(A:(num -> num) -> num -> bool) r p ==> h1 p = h p)"
      { apply cz >> assumption }
    have w "WADD q 12 = q + 12" { apply wadd_small { simp } { arith } }
    have mem "!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(A:(num -> num) -> num -> bool) r p ==> h1 p = h p" { assumption }
    exists "k" "z1" "c1" "h1" "nf1" "vf1"; conjs
    { apply reaches_rule2; rewrite [step_def, i1, go_def, zero, w]; simp; assumption }
    { assumption } { assumption }
    { intro1; intro1; apply mem
      { assumption }
      { intro; have no "~route_writes selr A B r p" { assumption }; simp_at no [route_writes_def, zero] } } }
  { have nf "~(r selr = 0)" { assumption }
    have yy "Y (safe R r n) (safe W r n) (UPDATE r selr (DIFF (r selr) 1)) h Q" { cases either { absurd } { assumption } }
    have one "1 <= r selr" { note zo zero_or_more "r selr"; cases zo { absurd } { assumption } }
    note dd diff_spec "r selr" "1"
    have sub "WSUB (r selr) 1 = DIFF (r selr) 1" { apply wsub_small { arith } { assumption } }
    obtain "?u. u = UPDATE r selr (DIFF (r selr) 1)" { exists "UPDATE r selr (DIFF (r selr) 1)"; simp }
    have ud "u = UPDATE r selr (DIFF (r selr) 1)" { assumption }
    have back "UPDATE r selr (DIFF (r selr) 1) = u" { rewrite [ud] }
    unfold_at yy [back]
    have uo "!y. ~(y = selr) ==> u y = r y" { intro; rewrite [ud]; apply update_same; assumption }
    have u31 "u 31 = r 31" { apply uo; arith }
    have u30 "u 30 = r 30" { apply uo; arith }
    have fu "fine u h"
      { unfold_at fn [fine_def]; unfold [fine_def]; split
        { intro; cases "y = selr"
          { have e "y = selr" { assumption }; rewrite [e, ud, update_at]; arith }
          { note e uo "y"; rewrite [e]; apply words } }
        { assumption } }
    have su "stack R W u n" { unfold_at st [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
    have sf "safe R u n = safe R r n" { unfold [safe_def, u31]; simp }
    have sw "safe W u n = safe W r n" { unfold [safe_def, u31]; simp }
    have yu "Y (safe R u n) (safe W u n) u h Q" { rewrite [sf, sw]; assumption }
    obtain "?k z1 c1 h1 nf1 vf1. reaches f R W (Mach u z c (q + 12 + s) h nf vf) (Mach k z1 c1 (u 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k u /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(B:(num -> num) -> num -> bool) u p ==> h1 p = h p)"
      { apply cy >> assumption }
    have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
    have w3 "WADD (q + 8) (4 + s) = q + 12 + s" { apply wadd_small { arith } { assumption } }
    have run0 "reaches f R W (Mach u z c (q + 12 + s) h nf vf) (Mach k z1 c1 (u 30) h1 nf1 vf1)" { assumption }
    unfold_at run0 [u30]
    have ab "abi k u" { assumption }
    have mem "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(B:(num -> num) -> num -> bool) u p ==> h1 p = h p" { assumption }
    unfold_at mem [u31]
    have mem2 "!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(B:(num -> num) -> num -> bool) u p ==> h1 p = h p" { assumption }
    exists "k" "z1" "c1" "h1" "nf1" "vf1"; conjs
    { apply reaches_rule2; rewrite [step_def, i1, go_def, cond_false, w1]
      have no "r selr = 0 <=> F" { split { intro; absurd } { intro; absurd } }
      rewrite [no, cond_false]
      apply reaches_rule2; rewrite [step_def, i2, go_def, sub, back, w2]
      apply reaches_rule2; rewrite [step_def, i3, go_def, w3]
      assumption }
    { assumption }
    { unfold_at ab [abi_def]
      have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = (u:num -> num) y" { assumption }
      unfold [abi_def]; intro1; intro1
      have range "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
      have e "k y = (u:num -> num) y" { apply keep; assumption }
      have f "u y = (r:num -> num) y" { apply uo; intro; cases range >> arith }
      rewrite [e, f] }
    { intro1; intro1; apply mem2
      { assumption }
      { intro; have no "~route_writes selr A B r p" { assumption }; have yes "route_writes selr A B r p" { unfold [route_writes_def]; right; split { assumption } { rewrite [back]; assumption } }; absurd } } }
qed

define pick (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V (r:num -> num) h Q =
  (r 7 = 0 /\ Z U V r h Q) \/ (~(r 7 = 0) /\ Y U V (UPDATE r 7 (DIFF (r 7) 1)) h Q);

define pickm (A:(num -> num) -> num -> bool) (B:(num -> num) -> num -> bool) (r:num -> num) q =
  (r 7 = 0 /\ A r q) \/ (~(r 7 = 0) /\ B (UPDATE r 7 (DIFF (r 7) 1)) q);

define selector s f q = installed (Cons (Cbz 7 12) (Cons (Subi 7 7 1) (Cons (Branch (4 + s)) Nil))) f q;

theorem pick_meets: !f q s n A B Z Y.
  selector s f q /\ q + 12 + s < WORD /\
  meets f (q + 12) n A Z /\ meets f (q + 12 + s) n B Y ==> meets f q n (pickm A B) (pick Z Y)
proof
  intro
  have z "pick Z Y = route_spec 7 Z Y" { ext; ext; ext; ext; ext; simp [pick_def, route_spec_def] }
  have m "pickm A B = route_writes 7 A B" { ext; ext; simp [pickm_def, route_writes_def] }
  rewrite [m, z]
  apply route_meets "7" "f" "q" "s" >> { assumption | simp | { unfold [route_code_def]; have i "selector s f q" { assumption }; unfold_at i [selector_def]; assumption } }
qed

define pick8 (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (Y:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V (r:num -> num) h Q =
  (r 8 = 0 /\ Z U V r h Q) \/ (~(r 8 = 0) /\ Y U V (UPDATE r 8 (DIFF (r 8) 1)) h Q);

define pickm8 (A:(num -> num) -> num -> bool) (B:(num -> num) -> num -> bool) (r:num -> num) q =
  (r 8 = 0 /\ A r q) \/ (~(r 8 = 0) /\ B (UPDATE r 8 (DIFF (r 8) 1)) q);

define selector8 s f q = installed (Cons (Cbz 8 12) (Cons (Subi 8 8 1) (Cons (Branch (4 + s)) Nil))) f q;

theorem pick8_meets: !f q s n A B Z Y.
  selector8 s f q /\ q + 12 + s < WORD /\
  meets f (q + 12) n A Z /\ meets f (q + 12 + s) n B Y ==> meets f q n (pickm8 A B) (pick8 Z Y)
proof
  intro
  have z "pick8 Z Y = route_spec 8 Z Y" { ext; ext; ext; ext; ext; simp [pick8_def, route_spec_def] }
  have m "pickm8 A B = route_writes 8 A B" { ext; ext; simp [pickm8_def, route_writes_def] }
  rewrite [m, z]
  apply route_meets "8" "f" "q" "s" >> { assumption | simp | { unfold [route_code_def]; have i "selector8 s f q" { assumption }; unfold_at i [selector8_def]; assumption } }
qed

theorem meets_runs_ro: !R W h p e n M Z r z w Q nf vf.
  meets (within p e (fetch h)) p n M Z /\ untouched W p e /\ fine r h /\ stack R W r n /\
  Z (safe R r n) (safe W r n) r h Q /\ (!r x. ~M r x) ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\
    (!x. ~(r 31 <= x + n /\ x < r 31) ==> h1 x = h x)
proof
  intro
  have no "!r x. ~(M:(num -> num) -> num -> bool) r x" { assumption }
  note run meets_runs "R" "W" "h" "p" "e" "n" "M" "Z" "r" "z" "w" "Q" "nf" "vf"
  obtain "?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x)"
    { apply run >> assumption }
  have fr "!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x" { assumption }
  exists "k" "z1" "w1" "h1" "nf1" "vf1"; conjs
  { assumption } { assumption } { assumption }
  { intro1; intro1; apply fr { assumption } { apply no } }
qed

theorem meets_runs_in: !R W h p e n M Z r z w Q lo hi nf vf.
  meets (within p e (fetch h)) p n M Z /\ untouched W p e /\ fine r h /\ stack R W r n /\
  Z (safe R r n) (safe W r n) r h Q /\ (!x. M r x ==> lo <= x /\ x < hi) ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\
    (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(lo <= x /\ x < hi) ==> h1 x = h x)
proof
  intro
  have rg "!x. (M:(num -> num) -> num -> bool) r x ==> lo <= x /\ x < hi" { assumption }
  note run meets_runs "R" "W" "h" "p" "e" "n" "M" "Z" "r" "z" "w" "Q" "nf" "vf"
  obtain "?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x)"
    { apply run >> assumption }
  have fr "!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x" { assumption }
  exists "k" "z1" "w1" "h1" "nf1" "vf1"; conjs
  { assumption } { assumption } { assumption }
  { intro1; intro1; apply fr
    { assumption }
    { intro; have in "lo <= x /\ x < hi" { apply rg; assumption }; absurd } }
qed

theorem meets_runs_in2: !R W h p e n M Z r z w Q lo hi lo2 hi2 nf vf.
  meets (within p e (fetch h)) p n M Z /\ untouched W p e /\ fine r h /\ stack R W r n /\
  Z (safe R r n) (safe W r n) r h Q /\ (!x. M r x ==> (lo <= x /\ x < hi) \/ (lo2 <= x /\ x < hi2)) ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\
    (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(lo <= x /\ x < hi) /\ ~(lo2 <= x /\ x < hi2) ==> h1 x = h x)
proof
  intro
  have rg "!x. (M:(num -> num) -> num -> bool) r x ==> (lo <= x /\ x < hi) \/ (lo2 <= x /\ x < hi2)" { assumption }
  note run meets_runs "R" "W" "h" "p" "e" "n" "M" "Z" "r" "z" "w" "Q" "nf" "vf"
  obtain "?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x)"
    { apply run >> assumption }
  have fr "!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x" { assumption }
  exists "k" "z1" "w1" "h1" "nf1" "vf1"; conjs
  { assumption } { assumption } { assumption }
  { intro1; intro1; apply fr
    { assumption }
    { intro; have in "(lo <= x /\ x < hi) \/ (lo2 <= x /\ x < hi2)" { apply rg; assumption }
      cases in
      { have y "lo <= x /\ x < hi" { split >> assumption }; absurd }
      { have y "lo2 <= x /\ x < hi2" { split >> assumption }; absurd } } }
qed

theorem pickm_stop: !A B (g:num -> num) q. pickm A B g q /\ g 7 = 0 ==> A g q
proof
  intro; have z "(g:num -> num) 7 = 0" { assumption }
  have p "((g:num -> num) 7 = 0 /\ A g q) \/ (~(g 7 = 0) /\ B (UPDATE g 7 (DIFF (g 7) 1)) q)" { have t "pickm A B g q" { assumption }; unfold_at t [pickm_def]; assumption }
  cases p { assumption } { have t "~((g:num -> num) 7 = 0)" { assumption }; absurd }
qed

theorem pickm_skip: !A B (g:num -> num) q c. pickm A B g q /\ g 7 = c + 1 ==> B (UPDATE g 7 c) q
proof
  intro; have z "(g:num -> num) 7 = c + 1" { assumption }
  have p "((g:num -> num) 7 = 0 /\ A g q) \/ (~(g 7 = 0) /\ B (UPDATE g 7 (DIFF (g 7) 1)) q)" { have t "pickm A B g q" { assumption }; unfold_at t [pickm_def]; assumption }
  have d0 "DIFF (c + 1) 1 = c" { have o "1 <= c + 1" { arith }; note e diff_spec "c + 1" "1"; have f "c + 1 = 1 + DIFF (c + 1) 1" { apply e; assumption }; arith }
  have d "DIFF ((g:num -> num) 7) 1 = c" { rewrite [z, d0] }
  cases p { have t "(g:num -> num) 7 = 0" { assumption }; arith }
    { have t "(B:(num -> num) -> num -> bool) (UPDATE g 7 (DIFF (g 7) 1)) q" { assumption }; have e "UPDATE g 7 c = UPDATE g 7 (DIFF ((g:num -> num) 7) 1)" { rewrite [d] }; rewrite [e]; assumption }
qed

define grows (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) =
  !U V U1 V1 r h Q. Z U V r h Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h Q;

theorem readq_grow: !U U1 h b n g. readq U h b n g /\ (!q. U q ==> U1 q) ==> readq U1 h b n g
proof
  intro
  have t "readq U h b n g" { assumption }
  unfold_at t [readq_def]
  unfold [readq_def]
  auto
qed

theorem reads_grow: !U U1 h b n g. reads U h b n g /\ (!q. U q ==> U1 q) ==> reads U1 h b n g
proof
  intro
  have t "reads U h b n g" { assumption }
  unfold_at t [reads_def]
  unfold [reads_def]
  auto
qed

theorem reads_sq: !U h b n g. reads U h b n g ==> reads U h b n (sq_at (sq_of n g))
proof
  intro
  have t "reads U h b n g" { assumption }
  unfold_at t [reads_def]
  unfold [reads_def]
  split { assumption }
  { intro; have e "sq_at (sq_of n g) i = g i" { apply sq_at_of; assumption }; rewrite [e]; auto }
qed

theorem readq_sq: !U h b n g. readq U h b n g ==> readq U h b n (sq_at (sq_of n g))
proof
  intro
  have t "readq U h b n g" { assumption }
  unfold_at t [readq_def]
  unfold [readq_def]
  conjs { assumption } { assumption }
  { intro; have e "sq_at (sq_of n g) i = g i" { apply sq_at_of; assumption }; rewrite [e]; auto }
qed

theorem meets_deeper: !f q n m (M:(num -> num) -> num -> bool) Z. meets f q n M Z /\ n <= m /\ grows Z ==> meets f q m M Z
proof
  intro
  have mt "meets f q n (M:(num -> num) -> num -> bool) Z" { assumption }
  have gz "grows Z" { assumption }
  have nm "n <= m" { assumption }
  have gw "!U V U1 V1 r h (Q:num -> (num -> num) -> bool). Z U V r h Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h Q"
    { have t "grows Z" { assumption }; unfold_at t [grows_def]; assumption }
  have mw "!R W r z c h (Q:num -> (num -> num) -> bool) nf vf. fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==> ?k z1 c1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = h p)"
    { have t "meets f q n (M:(num -> num) -> num -> bool) Z" { assumption }; unfold_at t [meets_def]; assumption }
  unfold [meets_def]
  intro
  have sm "stack R W r m" { assumption }
  unfold_at sm [stack_def]
  have sn "stack R W r n" { unfold [stack_def]; auto }
  have zn "Z (safe R r n) (safe W r n) r h (Q:num -> (num -> num) -> bool)"
    { apply gw "safe R r m" "safe W r m" >> { assumption | auto [safe_def] } }
  obtain "?k z1 c1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ (Q:num -> (num -> num) -> bool) (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p)"
    { apply mw >> assumption }
  exists "k" "z1" "c1" "h1" "nf1" "vf1"
  conjs >> assumption | { intro1; intro; have fr "!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p" { assumption }; apply fr; auto }
qed

theorem stub_back: !f q s n M Z. installed (Cons (Branch (BACK s)) Nil) f (q + s) /\ s <= WORD /\ q < WORD /\
  meets f q n M Z ==> meets f (q + s) n M Z
proof
  intro; unfold_at h1 [installed_def]
  apply stub_meets "f" "q + s" "BACK s" "q"
  { assumption }
  { apply wadd_back >> { arith | assumption } }
  { assumption }
qed

theorem meets_never: !f q n (M:(num -> num) -> num -> bool) Z. (!U V r h (Q:num -> (num -> num) -> bool). ~Z U V r h Q) ==> meets f q n M Z
proof
  intro; unfold [meets_def]; intro
  have z "Z (safe R r n) (safe W r n) r h (Q:num -> (num -> num) -> bool)" { assumption }
  have nf "~Z (safe R r n) (safe W r n) r h (Q:num -> (num -> num) -> bool)" { apply h1 }
  absurd
qed

theorem meets_narrow: !f q n (M:(num -> num) -> num -> bool) Z Y. meets f q n M Z /\
  (!U V r h (Q:num -> (num -> num) -> bool). Y U V r h Q ==> Z U V r h Q) ==> meets f q n M Y
proof
  intro
  unfold_at h1 [meets_def]
  unfold [meets_def]; intro
  have z "Z (safe R r n) (safe W r n) r h (Q:num -> (num -> num) -> bool)" { apply h2; assumption }
  apply h1 >> assumption
qed

theorem meets_rec: !f q s a (M:(num -> num) -> num -> bool) (Z:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool).
  (!U V r h (Q:num -> (num -> num) -> bool). ~Z 0 U V r h Q) /\
  (!d n. meets f (q + s) n M (Z d) ==> meets f q (a + n) M (Z (SUC d))) /\
  installed (Cons (Branch (BACK s)) Nil) f (q + s) /\ s <= WORD /\ q < WORD ==>
  !d. meets f q (d * a) M (Z d)
proof
  intro; gen "d"
  apply num_induct
  { simp [mult_def]; apply meets_never; assumption }
  { intro
    have b "meets f (q + s) (n * a) M (Z n)" { apply stub_back >> assumption }
    simp [mult_def]
    apply h2; assumption }
qed

theorem meets_rec2: !f q s a n0 (M:(num -> num) -> num -> bool) (Z:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (M1:(num -> num) -> num -> bool) (Z1:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool).
  (!U V r h (Q:num -> (num -> num) -> bool). ~Z 0 U V r h Q) /\
  (!d n. meets f (q + s) n M1 (Z1 d) ==> meets f q (a + n) M (Z (SUC d))) /\
  (!d n. n0 <= n ==> meets f q n M (Z d) ==> meets f (q + s) n M1 (Z1 d)) ==>
  !d. meets f q (n0 + d * a) M (Z d)
proof
  intro; gen "d"
  apply num_induct
  { apply meets_never; assumption }
  { intro
    have b "meets f (q + s) (n0 + n * a) M1 (Z1 n)" { apply h3 { arith } { assumption } }
    have c "meets f q (a + (n0 + n * a)) M (Z (SUC n))" { apply h2; assumption }
    simp [mult_def]
    have e "n0 + (a + n * a) = a + (n0 + n * a)" { arith }
    rewrite [e]; assumption }
qed

theorem meets_rec3: !f q s a e n0 (M:(num -> num) -> num -> bool) (Z:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (M1:(num -> num) -> num -> bool) (Z1:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool).
  (!U V r h (Q:num -> (num -> num) -> bool). ~Z 0 U V r h Q) /\
  (!d n. meets f (q + s) n M1 (Z1 d) ==> meets f q (a + n) M (Z (SUC d))) /\
  (!d n. n0 <= n ==> meets f q n M (Z d) ==> meets f (q + s) (n + e) M1 (Z1 d)) ==>
  !d. meets f q (n0 + d * (a + e)) M (Z d)
proof
  intro; gen "d"
  apply num_induct
  { apply meets_never; assumption }
  { intro
    have b "meets f (q + s) (n0 + n * (a + e) + e) M1 (Z1 n)" { apply h3 { arith } { assumption } }
    have c "meets f q (a + (n0 + n * (a + e) + e)) M (Z (SUC n))" { apply h2; assumption }
    simp [mult_def]
    have e1 "n0 + (a + e + n * (a + e)) = a + (n0 + n * (a + e) + e)" { arith }
    rewrite [e1]; assumption }
qed

theorem meets_kid: !f q p n m (M:(num -> num) -> num -> bool) (Z:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (M1:(num -> num) -> num -> bool) (Z1:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool).
  (!U V r h (Q:num -> (num -> num) -> bool). ~Z1 0 U V r h Q) /\
  (!d U V r h (Q:num -> (num -> num) -> bool). Z d U V r h Q ==> Z (SUC d) U V r h Q) /\
  (!d. meets f q n M (Z d) ==> meets f p m M1 (Z1 (SUC d))) ==>
  !d. meets f q n M (Z d) ==> meets f p m M1 (Z1 d)
proof
  intro
  have all "!k. meets f q n M (Z k) ==> meets f p m M1 (Z1 k)"
    { apply num_induct
      { intro; apply meets_never; assumption }
      { intro; intro
        have small "meets f q n M (Z n')"
          { apply meets_narrow "f" "q" "n" "M" "Z (SUC n')" { assumption } { apply h2 } }
        apply h3; assumption } }
  apply all; assumption
qed
