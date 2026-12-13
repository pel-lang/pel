define xtext W H p x = loaded x H p /\ p + blen x < WORD /\ untouched W p (p + blen x);

theorem xtext_bound: !W H p x. xtext W H p x ==> p + blen x < WORD
proof unfold [xtext_def]; intro; assumption qed

theorem xtext_loaded: !W H p x h. xtext W H p x /\ xsame W H h ==> loaded x h p
proof
  unfold [xtext_def, xsame_def, untouched_def]
  intro
  have same "!q. p <= q /\ q < p + blen x ==> h q = H q"
  { intro; apply h4; apply h3 >> assumption }
  have keep "!y (mem:num -> num) (g:num -> num) a. loaded y mem a /\ (!i. a <= i /\ i < a + blen y ==> g i = mem i) ==> loaded y g a"
  { apply bytes_induct
    { intro; simp [loaded_def] }
    { intro
      have ld "loaded (Byte x0 x1) mem a" { assumption }
      unfold_at ld [loaded_def]
      have eq "!i. a <= i /\ i < a + blen (Byte x0 x1) ==> (g:num -> num) i = mem i" { assumption }
      unfold_at eq [blen_def]
      have stable "!i. a <= i /\ i < a + (blen x1 + 1) ==> (g:num -> num) i = mem i" { assumption }
      unfold [loaded_def]; split
      { have e "(g:num -> num) a = mem a" { apply stable >> arith }; rewrite [e]; assumption }
      { apply h5 "mem" "g" "a + 1" { assumption } { intro; apply stable >> arith } } } }
  apply keep "x" "H" "h" "p" >> assumption
qed

theorem xjoin_size: !x y. blen (join x y) = blen x + blen y
proof
  apply bytes_induct
  { intro; simp [join_def, blen_def] }
  { intro; rewrite [join_def, blen_def, h1]; arith }
qed

theorem xtext_join: !W H p x y.
  xtext W H p (join x y) <=> xtext W H p x /\ xtext W H (p + blen x) y
proof
  unfold [xtext_def, loaded_join, xjoin_size, untouched_def]
  intro; split
  { intro; conjs
    { assumption } { arith } { intro; apply h4 "q" { arith } { arith } { assumption } }
    { assumption } { arith } { intro; apply h4 "q" { arith } { arith } { assumption } } }
  { intro; conjs
    { assumption } { assumption } { arith }
    { intro; cases "q < p + blen x" { apply h3 "q" { arith } { arith } { assumption } } { apply h6 "q" { arith } { arith } { assumption } } } }
qed

theorem xleaf: !x R W H p P E.
  xtext W H p x /\
  (!h r z c nf vf. loaded x h p /\ p + blen x < WORD /\ fine r h /\ r 4 + 8 < WORD /\
    (!j. j < 8 ==> R (r 4 + j)) /\ xsame W H h /\ P r ==>
    ?u. xreaches R W (Mach r z c p h nf vf) u /\
    E r (regs u 0) /\ memory u = h /\ mpc u = load 8 h (r 4) /\ regs u 4 = r 4 + 8 /\
    regs u 3 = r 3 /\ regs u 5 = r 5 /\ regs u 12 = r 12 /\
    regs u 13 = r 13 /\ regs u 14 = r 14 /\ regs u 15 = r 15) ==>
    xproc R W H p 0 P E
proof
  intro; unfold [xproc_def]; intro
  note loaded_x xtext_loaded "W" "H" "p" "x" "h"
  note bound xtext_bound "W" "H" "p" "x"
  unfold_at h4 [xstack_def]
  use h2 "h" "r" "z" "c" "nf" "vf"
  exists "u"; split
  { apply xreaches_lift; assumption }
  { unfold [xexit_def, xpres_def]; conjs
    { assumption } { simp [xwrites_def] } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
    { apply xreaches_fine "R" "W" "Mach r z c p h nf vf" { assumption } { simp [fines_def] } } }
qed

theorem xsame_bytes: !W H h b n.
  xsame W H h /\ (!i. i < n ==> ~W (b + i)) ==>
  sq_of n (\i. h (b + i)) = sq_of n (\i. H (b + i))
proof
  unfold [xsame_def]; intro; apply sq_of_cong
  intro; apply h1; apply h2; assumption
qed

theorem xsame_words: !W H h b n.
  xsame W H h /\ (!i. b <= i /\ i < b + 8 * n ==> ~W i) ==>
  sq_of n (\i. load 8 h (b + 8 * i)) = sq_of n (\i. load 8 H (b + 8 * i))
proof
  unfold [xsame_def]; intro; apply sq_of_cong
  intro; apply load_same; intro; apply h1; apply h2 >> arith
qed

theorem xsite_forward: !d W H p q.
  xop W H p (XCall d) /\ p + 5 + d = q /\ q < WORD ==> xsite W H p q
proof
  intro; unfold [xsite_def]; exists "d"; split { assumption } { apply wadd_small >> assumption }
qed

theorem xrun: !P E R W h p n r z c nf vf.
  xproc R W h p n P E /\ fine r h /\ xstack R W (r 4) n /\ P r ==>
  ?u. xtrail R W (Mach r z c p h nf vf) u /\
    E r (regs u 0) /\ xwrites (r 4) n h (memory u) /\ mpc u = load 8 h (r 4) /\ regs u 4 = r 4 + 8 /\
    regs u 3 = r 3 /\ regs u 5 = r 5 /\ regs u 12 = r 12 /\
    regs u 13 = r 13 /\ regs u 14 = r 14 /\ regs u 15 = r 15
proof
  unfold [xproc_def, xexit_def, xpres_def]; intro
  have same "xsame W h h" { simp [xsame_def] }
  use h1 "r" "h" "z" "c" "nf" "vf"
  exists "u"; conjs >> assumption
qed
