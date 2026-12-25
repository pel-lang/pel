define svc (h:num -> num) p = (aligned p /\ word (h p) (h (p + 1)) (h (p + 2)) (h (p + 3)) = 3556769793);

theorem svc_stops: decode 3556769793 = Undefined
proof
  unfold [decode_def]; simp
qed

theorem svc_fetch: !h p. svc h p ==> fetch h p = Undefined
proof
  intro; unfold_at h1 [svc_def]
  have a "aligned p" { assumption }
  unfold [fetch_def]; simp [a, h2, understood_def, svc_stops]
qed

theorem svc_stuck: !R W r z c p h nf vf. svc h p ==> dstep (Mach r z c p h nf vf) R W = Mach r z c p h nf vf
proof
  intro
  have fu "fetch h p = Undefined" { apply svc_fetch; assumption }
  rewrite [dstep_def, fu, go_def]
qed

theorem svc_same: !h h1 p. (!i. i < 4 ==> h1 (p + i) = h (p + i)) ==> svc h p ==> svc h1 p
proof
  intro; unfold_at h2 [svc_def]; unfold [svc_def]
  have e0 "h1 p = h p" { have e "h1 (p + 0) = h (p + 0)" { apply h1; arith }; simp_at e []; assumption }
  have e1 "h1 (p + 1) = h (p + 1)" { apply h1; arith }
  have e2 "h1 (p + 2) = h (p + 2)" { apply h1; arith }
  have e3 "h1 (p + 3) = h (p + 3)" { apply h1; arith }
  rewrite [e0, e1, e2, e3]; split >> assumption
qed

theorem runs_fine: !R W s t. runs R W s t ==> fines s ==> fines t
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply h1
    use mach_cases "s"
    have fs "fines s" { assumption }
    unfold_at fs [h3, fines_def]
    rewrite [h3, dstep_def]; apply go_fine { apply tame_fetch } { assumption } }
qed

theorem upd_small: !(k:num -> num) d v. v < WORD ==> (!y. k y < WORD) ==> !y. UPDATE k d v y < WORD
proof intro; unfold [UPDATE_def]; cases "y = (d:num)" >> simp qed

theorem start_conv: !R W p e (h0:num -> num) s t.
  untouched W p e ==> reaches (within p e (fetch h0)) R W s t ==> (!q. ~W q ==> memory s q = h0 q) ==> runs R W s t
proof
  intro
  note dyn reaches_runs "within p e (fetch h0)" "R" "W" "s" "t"
  apply dyn "h0" >> { assumption | { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
qed

primrec lay:
  lay Nil = End /\
  (!i c. lay (Cons i c) = split_word (if i = Undefined then 3556769793 else encode i) (lay c));

theorem loaded_kept: !x (mem:num -> num) (mem1:num -> num) p.
  loaded x mem p /\ (!q. p <= q /\ q < p + blen x ==> mem1 q = mem q) ==> loaded x mem1 p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  { intro
    have ld "loaded (Byte x0 x1) mem p" { assumption }
    unfold_at ld [loaded_def]
    have same "!q. p <= q /\ q < p + blen (Byte x0 x1) ==> (mem1:num -> num) q = mem q" { assumption }
    unfold_at same [blen_def]
    have same2 "!q. p <= q /\ q < p + (blen x1 + 1) ==> (mem1:num -> num) q = mem q" { assumption }
    unfold [loaded_def]; split
    { have e "(mem1:num -> num) p = mem p" { apply same2 >> arith }; rewrite [e]; assumption }
    { apply h1 "mem" "mem1" "p + 1" { assumption } { intro; apply same2 >> arith } } }
qed

theorem aligned_far: !p n. aligned p ==> aligned (p + 4 * n)
proof
  intro; unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + n"; arith
qed
