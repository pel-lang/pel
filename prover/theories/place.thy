primrec placed:
  (!(h:num -> num) p. placed Nil h p <=> T) /\
  (!i c h p. placed (Cons i c) h p <=> (if i = Undefined then svc h p else fetch h p = i /\ ~svc h p) /\ placed c h (p + 4));

theorem place_nil: !mem p. aligned p /\ loaded End mem p ==> placed Nil mem p
proof intro; unfold [placed_def] qed

theorem place_word: !a b c d rest i code. understood (word a b c d) = i ==> ~(i = Undefined) ==>
  (!mem p. aligned p /\ loaded rest mem p ==> placed code mem p) ==>
  !mem p. aligned p /\ loaded (Byte a (Byte b (Byte c (Byte d rest)))) mem p ==> placed (Cons i code) mem p
proof
  intro
  have ld "loaded (Byte a (Byte b (Byte c (Byte d rest)))) mem p" { assumption }
  unfold_at ld [loaded_def, add_assoc]
  have m0 "mem p = a" { assumption }
  have m1 "mem (p + 1) = b" { assumption }
  have m2 "mem (p + 2) = c" { assumption }
  have m3 "mem (p + 3) = d" { assumption }
  have al "aligned p" { assumption }
  have fe "fetch mem p = i" { unfold [fetch_def]; rewrite [m0, m1, m2, m3]; simp [al]; assumption }
  have ns "~svc mem p"
    { intro; have sv "svc mem p" { assumption }
      have u "fetch mem p = Undefined" { apply svc_fetch; assumption }
      have ne "~(i = Undefined)" { assumption }
      have f2 "fetch mem p = i" { assumption }
      unfold_at f2 [u]
      have x "Undefined = i" { assumption }
      have y "i = Undefined" { rewrite [x] }
      absurd }
  have ne "~(i = Undefined)" { assumption }
  unfold [placed_def]; simp [ne]; conjs >> { assumption | { apply h3 { apply aligned_next; assumption } { assumption } } }
qed

theorem place_svc: !rest code. (!mem p. aligned p /\ loaded rest mem p ==> placed code mem p) ==>
  !mem p. aligned p /\ loaded (Byte 1 (Byte 0 (Byte 0 (Byte 212 rest)))) mem p ==> placed (Cons Undefined code) mem p
proof
  intro
  have ld "loaded (Byte 1 (Byte 0 (Byte 0 (Byte 212 rest)))) mem p" { assumption }
  unfold_at ld [loaded_def, add_assoc]
  have m0 "mem p = 1" { assumption }
  have m1 "mem (p + 1) = 0" { assumption }
  have m2 "mem (p + 2) = 0" { assumption }
  have m3 "mem (p + 3) = 212" { assumption }
  unfold [placed_def]; simp []; split
  { unfold [svc_def]; rewrite [m0, m1, m2, m3]; split { assumption } { simp [word_def] } }
  { apply h1 { apply aligned_next; assumption } { assumption } }
qed

theorem fetch_same4: !h h1 p. (!i. i < 4 ==> h1 (p + i) = h (p + i)) ==> fetch h1 p = fetch h p
proof
  intro
  have a0 "h1 p = (h:num -> num) p" { have t "h1 (p + 0) = (h:num -> num) (p + 0)" { apply h1; arith }; have e "p + 0 = p" { arith }; unfold_at t [e]; assumption }
  have a1 "h1 (p + 1) = (h:num -> num) (p + 1)" { apply h1; arith }
  have a2 "h1 (p + 2) = (h:num -> num) (p + 2)" { apply h1; arith }
  have a3 "h1 (p + 3) = (h:num -> num) (p + 3)" { apply h1; arith }
  unfold [fetch_def]; rewrite [a0, a1, a2, a3]
qed

theorem placed_same: !c m0 h lo hi q. placed c m0 q /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ lo <= q /\ q + size c <= hi ==> placed c h q
proof
  apply code_induct
  { intro; unfold [placed_def] }
  { intro
    have pl "placed (Cons x0 x1) m0 q" { assumption }
    unfold_at pl [placed_def]
    have sz "q + size (Cons x0 x1) <= hi" { assumption }
    unfold_at sz [size_def]
    have mm "!x. lo <= x /\ x < hi ==> h x = (m0:num -> num) x" { assumption }
    have e4 "!i. i < 4 ==> h (q + i) = (m0:num -> num) (q + i)" { intro; apply mm >> arith }
    have f4 "fetch h q = fetch m0 q" { apply fetch_same4; assumption }
    have s4 "svc h q <=> svc m0 q" { split { intro; apply svc_same "h" >> { assumption | { intro; have a "h (q + i) = (m0:num -> num) (q + i)" { apply e4; assumption }; rewrite [a] } } } { intro; apply svc_same "m0" >> assumption } }
    unfold [placed_def]; rewrite [f4, s4]; split
    { assumption }
    { apply h1 "m0" "h" "lo" "hi" "q + 4" >> { assumption | arith } } }
qed
