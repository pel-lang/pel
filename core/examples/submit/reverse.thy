define body =
  Byte 228 (Byte 3 (Byte 3 (Byte 170 (
  Byte 164 (Byte 0 (Byte 0 (Byte 180 (
  Byte 132 (Byte 4 (Byte 0 (Byte 209 (
  Byte 69 (Byte 104 (Byte 100 (Byte 56 (
  Byte 5 (Byte 104 (Byte 36 (Byte 56 (
  Byte 252 (Byte 255 (Byte 255 (Byte 23 (
  Byte 224 (Byte 3 (Byte 3 (Byte 170 (
  Byte 192 (Byte 3 (Byte 95 (Byte 214 (End))))))))))))))))))))))))))))))));

define backwards =
  Cons (Mov 4 3) (Cons (Cbz 4 20) (Cons (Subi 4 4 1) (Cons (Ldrb 5 2 4)
  (Cons (Strb 5 0 4) (Cons (Branch 18446744073709551600)
  (Cons (Mov 0 3) (Cons Ret Nil)))))));

theorem placement: !m p.
  aligned p ==> loaded body m p ==>
  installed backwards (within p (p + 32) (fetch m)) p
proof
  intro
  have decoded "!mem q. aligned q /\ loaded body mem q ==> installed backwards (fetch mem) q"
  { unfold [backwards_def, body_def]
    repeat { apply load_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, word_def, decode_def, reg_def, sext_def] } }
    intro; apply load_nil >> assumption }
  have len "size backwards = 32" { simp [backwards_def, size_def] }
  apply installed_within { apply decoded >> assumption } { arith } { arith }
qed

define copied (r:num -> num) (h:num -> num) i (m:num -> num) =
  (!j. i <= j ==> j < r 3 ==> m (r 0 + j) = h (r 2 + j)) /\
  (!x. ~(r 0 + i <= x /\ x < r 0 + r 3) ==> m x = h x);

theorem extend_copy: !r h i m.
  i < r 3 ==> copied r h (SUC i) m ==>
  copied r h i (UPDATE m (r 0 + i) (h (r 2 + i)))
proof
  intro; unfold_at h2 [copied_def]; unfold [copied_def]; split
  { intro; cases "j = i" { simp [UPDATE_def] }
    have ne "~(r 0 + j = r 0 + i)" { arith }
    rewrite [UPDATE_def, ne, select_no]; apply h2 >> arith }
  intro
  have ne "~(x = r 0 + i)" { intro; apply h4 >> arith }
  rewrite [UPDATE_def, ne, select_no]; apply h3
  intro; apply h4 >> arith
qed

theorem copy_laws: !r h m.
  r 3 < WORD ==> r 3 <= r 1 ==> copied r h 0 m ==> wanted r h (r 3) m
proof
  intro; unfold_at h1 [WORD_def]; unfold_at h3 [copied_def]; unfold [wanted_def]
  conjs >> { simp | arith | { intro; arith } | { intro; apply h3 >> arith } |
    { intro; apply h4; intro; arith } |
    { unfold [framed_def]; intro; apply h4; intro; apply h5; unfold [byte_in_def]; split >> arith } }
qed

theorem source_preserved: !r h i m.
  r 3 <= r 1 ==> separate (r 0) (r 1) (r 2) (r 3) ==>
  i < r 3 ==> copied r h (SUC i) m ==> m (r 2 + i) = h (r 2 + i)
proof
  intro; unfold_at h4 [copied_def]; apply h5; intro
  unfold_at h2 [separate_def]; cases h2 >> arith
qed

define reserved (r:num -> num) (v:num -> num) =
  v 0 = r 0 /\ v 2 = r 2 /\ v 3 = r 3 /\ (!j. 16 <= j ==> v j = r j);

define remaining f R W (r:num -> num) p h n =
  !v m z c nf vf.
    n <= r 3 ==> copied r h n m ==> reserved r v ==> v 4 = n ==>
    returns f R W (Mach v z c (p + 4) m nf vf) (promises 16 wanted r h);

theorem exhausted: !f R W r p h.
  installed backwards f p ==> p + 32 < WORD ==> asked R W r h ==>
  remaining f R W r p h 0
proof
  intro; unfold [remaining_def]; intro
  unfold_at h1 [backwards_def, installed_def, add_assoc]
  unfold_at h3 [asked_def]
  have fits "r 3 < WORD" { rewrite [WORD_def]; arith }
  have index "v 4 = 0" { assumption }
  have regs "reserved r v" { assumption }
  unfold_at regs [reserved_def]
  have length "v 3 = r 3" { assumption }
  have high "!j. 16 <= j ==> v j = r j" { assumption }
  have lr "v 30 = r 30" { apply high; arith }
  apply enter "Cbz 4 20" { assumption }
  have skip "WADD (p + 4) 20 = p + 24" { apply wadd_small >> arith }
  rewrite [go_def, index, reflexive, select_yes, skip]
  apply enter "Mov 0 3" { assumption }
  have pc "WADD (p + 24) 4 = p + 28" { apply wadd_small >> arith }
  rewrite [go_def, length, pc]
  apply enter "Ret" { assumption }
  rewrite [go_def, UPDATE_def, select_no, lr]; apply leave
  unfold [promises_def]; exists "r 3"; exists "m"; split
  { simp [observed_def, UPDATE_def]; intro; ifs >> { arith | { apply high; assumption } } }
  apply copy_laws >> assumption
qed

theorem descending: !f R W r p h i.
  installed backwards f p ==> p + 32 < WORD ==> asked R W r h ==>
  remaining f R W r p h i ==> remaining f R W r p h (SUC i)
proof
  intro; unfold [remaining_def]; intro
  have index "v 4 = SUC i" { assumption }
  have regs "reserved r v" { assumption }
  unfold_at regs [reserved_def]
  have dst "v 0 = r 0" { assumption }
  have src "v 2 = r 2" { assumption }
  have high "!j. 16 <= j ==> v j = r j" { assumption }
  unfold_at h1 [backwards_def, installed_def, add_assoc]
  unfold_at h3 [asked_def]
  have fits "r 3 < WORD" { rewrite [WORD_def]; arith }
  have nz "~(SUC i = 0)" { arith }
  have sub "WSUB (SUC i) 1 = i"
  { have minus "DIFF (SUC i) 1 = i" { apply arith_diff; arith }
    have eq "WSUB (SUC i) 1 = DIFF (SUC i) 1" { apply checked_sub >> arith }
    rewrite [eq, minus] }
  have read "R (r 2 + i)" { apply may_access "R" "r 2" "r 3" >> { assumption | arith } }
  have write "W (r 0 + i)" { apply may_access "W" "r 0" "r 1" >> { assumption | arith } }
  have source "WADD (r 2) i = r 2 + i"
    { apply at_offset "r 2" "r 3" "h" >> { assumption | arith } }
  have target "WADD (r 0) i = r 0 + i"
    { apply at_offset "r 0" "r 1" "h" >> { assumption | arith } }
  have original "m (r 2 + i) = h (r 2 + i)"
    { apply source_preserved >> { assumption | arith } }
  have small "MOD (h (r 2 + i)) 256 = h (r 2 + i)"
    { apply byte_value; apply typed_at "r 2" "r 3" >> { assumption | arith } }
  have pc8 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have pc12 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have pc16 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have pc20 "WADD (p + 16) 4 = p + 20" { apply wadd_small >> arith }
  have back "WADD (p + 20) 18446744073709551600 = p + 4"
    { apply pc_back { unfold [WORD_def]; arith } { arith } }
  apply enter "Cbz 4 20" { assumption }
  rewrite [go_def, index, nz, select_no, pc8]
  apply enter "Subi 4 4 1" { assumption }
  rewrite [go_def, index, sub, pc12]
  apply enter "Ldrb 5 2 4" { assumption }
  rewrite [go_def, UPDATE_def, select_no, select_yes, reflexive, src, source, read, original, pc16]
  apply enter "Strb 5 0 4" { assumption }
  rewrite [go_def, UPDATE_def, select_no, select_yes, reflexive, dst, target, write, small, pc20]
  apply enter "Branch 18446744073709551600" { assumption }
  rewrite [go_def, back]
  unfold_at h4 [remaining_def]; apply h4
  { arith }
  { have next "copied r h i (UPDATE m (r 0 + i) (h (r 2 + i)))" { apply extend_copy >> { assumption | arith } }
    unfold_at next [UPDATE_def]; assumption }
  { unfold [reserved_def]; conjs >> { simp [UPDATE_def] | { intro; ifs >> { arith | { apply high; assumption } } } } }
  simp [UPDATE_def]
qed

theorem run_copy: conforms asked (promises 16 wanted) body
proof
  unfold [conforms_def]; intro
  have len "extent body = 32" { rewrite [body_def, extent_def]; decide }
  unfold_at h3 [len]; unfold_at h4 [len]
  have code "installed backwards (within p (p + 32) (fetch h)) p" { apply placement >> assumption }
  have all "!i. remaining (within p (p + 32) (fetch h)) R W r p h i"
  { apply num_induct
    { apply exhausted >> assumption }
    { intro; apply descending >> assumption } }
  note start all "r 3"
  unfold_at start [remaining_def]
  unfold_at code [backwards_def, installed_def]
  rewrite [len]; apply from_returns { assumption }
  apply enter "Mov 4 3" { assumption }
  have next "WADD p 4 = p + 4" { apply wadd_small >> arith }
  rewrite [go_def, next]
  apply h7
  { arith }
  { unfold [copied_def]; split { intro; arith } { simp } }
  { unfold [reserved_def]; simp [UPDATE_def]; intro; ifs >> { arith | simp } }
  simp [UPDATE_def]
qed

theorem applies: policy body
proof
  have ok "viable asked"
  { unfold [viable_def]; exists "\i. 0"; exists "\i. 0"
    unfold [asked_def, ordinary_def, separate_def, permits_def, WORD_def]
    conjs >> { simp | arith | { intro; arith } } }
  unfold [policy_def]; split
  { unfold [callable_def, available_def]; unfold_at ok [viable_def]
    exists "r"; exists "h"; assumption }
  apply replace_contract "asked" "promises 16 wanted" "wanted"
  { apply certify { simp [entails_def] } { apply run_copy } }
  { assumption }
  { intro; assumption }
  { intro; assumption }
qed
