define pack_ptrs (r:num -> num) (v:num -> num) e i k =
  v 0 = r 0 /\ v 3 = r 0 + k /\ v 4 = r 0 + i /\ v 5 = r 0 + e /\
  (!j. 16 <= j ==> ~scratch j ==> v j = r j);

define pack_ready edit f R W r h keep rank e p post i =
  !m k v z c nf vf. i <= e ==> pack_state edit h (r 0) (r 1) keep rank m i k ==>
    framed (byte_in (r 0) (r 1)) h m ==> pack_ptrs r v e i k ==>
    returns f R W (Mach v z c p m nf vf) post;

theorem pack_fetch: !v z c p m nf vf R W a q b.
  v 4 = a ==> a + 1 < WORD ==> R a ==> m a = b ==> b < 256 ==> WADD p 4 = q ==>
  go (Ext (Ldst 0 1 8 4 2 1)) R W v z c p m nf vf =
    Mach (UPDATE (UPDATE v 4 (a + 1)) 8 b) z c q m nf vf
proof
  intro
  have ok "aok R v 4 a 1"
  { unfold [aok_def]; conjs { left; simp } { arith } { intro; have off "a + j = a" { arith }; rewrite [off]; assumption } }
  have next "WADD a 1 = a + 1" { apply wadd_small >> arith }
  have small "MOD b WORD = b" { apply within_word; unfold [WORD_def]; arith }
  have val "load 1 m a = b"
  { have first "!u n. u = SUC n ==> load u m a = m a + 256 * load n m (a + 1)" { intro; rewrite [h7, load_def] }
    have step "load 1 m a = m a + 256 * load 0 m (a + 1)" { apply first; simp }
    rewrite [step, load_def]; arith }
  rewrite [go_def, ago_def]
  simp [aaddr_def, awb_def, amem_def, pow2_num, aput_def, alim_def, aldv_def, h1, next, h6, ok, val, small]
qed

theorem pack_put: !v z c p m nf vf R W a q b.
  v 3 = a ==> a + 1 < WORD ==> W a ==> v 8 = b ==> b < WORD ==> WADD p 4 = q ==>
  go (Ext (Ldst 0 0 8 3 2 1)) R W v z c p m nf vf =
    Mach (UPDATE v 3 (a + 1)) z c q (UPDATE m a (MOD b 256)) nf vf
proof
  intro
  have ok "aok W v 3 a 1"
  { unfold [aok_def]; conjs { left; simp } { arith } { intro; have off "a + j = a" { arith }; rewrite [off]; assumption } }
  have next "WADD a 1 = a + 1" { apply wadd_small >> arith }
  have small "MOD b WORD = b" { apply within_word; assumption }
  have val "store 1 m a b = UPDATE m a (MOD b 256)"
  { have first "!u n. u = SUC n ==> store u m a b = store n (UPDATE m a (MOD b 256)) (a + 1) (DIV b 256)" { intro; rewrite [h7, store_def] }
    have step "store 1 m a b = store 0 (UPDATE m a (MOD b 256)) (a + 1) (DIV b 256)" { apply first; simp }
    rewrite [step, store_def] }
  rewrite [go_def, ago_def]
  simp [aaddr_def, awb_def, amem_def, pow2_num, aget_def, alim_def, h1, h4, next, h6, ok, val, small]
qed

define pack_edit_byte (edit:num -> num) f w u =
  !R W v z c m nf vf post b. b < 256 ==>
    (!y. y < WORD ==> MOD y 256 = edit b ==>
      returns f R W (Mach (UPDATE v 8 y) z c u m nf vf) post) ==>
    returns f R W (Mach (UPDATE v 8 b) z c w m nf vf) post;

theorem pack_edit_byte_plain: !f u. pack_edit_byte pack_plain f u u
proof
  intro; unfold [pack_edit_byte_def]; intro
  apply h2 { unfold [WORD_def]; arith } { unfold [pack_plain_def]; arith }
qed

theorem pack_edit_byte_add: !k f w u.
  k < 256 ==> f w = Addi 8 8 k ==> WADD w 4 = u ==>
  pack_edit_byte (\x. MOD (x + k) 256) f w u
proof
  intro; unfold [pack_edit_byte_def]; intro
  have get "UPDATE v 8 b 8 = b" { simp [UPDATE_def] }
  have sum "WADD b k = b + k" { apply wadd_small >> { arith | { unfold [WORD_def]; arith } } }
  have fresh "UPDATE (UPDATE v 8 b) 8 (b + k) = UPDATE v 8 (b + k)"
  { unfold [UPDATE_def]; apply ext_eq; intro; cases "x = 8" >> simp }
  apply enter "Addi 8 8 k" { assumption }
  rewrite [go_def, get, sum, h3, fresh]
  apply h5 { unfold [WORD_def]; arith } { rewrite [reflexive] }
qed

define pack_post edit r h keep rank e post =
  !m k v z c nf vf. pack_state edit h (r 0) (r 1) keep rank m e k ==>
    framed (byte_in (r 0) (r 1)) h m ==> v 0 = k ==>
    (!j. 16 <= j ==> ~scratch j ==> v j = r j) ==>
    post (Mach v z c (r 30) m nf vf);

theorem pack_answer: !edit f R W r h keep rank e post p q m k v z c nf vf.
  f p = Sub 0 3 0 ==> f q = Ret ==> WADD p 4 = q ==>
  pack_rank rank keep (r 1) ==> ordinary (r 0) (r 1) h ==>
  pack_post edit r h keep rank e post ==> pack_state edit h (r 0) (r 1) keep rank m e k ==>
  framed (byte_in (r 0) (r 1)) h m ==> pack_ptrs r v e e k ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have bound "k <= e"
  { have rank_e "k = rank e" { unfold_at h7 [pack_state_def]; assumption }
    rewrite [rank_e]; apply pack_limit "rank" "keep" "r 1" { assumption } { unfold_at h7 [pack_state_def]; assumption } }
  have less "r 0 + k < WORD" { unfold_at h5 [ordinary_def]; unfold_at h7 [pack_state_def]; arith }
  unfold_at h9 [pack_ptrs_def]
  have diff "WSUB (v 3) (v 0) = k"
  { have val "WSUB (v 3) (v 0) = DIFF (v 3) (v 0)" { apply checked_sub >> arith }
    have sum "v 3 = v 0 + DIFF (v 3) (v 0)" { apply diff_spec; arith }; arith }
  have saved "!j. 16 <= j ==> ~scratch j ==> v j = r j" { assumption }
  have ret "v 30 = r 30" { apply saved { arith } { simp [scratch_def] } }
  apply enter "Sub 0 3 0" { assumption }; rewrite [go_def, diff, h3]
  apply enter "Ret" { assumption }; simp [go_def, UPDATE_def, ret]
  apply leave
  unfold_at h6 [pack_post_def]
  apply h6 "m" "k" { assumption } { assumption } { simp } { intro; ifs >> { arith | { apply saved >> assumption } } }
qed

define pack_gate f R W post p skip emit x chosen =
  !v z c m nf vf. v 8 = x ==>
    (chosen ==> !z c nf vf. returns f R W (Mach v z c emit m nf vf) post) ==>
    (~chosen ==> !z c nf vf. returns f R W (Mach v z c skip m nf vf) post) ==>
    returns f R W (Mach v z c p m nf vf) post;

theorem pack_gate_zero: !off f R W post p skip emit x chosen.
  f p = Cbz 8 off ==> WADD p off = skip ==> WADD p 4 = emit ==>
  (chosen = ~(x = 0)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; unfold [pack_gate_def]; intro; apply enter "Cbz 8 off" { assumption }
  rewrite [go_def, h5, h2, h3]
  cases "x = 0"
  { have no "~chosen" { unfold_at h4 [h8]; simp_at h4; simp }
    rewrite [h8, reflexive, select_yes]; apply h7; assumption }
  { have yes "chosen" { rewrite [h4]; assumption }
    have off "(x = 0) = F" { simp }
    rewrite [off, select_no]; apply h6; assumption }
qed

theorem pack_emit: !edit w off f R W r h keep rank e post p q a i m k v b z c nf vf.
  f p = Ext (Ldst 0 0 8 3 2 1) ==> WADD p 4 = q ==> f q = Branch off ==> WADD q off = a ==>
  ordinary (r 0) (r 1) h ==> permits W (r 0) (r 1) ==> pack_rank rank keep (r 1) ==>
  pack_state edit h (r 0) (r 1) keep rank m i k ==> framed (byte_in (r 0) (r 1)) h m ==>
  pack_ptrs r v e i k ==> i < e ==> e <= r 1 ==> keep i ==> b = m (r 0 + i) ==> b < 256 ==>
  pack_ready edit f R W r h keep rank e a post (i + 1) ==> pack_edit_byte edit f w p ==>
  returns f R W (Mach (UPDATE (UPDATE v 4 (r 0 + i + 1)) 8 b) z c w m nf vf) post
proof
  intro
  have less "k < r 1"
  { have ki "k = rank i" { unfold_at h8 [pack_state_def]; assumption }
    have lim "rank i <= i" { apply pack_limit "rank" "keep" "r 1" >> { assumption | arith } }; arith }
  have step "pack_state edit h (r 0) (r 1) keep rank (UPDATE m (r 0 + k) (edit b)) (i + 1) (rank (i + 1))"
  { have one "pack_state edit h (r 0) (r 1) keep rank (if keep i then UPDATE m (r 0 + k) (edit (m (r 0 + i))) else m) (i + 1) (rank (i + 1))"
    { apply pack_scalar >> { assumption | arith } }
    rewrite [h14]; simp_at one [h13]; assumption }
  have next "rank (i + 1) = k + 1"
  { have before "k = rank i" { unfold_at h8 [pack_state_def]; assumption }
    have add "rank (i + 1) = rank i + (if keep i then 1 else 0)" { apply pack_next "rank" "keep" "r 1" >> { assumption | arith } }
    simp [before, add, h13] }
  have frame "framed (byte_in (r 0) (r 1)) h (UPDATE m (r 0 + k) (edit b))"
  { unfold_at h9 [framed_def]; unfold [framed_def]; intro
    have away "~(x = r 0 + k)" { intro; unfold_at h18 [byte_in_def]; apply h18 >> arith }
    have old "m x = h x" { apply h9; assumption }; simp [UPDATE_def, away, old] }
  have legal "W (r 0 + k)" { unfold_at h6 [permits_def]; apply h6; assumption }
  unfold_at h17 [pack_edit_byte_def]; apply h17 { assumption }; intro
  have done "go (Ext (Ldst 0 0 8 3 2 1)) R W (UPDATE (UPDATE v 4 (r 0 + i + 1)) 8 y) z c p m nf vf = Mach (UPDATE (UPDATE (UPDATE v 4 (r 0 + i + 1)) 8 y) 3 (r 0 + k + 1)) z c q (UPDATE m (r 0 + k) (MOD y 256)) nf vf"
  { apply pack_put { unfold_at h10 [pack_ptrs_def]; simp [UPDATE_def] } { unfold_at h5 [ordinary_def]; arith }
    { assumption } { simp [UPDATE_def] } { assumption } { assumption } }
  apply enter "Ext (Ldst 0 0 8 3 2 1)" { assumption }; rewrite [done, h19]
  apply enter "Branch off" { assumption }; rewrite [go_def, h4]
  unfold_at h16 [pack_ready_def]
  apply h16 "UPDATE m (r 0 + k) (edit b)" "rank (i + 1)" { arith } { assumption } { assumption }
  unfold_at h10 [pack_ptrs_def]; unfold [pack_ptrs_def]
  have same "!j. 16 <= j ==> ~scratch j ==> v j = r j" { assumption }
  conjs { simp [UPDATE_def] } { simp [UPDATE_def, next] >> arith } { simp [UPDATE_def] >> arith } { simp [UPDATE_def] }
  { intro; unfold [UPDATE_def]; ifs >> { arith | { apply same >> assumption } } }
qed

theorem pack_skip: !edit f R W r h keep rank e post a i m k v b z c nf vf.
  pack_rank rank keep (r 1) ==> pack_state edit h (r 0) (r 1) keep rank m i k ==>
  framed (byte_in (r 0) (r 1)) h m ==> pack_ptrs r v e i k ==>
  i < e ==> e <= r 1 ==> ~keep i ==>
  pack_ready edit f R W r h keep rank e a post (i + 1) ==>
  returns f R W (Mach (UPDATE (UPDATE v 4 (r 0 + i + 1)) 8 b) z c a m nf vf) post
proof
  intro
  have one "pack_state edit h (r 0) (r 1) keep rank (if keep i then UPDATE m (r 0 + k) (edit (m (r 0 + i))) else m) (i + 1) (rank (i + 1))"
  { apply pack_scalar >> { assumption | arith } }
  simp_at one [h7]
  have next "rank (i + 1) = k"
  { have before "k = rank i" { unfold_at h2 [pack_state_def]; assumption }
    have add "rank (i + 1) = rank i + (if keep i then 1 else 0)" { apply pack_next "rank" "keep" "r 1" >> { assumption | arith } }
    simp [before, add, h7] >> arith }
  unfold_at h8 [pack_ready_def]
  apply h8 "m" "rank (i + 1)" { arith } { assumption } { assumption }
  unfold_at h4 [pack_ptrs_def]; unfold [pack_ptrs_def]
  have same "!j. 16 <= j ==> ~scratch j ==> v j = r j" { assumption }
  conjs { simp [UPDATE_def] } { simp [UPDATE_def, next] } { simp [UPDATE_def] >> arith } { simp [UPDATE_def] }
  { intro; unfold [UPDATE_def]; ifs >> { arith | { apply same >> assumption } } }
qed

theorem pack_visit: !edit w off f R W r h keep rank e post a p q u t i m k v z c nf vf.
  f p = Ext (Ldst 0 1 8 4 2 1) ==> WADD p 4 = q ==>
  f u = Ext (Ldst 0 0 8 3 2 1) ==> WADD u 4 = t ==> f t = Branch off ==> WADD t off = a ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> permits W (r 0) (r 1) ==>
  pack_rank rank keep (r 1) ==> pack_state edit h (r 0) (r 1) keep rank m i k ==>
  framed (byte_in (r 0) (r 1)) h m ==> pack_ptrs r v e i k ==> i < e ==> e <= r 1 ==>
  pack_gate f R W post q a w (h (r 0 + i)) (keep i) ==>
  pack_ready edit f R W r h keep rank e a post (i + 1) ==> pack_edit_byte edit f w u ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have own "m (r 0 + i) = h (r 0 + i)"
  { unfold_at h11 [pack_state_def]; apply h21 { arith } { left; arith } }
  have bound "h (r 0 + i) < 256" { unfold_at h7 [ordinary_def]; apply h19; arith }
  have read "go (Ext (Ldst 0 1 8 4 2 1)) R W v z c p m nf vf = Mach (UPDATE (UPDATE v 4 (r 0 + i + 1)) 8 (h (r 0 + i))) z c q m nf vf"
  { apply pack_fetch { unfold_at h13 [pack_ptrs_def]; assumption } { unfold_at h7 [ordinary_def]; arith }
    { unfold_at h8 [permits_def]; apply h8; arith } { assumption } { assumption } { assumption } }
  apply enter "Ext (Ldst 0 1 8 4 2 1)" { assumption }; rewrite [read]
  unfold_at h16 [pack_gate_def]; apply h16 { simp [UPDATE_def] }
  { intro; apply pack_emit "edit" "w" "off" "f" "R" "W" "r" "h" "keep" "rank" "e" "post" "u" "t" "a" "i" "m" "k" "v" "h (r 0 + i)" >> { assumption | { rewrite [own] } } }
  { intro; apply pack_skip "edit" "f" "R" "W" "r" "h" "keep" "rank" "e" "post" "a" "i" "m" "k" "v" "h (r 0 + i)" >> assumption }
qed

theorem pack_tail: !edit w a b p q u t l d off back f R W r h keep rank e post.
  f a = Cmp 4 5 ==> WADD a 4 = b ==> f b = Ext (Bcond 0 off) ==> WADD b off = l ==> WADD b 4 = p ==>
  f p = Ext (Ldst 0 1 8 4 2 1) ==> WADD p 4 = q ==>
  f u = Ext (Ldst 0 0 8 3 2 1) ==> WADD u 4 = t ==> f t = Branch back ==> WADD t back = a ==>
  f l = Sub 0 3 0 ==> f d = Ret ==> WADD l 4 = d ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> permits W (r 0) (r 1) ==>
  pack_rank rank keep (r 1) ==> e <= r 1 ==> pack_post edit r h keep rank e post ==>
  (!i. i < e ==> pack_gate f R W post q a w (h (r 0 + i)) (keep i)) ==>
  pack_edit_byte edit f w u ==> !i. pack_ready edit f R W r h keep rank e a post i
proof
  intro; gen "i"; apply forward_induct "e"; intro
  unfold [pack_ready_def]; intro
  have read "v 4 = r 0 + i" { unfold_at h27 [pack_ptrs_def]; assumption }
  have limit "v 5 = r 0 + e" { unfold_at h27 [pack_ptrs_def]; assumption }
  apply enter "Cmp 4 5" { assumption }; rewrite [go_def, h2]
  apply enter "Ext (Bcond 0 off)" { assumption }
  cases "i = e"
  { have yes "v 4 = v 5" { arith }
    simp [go_def, ago_def, aholds_def, yes, h4]
    apply pack_answer "edit" "f" "R" "W" "r" "h" "keep" "rank" "e" "post" "l" "d" "m" "k" >> { assumption | { unfold_at h25 [h28]; assumption } | { unfold_at h27 [h28]; assumption } } }
  { have no "~(v 4 = v 5)" { arith }
    have go "pack_ready edit f R W r h keep rank e a post (i + 1)" { apply h23 >> arith }
    have decide "pack_gate f R W post q a w (h (r 0 + i)) (keep i)" { apply h21; arith }
    simp [go_def, ago_def, aholds_def, no, h5]
    apply pack_visit "edit" "w" "back" "f" "R" "W" "r" "h" "keep" "rank" "e" "post" "a" "p" "q" "u" "t" "i" "m" "k" >> { assumption | arith } }
qed
