define pack_output edit r h keep rank k m =
  k = rank (r 1) /\ k <= r 1 /\
  (!i. i < r 1 ==> keep i ==> m (r 0 + rank i) = edit (h (r 0 + i))) /\
  (!i. k <= i ==> i < r 1 ==> m (r 0 + i) = h (r 0 + i)) /\
  framed (byte_in (r 0) (r 1)) h m;

theorem pack_certificate: !edit r h keep rank law.
  pack_rank rank keep (r 1) ==>
  (!k m. pack_output edit r h keep rank k m ==> law r h k m) ==>
  pack_post edit r h keep rank (r 1) (promises 16 law r h)
proof
  intro; unfold [pack_post_def]; intro
  unfold [promises_def]; exists "k"; exists "m"; split
  { unfold [observed_def]; conjs >> { assumption | simp } }
  apply h2; unfold [pack_output_def]
  use pack_finish "edit" "h" "r 0" "r 1" "keep" "rank" "m" "k"
  conjs { assumption } { assumption }
  { intro; use h9 "i"; assumption }
  { assumption }
  { assumption }
qed

theorem pack_shorten: !edit r h keep rank post e.
  pack_rank rank keep (r 1) ==> pack_post edit r h keep rank (r 1) post ==>
  e <= r 1 ==> rank e = rank (r 1) ==> pack_post edit r h keep rank e post
proof
  intro; unfold_at h2 [pack_post_def]; unfold [pack_post_def]; intro
  apply h2 "m" "k"
    { apply pack_suffix "edit" "h" "r 0" "r 1" "keep" "rank" "m" "e" "k" >> assumption }
    { assumption } { assumption } { assumption }
qed

define pack_cursor (r:num -> num) v key e i k =
  pack_ptrs r v e 0 0 /\ v 1 = i /\ v 7 = k /\
  vget v 27 = vall (lane_spread 0 key 0 0);

define pack_first f R W r h key p post =
  !v z c nf vf. pack_cursor r v key (r 1) (r 1) 8 ==>
  returns f R W (Mach v z c p h nf vf) post;

theorem pack_begin: !f R W r z c p h nf vf post key off t.
  f p = Mov 3 0 ==> f (p + 4) = Mov 4 0 ==> f (p + 8) = Add 5 0 1 ==>
  f (p + 12) = Ext (AddI 1 1 1 31 1 80) ==> f (p + 16) = Blo off ==>
  f (p + 20) = Wide (Wconst 1 0 14 key 27) ==> f (p + 24) = Movz 7 8 ==>
  p + 28 < WORD ==> WADD (p + 16) off = t ==> key < 256 ==> r 0 + r 1 < WORD ==>
  (!v z c nf vf. r 1 < 80 ==> pack_ptrs r v (r 1) 0 0 ==>
    returns f R W (Mach v z c t h nf vf) post) ==>
  (80 <= r 1 ==> pack_first f R W r h key (p + 28) post) ==>
  returns f R W (Mach r z c p h nf vf) post
proof
  intro
  have a "WADD p 4 = p + 4" { apply setup_pc >> arith }
  have b "WADD (p + 4) 4 = p + 8" { apply setup_pc >> arith }
  have d "WADD (p + 8) 4 = p + 12" { apply setup_pc >> arith }
  have e "WADD (p + 16) 4 = p + 20" { apply setup_pc >> arith }
  have end "WADD (r 0) (r 1) = r 0 + r 1" { apply wadd_small >> arith }
  apply enter "Mov 3 0" { assumption }; rewrite [go_def, a]
  apply enter "Mov 4 0" { assumption }; simp [go_def, b, UPDATE_def]
  apply enter "Add 5 0 1" { assumption }; simp [go_def, d, UPDATE_def, end]
  apply step_compare_small "1" "1" "r 1" "80" "p + 16"
    { assumption }
    { simp [agetsp_def, aget_def, UPDATE_def, alim_def]; apply within_word; arith }
    { simp [alim_def]; arith } { simp [alim_def, WORD_def] } { apply setup_pc >> arith }
  intro; apply enter "Blo off" { assumption }
  cases "80 <= r 1"
  { simp [go_def, h15, e]
    apply setup_byte "27" "key" "p + 24" { assumption } { apply setup_pc >> arith } { assumption }
    apply setup_movz "7" "8" "p + 28" { assumption } { apply setup_pc >> arith }
    have run "pack_first f R W r h key (p + 28) post" { apply h13; assumption }
    unfold_at run [pack_first_def]; apply h16; unfold [pack_cursor_def, pack_ptrs_def]
    conjs >> { simp [vget_upd, vget_own] | simp [setup_scalar, UPDATE_def] | { intro; simp [setup_late, setup_saved]; ifs >> arith } } }
  { simp [go_def, h15, h9]
    apply h12 { arith }; unfold [pack_ptrs_def]
    conjs >> { simp [UPDATE_def] | { intro; ifs >> arith } } }
qed

define pack_look f R W r h key keep p q post =
  !j v z c nf vf. j + 16 <= r 1 ==> v 0 = r 0 ==> v 1 = j ==>
    vget v 27 = vall (lane_spread 0 key 0 0) ==>
    (!u. pack_fixed (UPDATE v 8 (MOD (wall 1 (+) (\i. if keep (j + i) then 255 else 0)) 256)) u ==>
      returns f R W (Mach u z c q h nf vf) post) ==>
    returns f R W (Mach v z c p h nf vf) post;

theorem pack_look_inverse: !op test f R W r h key keep p q post.
  pack_probe_test op test ==>
  f p = Vector (Vldr 16 0 0 1) ==> f (p + 4) = op ==>
  f (p + 8) = Wide (Wnot 1 1) ==> f (p + 12) = Wide (Wadds 0 1 1) ==>
  f (p + 16) = Wide (Wfmovw 8 1) ==> p + 20 = q ==> q < WORD ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> key < 256 ==>
  (!i. i < r 1 ==> keep i = ~(test (h (r 0 + i)) key)) ==>
  pack_look f R W r h key keep p q post
proof
  intro; unfold [pack_look_def]; intro
  apply pack_probe_invert "op" "test" "r 0" "r 1" "j" "key" "keep" >>
    { assumption | arith | { rewrite [h7]; assumption } }
qed

theorem pack_look_equal: !f R W r h key keep p q post.
  f p = Vector (Vldr 16 0 0 1) ==> f (p + 4) = Vector (Vceq 1 0 27) ==>
  f (p + 8) = Wide (Wadds 0 1 1) ==> f (p + 12) = Wide (Wfmovw 8 1) ==>
  p + 16 = q ==> q < WORD ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> key < 256 ==>
  (!i. i < r 1 ==> keep i = (h (r 0 + i) = key)) ==>
  pack_look f R W r h key keep p q post
proof
  intro; unfold [pack_look_def]; intro
  apply pack_probe_equal "r 0" "r 1" "j" "key" "keep" >>
    { assumption | arith | { rewrite [h5]; assumption } }
qed

theorem pack_decrement: !n j p q f R W v z c m nf vf post.
  f p = Subi 1 1 n ==> WADD p 4 = q ==> v 1 = j + n ==> v 1 < WORD ==>
  returns f R W (Mach (UPDATE v 1 j) z c q m nf vf) post ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have raw "WSUB (v 1) n = DIFF (v 1) n" { apply checked_sub >> arith }
  have less "DIFF (v 1) n = j" { apply arith_diff; arith }
  apply enter "Subi 1 1 n" { assumption }; rewrite [go_def, raw, less, h2]; assumption
qed

theorem pack_cursor_probe: !r v key e i k y x u.
  pack_cursor r v key e i k ==>
  pack_fixed (UPDATE (UPDATE v 1 y) 8 x) u ==>
  pack_cursor r u key e y k
proof
  intro; unfold_at h1 [pack_cursor_def]; unfold_at h1 [pack_ptrs_def]
  unfold_at h2 [pack_fixed_def]
  unfold [pack_cursor_def, pack_ptrs_def]
  have match "!t. t < 64 ==> u t = UPDATE (UPDATE v 1 y) 8 x t" { assumption }
  conjs
  { have value "u 0 = v 0" { simp [match, UPDATE_def] }; arith }
  { have value "u 3 = v 3" { simp [match, UPDATE_def] }; arith }
  { have value "u 4 = v 4" { simp [match, UPDATE_def] }; arith }
  { have value "u 5 = v 5" { simp [match, UPDATE_def] }; arith }
  { intro
    have eq "u j = UPDATE (UPDATE v 1 y) 8 x j" { apply h10 >> assumption }
    simp [eq, setup_late]; apply h9 >> assumption }
  { simp [match, UPDATE_def] }
  { simp [match, UPDATE_def] }
  { simp [h11, vget_upd] }
qed

theorem pack_cursor_step: !r v key e j k u a b.
  pack_cursor r v key e j k ==> u 1 = j ==> u 5 = r 0 + a ==> u 7 = b ==>
  (!t. ~(t = 5) ==> ~(t = 7) ==> ~(t = 8) ==> u t = v t) ==>
  vget u 27 = vget v 27 ==> pack_cursor r u key a j b
proof
  intro; unfold_at h1 [pack_cursor_def]; unfold_at h1 [pack_ptrs_def]
  unfold [pack_cursor_def, pack_ptrs_def]
  conjs >> { assumption | simp [h5, h6] |
    { intro; have eq "u j' = v j'" { apply h5 >> arith }; rewrite [eq]; apply h13 >> assumption } }
qed

define pack_last edit f R W r h keep rank post p =
  !e. e <= r 1 ==> rank e = rank (r 1) ==>
    !i. pack_ready edit f R W r h keep rank e p post i;

define pack_launch f R W r h keep rank key post p =
  !b e k v z c nf vf. 64 <= b ==> b <= e ==> e <= r 1 ==> rank e = rank (r 1) ==>
    rank b + 8 <= rank (r 1) ==> pack_cursor r v key e b k ==>
    returns f R W (Mach v z c p h nf vf) post;

theorem pack_bypass: !edit f R W r h keep rank post p e v z c nf vf.
  pack_last edit f R W r h keep rank post p ==> pack_rank rank keep (r 1) ==>
  e <= r 1 ==> rank e = rank (r 1) ==> pack_ptrs r v e 0 0 ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro; unfold_at h1 [pack_last_def]
  have after "pack_ready edit f R W r h keep rank e p post 0" { apply h1 >> assumption }
  unfold_at after [pack_ready_def]
  apply h6 "h" "0" { arith } { apply pack_init; assumption } { unfold [framed_def]; simp } { assumption }
qed

define pack_reverse f R W r h keep rank key post q i =
  !e k v z c nf vf. 80 <= i ==> pack_scan rank (r 1) i e k ==> pack_cursor r v key e i k ==>
    returns f R W (Mach v z c q h nf vf) post;

theorem pack_reverse_step: !edit pad f R W r h keep rank key post p q back j.
  pack_budget_code pad f p back ==> WADD (p + 24) back = q ==> p + 412 + pad < WORD ==>
  f q = Subi 1 1 16 ==> q + 4 < WORD ==> pack_look f R W r h key keep (q + 4) p post ==>
  r 0 + r 1 < WORD ==> pack_rank rank keep (r 1) ==>
  pack_last edit f R W r h keep rank post (p + 412 + pad) ==> pack_launch f R W r h keep rank key post (p + 32) ==>
  pack_reverse f R W r h keep rank key post q j ==>
  pack_reverse f R W r h keep rank key post q (j + 16)
proof
  intro; unfold [pack_reverse_def]; intro
  have live "j + 16 <= r 1 /\ e <= r 1 /\ rank e = rank (r 1)"
  { unfold_at h13 [pack_scan_def]; conjs >> { assumption | arith } }
  cases live
  have regs "v 0 = r 0 /\ v 1 = j + 16 /\ vget v 27 = vall (lane_spread 0 key 0 0)"
  { unfold_at h14 [pack_cursor_def, pack_ptrs_def]; conjs >> assumption }
  cases regs
  apply pack_decrement "16" "j" "q" "q + 4"
    { assumption } { apply setup_pc >> arith } { assumption } { arith }
  unfold_at h6 [pack_look_def]
  apply h6 "j" { assumption } { simp [UPDATE_def] } { simp [UPDATE_def] } { simp [vget_upd] }
  intro
  have current "pack_cursor r u key e j k"
  { apply pack_cursor_probe "r" "v" "key" "e" "j + 16" "k" "j" "MOD (wall 1 (+) (\i. if keep (j + i) then 255 else 0)) 256" >> assumption }
  have values "u 1 = j /\ u 5 = r 0 + e /\ u 7 = k"
  { unfold_at current [pack_cursor_def, pack_ptrs_def]; conjs >> assumption }
  cases values
  apply pack_budget "pad" "f" "R" "W" "u" "z" "c" "p" "h" "nf" "vf" "post" "r 0" "r 1" "rank" "keep" "j" "e" "k" "q" "back"
    { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption }
    { assumption } { assumption } { assumption } { apply pack_probe_value "UPDATE v 1 j"; assumption }
  { intro; unfold_at h10 [pack_launch_def]
    apply h10 "j" "e" "u' 7" { arith } { arith } { assumption } { assumption } { assumption }
    apply pack_cursor_step "r" "u" "key" "e" "j" "k" >> { assumption | simp } }
  { intro; unfold_at h11 [pack_reverse_def]
    apply h11 "a" "b" { assumption } { assumption }
    apply pack_cursor_step "r" "u" "key" "e" "j" "k" >> assumption }
  { intro; have after "pack_cursor r u' key a j b"
    { apply pack_cursor_step "r" "u" "key" "e" "j" "k" >> assumption }
    have valid "a <= r 1 /\ rank a = rank (r 1)"
    { have scan "pack_scan rank (r 1) j a b" { assumption }; unfold_at scan [pack_scan_def]; split >> assumption }
    cases valid; apply pack_bypass "edit" "f" "R" "W" "r" "h" "keep" "rank" "post" "p + 412 + pad" "a"
      { assumption } { assumption } { assumption } { assumption }
    unfold_at after [pack_cursor_def]; assumption }
qed

theorem pack_scan_loop: !edit pad f R W r h keep rank key post p q back.
  pack_budget_code pad f p back ==> WADD (p + 24) back = q ==> p + 412 + pad < WORD ==>
  f q = Subi 1 1 16 ==> q + 4 < WORD ==> pack_look f R W r h key keep (q + 4) p post ==>
  r 0 + r 1 < WORD ==> pack_rank rank keep (r 1) ==>
  pack_last edit f R W r h keep rank post (p + 412 + pad) ==> pack_launch f R W r h keep rank key post (p + 32) ==>
  80 <= r 1 ==> pack_first f R W r h key q post
proof
  intro
  have loop "!i. pack_reverse f R W r h keep rank key post q i"
  { apply wf_induct; intro
    cases "80 <= n"
    { obtain bound "?j. n = j + 16"
      { have eq "n = 16 + DIFF n 16" { apply diff_spec; arith }; exists "DIFF n 16"; arith }
      have earlier "pack_reverse f R W r h keep rank key post q j" { apply h12; arith }
      rewrite [bound]
      apply pack_reverse_step "edit" "pad" "f" "R" "W" "r" "h" "keep" "rank" "key" "post" "p" "q" "back" >> assumption }
    unfold [pack_reverse_def]; intro; arith }
  unfold [pack_first_def]; intro; unfold_at loop [pack_reverse_def]
  apply h13 "r 1" "r 1" "8" { assumption } { apply pack_scan_init } { assumption }
qed
