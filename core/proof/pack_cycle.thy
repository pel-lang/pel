define pack_cycle edit P f R W r h keep rank key e b p post i =
  !t m v z c nf vf. i + 64 + t = b ==> pack_state edit h (r 0) (r 1) keep rank m i (rank i) ==>
    framed (byte_in (r 0) (r 1)) h m ==> pack_line P r v key e i (rank i) t ==>
    returns f R W (Mach v z c p m nf vf) post;

define pack_cycle_code edit P span f p d test =
  pack_block_code edit P span f p d test /\ f (p + 240 + span) = Ext (AddI 1 1 1 1 1 64) /\
  pack_retry f (p + 244 + span) p /\ (!x. x < 256 ==> edit x < 256);

theorem pack_progress: !edit P span r h keep rank key e b i t f R W p m post.
  f (p + 240 + span) = Ext (AddI 1 1 1 1 1 64) ==> pack_retry f (p + 244 + span) p ==>
  p + 248 + span < WORD ==> i + 64 + t = b ==> b <= e ==> e <= r 1 ==> rank e = rank (r 1) ==>
  r 1 < WORD ==> pack_last edit f R W r h keep rank post (p + 248 + span) ==>
  pack_state edit h (r 0) (r 1) keep rank m (i + 64) (rank (i + 64)) ==>
  framed (byte_in (r 0) (r 1)) h m ==>
  (i < b ==> pack_cycle edit P f R W r h keep rank key e b p post (i + 64)) ==>
  pack_end P f R W r key e (i + 64) (rank (i + 64)) t (p + 240 + span) m post
proof
  intro; unfold [pack_end_def]; intro
  apply pack_advance "f" "R" "W" "v" "z" "c" "p + 240 + span" "m" "nf" "vf" "post" "p" "t"
    { assumption } { have pc "p + 240 + span + 4 = p + 244 + span" { arith }; rewrite [pc]; assumption }
    { arith } { unfold_at h13 [pack_line_def]; assumption } { arith }
  { intro
    have rest "t = 64 + DIFF t 64" { apply diff_spec; assumption }
    have loop "pack_cycle edit P f R W r h keep rank key e b p post (i + 64)" { apply h12; arith }
    unfold_at loop [pack_cycle_def]
    apply h15 "DIFF t 64" { arith } { assumption } { assumption } { apply pack_line_rest "P" "r" "v" "key" "e" "i + 64" "rank (i + 64)" "t"; assumption } }
  { intro
    have tail "pack_ready edit f R W r h keep rank e (p + 248 + span) post (i + 64)"
    { unfold_at h9 [pack_last_def]; apply h9 >> assumption }
    have pc "p + 240 + span + 8 = p + 248 + span" { arith }
    have line "pack_line P r (UPDATE v 1 x) key e (i + 64) (rank (i + 64)) x"
    { apply pack_line_rest "P" "r" "v" "key" "e" "i + 64" "rank (i + 64)" "t"; assumption }
    rewrite [pc]; unfold_at tail [pack_ready_def]
    apply h15 "m" "rank (i + 64)" { arith } { assumption } { assumption } { unfold_at line [pack_line_def]; assumption } }
qed

theorem pack_group: !edit P span f R W r h keep rank key e b p post d test.
  pack_cycle_code edit P span f p d test ==> p + 248 + span < WORD ==> d + 16 < WORD ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> permits W (r 0) (r 1) ==>
  pack_rank rank keep (r 1) ==> key < 256 ==> (!j. j < r 1 ==> keep j = test (h (r 0 + j)) key) ==>
  b <= e ==> e <= r 1 ==> rank e = rank (r 1) ==> rank b + 8 <= rank (r 1) ==>
  pack_last edit f R W r h keep rank post (p + 248 + span) ==>
  !i. pack_cycle edit P f R W r h keep rank key e b p post i
proof
  intro; gen "i"; apply forward_induct "b"; intro
  unfold [pack_cycle_def]; intro
  have limit "r 1 < WORD" { unfold_at h4 [ordinary_def]; arith }
  have safe "rank (i + 64) + 8 <= rank (r 1)"
  { have bound "rank (i + 64) <= rank b /\ rank b + (i + 64) <= rank (i + 64) + b"
    { apply pack_bounds "b" "rank" "keep" "r 1" "i + 64" { assumption } { arith } { arith } }
    cases bound; arith }
  unfold_at h1 [pack_cycle_code_def]
  apply pack_block_step "edit" "P" "span" "r" "h" "keep" "rank" "i" "key" "e" "t" "d" "test"
    { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption }
    { assumption } { assumption } { arith } { assumption } { assumption }
  intro
  have inside "i + 64 <= r 1" { arith }
  use selector_step64 "edit" "h" "r 0" "r 1" "keep" "rank" "m" "i" "rank i" "mask"
  apply pack_progress "edit" "P" "span" "r" "h" "keep" "rank" "key" "e" "b" "i" "t" >>
    { assumption | { intro; apply h15 >> arith } }
qed

define pack_table_code f p =
  f p = Movz 10 513 /\
  f (p + 4) = Ext (Movw 1 3 10 1 2052) /\
  f (p + 8) = Wide (Wdup 4 31 10) /\
  f (p + 12) = Ext (Movw 1 2 13 2 34952) /\
  f (p + 16) = Ext (Movw 1 3 13 3 34952) /\
  f (p + 20) = Wide (Wdup 8 30 13) /\
  f (p + 24) = Wide (Wconst 1 0 14 15 29) /\
  f (p + 28) = Wide (Wconst 1 0 14 8 28) /\
  f (p + 32) = Ext (LogI 1 1 9 31 0 5 48) /\
  f (p + 36) = Movz 13 0 /\
  f (p + 40) = Wide (Wdup 8 23 13) /\
  f (p + 44) = Movz 13 4112 /\
  f (p + 48) = Wide (Wput 8 23 13) /\
  f (p + 52) = Movz 13 25940 /\
  f (p + 56) = Ext (Movw 1 3 13 1 30308) /\
  f (p + 60) = Ext (Movw 1 3 13 2 30036) /\
  f (p + 64) = Ext (Movw 1 3 13 3 30580) /\
  f (p + 68) = Wide (Wdup 8 24 13) /\
  f (p + 72) = Movz 13 8481 /\
  f (p + 76) = Ext (Movw 1 3 13 1 8224) /\
  f (p + 80) = Ext (Movw 1 3 13 2 4112) /\
  f (p + 84) = Wide (Wdup 8 25 13) /\
  f (p + 88) = Movz 13 12850 /\
  f (p + 92) = Ext (Movw 1 3 13 1 12850) /\
  f (p + 96) = Ext (Movw 1 3 13 2 12593) /\
  f (p + 100) = Ext (Movw 1 3 13 3 12336) /\
  f (p + 104) = Wide (Wput 8 25 13) /\
  f (p + 108) = Movz 13 30582 /\
  f (p + 112) = Ext (Movw 1 3 13 1 30583) /\
  f (p + 116) = Ext (Movw 1 3 13 2 30583) /\
  f (p + 120) = Ext (Movw 1 3 13 3 30583) /\
  f (p + 124) = Wide (Wdup 8 26 13);

theorem pack_prepare: !edit P init r h keep rank key e b k p f R W v z c nf vf post.
  pack_table_code f p ==> p + 128 < WORD ==> pack_rank rank keep (r 1) ==>
  pack_cursor r v key e b k ==>
  pack_cycle edit P f R W r h keep rank key e b (p + 128 + init) post 0 ==>
  64 <= b ==> pack_seed P f (p + 128) (p + 128 + init) ==>
  returns f R W (Mach (UPDATE v 1 (DIFF b 64)) z c p h nf vf) post
proof
  intro; unfold_at h1 [pack_table_code_def]
  have size "b = 64 + DIFF b 64" { apply diff_spec; assumption }
  have zero "rank 0 = 0" { unfold_at h3 [pack_rank_def]; assumption }
  have frame "framed (byte_in (r 0) (r 1)) h h" { unfold [framed_def]; simp }
  apply pack_setup >> { assumption | { intro
  unfold_at h7 [pack_seed_def]
  apply h7 "R" "W" "u" "z" "c" "h" "nf" "vf" "post" "r" "key" "e" "DIFF b 64"
  { unfold_at h4 [pack_cursor_def, pack_ptrs_def]; unfold [pack_line_def, pack_ptrs_def]
    conjs >> { assumption | simp [h41, UPDATE_def] | simp [h40, h41, vget_upd] |
      { intro; have eq "u j = UPDATE v 1 (DIFF b 64) j" { apply h42 >> assumption }
        simp [eq, setup_late]; apply h46 >> assumption } } }
  intro; unfold_at h5 [pack_cycle_def]
  apply h5 "DIFF b 64" { arith } { rewrite [zero]; apply pack_init; assumption } { assumption } { rewrite [zero]; assumption } } }
qed

theorem pack_launch_run: !edit P init span f R W r h keep rank key post p d test.
  f (p + 32) = Subi 1 1 64 ==> pack_table_code f (p + 36) ==> pack_cycle_code edit P span f (p + 164 + init) d test ==>
  p + 412 + (init + span) < WORD ==> d + 16 < WORD ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> permits W (r 0) (r 1) ==>
  pack_rank rank keep (r 1) ==> key < 256 ==> (!j. j < r 1 ==> keep j = test (h (r 0 + j)) key) ==>
  pack_last edit f R W r h keep rank post (p + 412 + (init + span)) ==>
  pack_seed P f (p + 164) (p + 164 + init) ==>
  pack_launch f R W r h keep rank key post (p + 32)
proof
  intro; unfold [pack_launch_def]; intro
  have pc "p + 36 + 128 = p + 164" { arith }
  have end "p + 164 + init + 248 + span = p + 412 + (init + span)" { arith }
  have start "v 1 = b" { unfold_at h19 [pack_cursor_def]; assumption }
  have val "b = 64 + DIFF b 64" { apply diff_spec; assumption }
  apply pack_decrement "64" "DIFF b 64" "p + 32" "p + 36"
    { assumption } { apply setup_pc >> arith } { arith } { unfold_at h6 [ordinary_def]; arith }
  apply pack_prepare "edit" "P" "init" "r" "h" "keep" "rank" "key" "e" "b" "k"
    { assumption } { arith } { assumption } { assumption }
    { rewrite [pc]
      apply pack_group "edit" "P" "span" "f" "R" "W" "r" "h" "keep" "rank" "key" "e" "b" "p + 164 + init" "post" "d" "test" >>
        { assumption | arith | { rewrite [end]; assumption } } }
    { assumption } { rewrite [pc]; assumption }
qed

define pack_last_code f p u =
  ?off back. f p = Cmp 4 5 /\ f (p + 4) = Ext (Bcond 0 off) /\ WADD (p + 4) off = u + 8 /\
    f (p + 8) = Ext (Ldst 0 1 8 4 2 1) /\ f u = Ext (Ldst 0 0 8 3 2 1) /\
    f (u + 4) = Branch back /\ WADD (u + 4) back = p /\ f (u + 8) = Sub 0 3 0 /\ f (u + 12) = Ret;

theorem pack_last_run: !edit w f R W r h keep rank post p u.
  pack_last_code f p u ==> p + 12 < WORD ==> u + 12 < WORD ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> permits W (r 0) (r 1) ==>
  pack_rank rank keep (r 1) ==> pack_post edit r h keep rank (r 1) post ==>
  (!i. i < r 1 ==> pack_gate f R W post (p + 12) p w (h (r 0 + i)) (keep i)) ==>
  pack_edit_byte edit f w u ==>
  pack_last edit f R W r h keep rank post p
proof
  intro; unfold [pack_last_def]; intro
  have done "pack_post edit r h keep rank e post" { apply pack_shorten >> assumption }
  unfold_at h1 [pack_last_code_def]
  apply pack_tail "edit" "w" "p" "p + 4" "p + 8" "p + 12" "u" "u + 4" "u + 8" "u + 12" "off" "back" >>
    { assumption | { apply setup_pc >> arith } | { intro; apply h9; arith } }
qed

define pack_probe_rule f a b key test =
  !R W r h keep post. ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==>
    (!j. j < r 1 ==> keep j = test (h (r 0 + j)) key) ==>
    pack_look f R W r h key keep a b post;

define pack_gate_rule f p u key test =
  !R W post x. x < 256 ==> pack_gate f R W post (p + 12) p u x (test x key);

define pack_layout edit P init span w f s p d u key test =
  ?off back. f s = Mov 3 0 /\ f (s + 4) = Mov 4 0 /\ f (s + 8) = Add 5 0 1 /\
    f (s + 12) = Ext (AddI 1 1 1 31 1 80) /\ f (s + 16) = Blo off /\
    f (s + 20) = Wide (Wconst 1 0 14 key 27) /\ f (s + 24) = Movz 7 8 /\
    WADD (s + 16) off = p + 412 + (init + span) /\ f (s + 28) = Subi 1 1 16 /\
    pack_probe_rule f (s + 28 + 4) p key test /\
    pack_budget_code (init + span) f p back /\ WADD (p + 24) back = s + 28 /\
    f (p + 32) = Subi 1 1 64 /\ pack_table_code f (p + 36) /\
    pack_cycle_code edit P span f (p + 164 + init) d test /\ pack_last_code f (p + 412 + (init + span)) u /\
    pack_gate_rule f (p + 412 + (init + span)) w key test /\
    pack_edit_byte edit f w u /\ pack_seed P f (p + 164) (p + 164 + init);

theorem pack_byte_bound: !h base n j.
  ordinary base n h ==> j < n ==> h (base + j) < 256
proof
  intro; unfold_at h1 [ordinary_def]
  apply h3; assumption
qed

theorem pack_final: !edit P init span w f s p d u key test keep rank R W r z c h nf vf post.
  pack_layout edit P init span w f s p d u key test ==> s + 32 < WORD ==> p + 424 + (init + span) < WORD ==>
  d + 16 < WORD ==> u + 12 < WORD ==> key < 256 ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> permits W (r 0) (r 1) ==>
  pack_rank rank keep (r 1) ==> (!j. j < r 1 ==> keep j = test (h (r 0 + j)) key) ==>
  pack_post edit r h keep rank (r 1) post ==>
  returns f R W (Mach r z c s h nf vf) post
proof
  intro; unfold_at h1 [pack_layout_def]
  have top "r 0 + r 1 < WORD" { unfold_at h7 [ordinary_def]; assumption }
  have probe "pack_look f R W r h key keep (s + 28 + 4) p post"
  { unfold_at h21 [pack_probe_rule_def]; apply h21 >> assumption }
  have tail "pack_last edit f R W r h keep rank post (p + 412 + (init + span))"
  { apply pack_last_run "edit" "w" "f" "R" "W" "r" "h" "keep" "rank" "post" "p + 412 + (init + span)" "u"
      { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
    { intro; have chosen "keep i = test (h (r 0 + i)) key" { apply h11; assumption }
    rewrite [chosen]; unfold_at h28 [pack_gate_rule_def]
    apply h28; unfold_at h7 [ordinary_def]; apply h7; assumption } { assumption } }
  have launch "pack_launch f R W r h keep rank key post (p + 32)"
  { apply pack_launch_run "edit" "P" "init" "span" "f" "R" "W" "r" "h" "keep" "rank" "key" "post" "p" "d" "test" >>
      { assumption | arith } }
  apply pack_begin "f" "R" "W" "r" "z" "c" "s" "h" "nf" "vf" "post" "key" "off" "p + 412 + (init + span)"
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
    { arith } { assumption } { assumption } { assumption }
  { intro; apply pack_bypass "edit" "f" "R" "W" "r" "h" "keep" "rank" "post" "p + 412 + (init + span)" "r 1" >>
      { assumption | arith } }
  { intro; apply pack_scan_loop "edit" "init + span" "f" "R" "W" "r" "h" "keep" "rank" "key" "post" "p" "s + 28" "back" >>
      { assumption | arith } }
qed

theorem pack_read_inverse: !op drop f a b key test.
  pack_probe_test op drop ==> (!x k. test x k = ~(drop x k)) ==>
  f a = Vector (Vldr 16 0 0 1) ==> f (a + 4) = op ==>
  f (a + 8) = Wide (Wnot 1 1) ==> f (a + 12) = Wide (Wadds 0 1 1) ==>
  f (a + 16) = Wide (Wfmovw 8 1) ==> a + 20 = b ==> b < WORD ==> key < 256 ==>
  pack_probe_rule f a b key test
proof
  intro; unfold [pack_probe_rule_def]; intro
  apply pack_look_inverse "op" "drop" >>
    { assumption | { intro; simp [h13, h2] } }
qed

theorem pack_read_equal: !f a b key.
  f a = Vector (Vldr 16 0 0 1) ==> f (a + 4) = Vector (Vceq 1 0 27) ==>
  f (a + 8) = Wide (Wadds 0 1 1) ==> f (a + 12) = Wide (Wfmovw 8 1) ==>
  a + 16 = b ==> b < WORD ==> key < 256 ==> pack_probe_rule f a b key (=)
proof
  intro; unfold [pack_probe_rule_def]; intro; apply pack_look_equal >> assumption
qed
