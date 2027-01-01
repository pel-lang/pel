theorem pack_edit_vector: !op key (g:num -> num) raw a.
  ordinary a 64 raw ==> (!b. b < 256 ==> g b < 256) ==>
  (!v i. i < 16 ==> lane_at 0 (op v key) i 0 = g (lane_at 0 v i 0)) ==>
  !o. o + 16 <= 64 ==>
  vall (op (load 16 raw (a + o)) key) = vall (load 16 (\j. g (raw j)) (a + o))
proof
  intro
  have mapped "ordinary a 64 (\j. g (raw j))"
  { unfold_at h1 [ordinary_def]; unfold [ordinary_def]; split { assumption }
    intro; apply h2; apply h5; assumption }
  ext; unfold [vall_def]; cases "x < 16"
  { have source "lane_at 0 (load 16 raw (a + o)) x 0 = raw (a + (o + x))" { apply lane_get "a" "64" >> { assumption | arith } }
    have result "lane_at 0 (load 16 (\j. g (raw j)) (a + o)) x 0 = g (raw (a + (o + x)))"
    { apply lane_get "a" "64" "\j. g (raw j)" "o" "o + x" "x" >> { assumption | arith } }
    have byte "lane_at 0 (op (load 16 raw (a + o)) key) x 0 = lane_at 0 (load 16 (\j. g (raw j)) (a + o)) x 0"
    { note step h3 "load 16 raw (a + o)" "x"; rewrite [result, step, source] }
    unfold_at byte [look_byte]; simp }
  { simp }
qed

theorem pack_edit_write: !v u d x. d < 4 ==> pack_fixed v u ==> pack_fixed v (setv u d x)
proof intro; apply pack_vec { assumption } { left; arith } { arith } qed

theorem pack_edit_rows: !ins op s key (g:num -> num) raw a f p R W v z c h nf vf post.
  mask_compare ins op ==>
  f p = ins 0 0 s ==> f (p + 4) = ins 1 1 s ==> f (p + 8) = ins 2 2 s ==> f (p + 12) = ins 3 3 s ==>
  p + 16 < WORD ==> pack_input v raw a ==> ordinary a 64 raw ==>
  4 <= s ==> vget v s = vall key ==>
  (!b. b < 256 ==> g b < 256) ==>
  (!x i. i < 16 ==> lane_at 0 (op x key) i 0 = g (lane_at 0 x i 0)) ==>
  (!u. pack_input u (\j. g (raw j)) a ==> pack_fixed v u ==> (!j. 4 <= j ==> vget u j = vget v j) ==>
    returns f R W (Mach u z c (p + 16) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro; unfold_at h1 [mask_compare_def]; unfold_at h7 [pack_input_def]
  have row "!o. o + 16 <= 64 ==> vall (op (load 16 raw (a + o)) key) = vall (load 16 (\j. g (raw j)) (a + o))"
  { apply pack_edit_vector >> assumption }
  have first "vall (op (load 16 raw a) key) = vall (load 16 (\j. g (raw j)) a)"
  { have zero "vall (op (load 16 raw (a + 0)) key) = vall (load 16 (\j. g (raw j)) (a + 0))" { apply row; arith }
    unfold_at zero [add_zero]; assumption }
  have outside "0 < s /\ 1 < s /\ 2 < s" { conjs >> arith }
  cases outside
  apply h1 "0" "0" "s" "load 16 raw a" "key" "p + 4"
  { assumption } { apply wadd_small >> arith } { assumption } { assumption }
  apply h1 "1" "1" "s" "load 16 raw (a + 16)" "key" "p + 8"
  { assumption } { apply wadd_small >> arith } { simp [vget_above] } { simp [vget_above] }
  apply h1 "2" "2" "s" "load 16 raw (a + 32)" "key" "p + 12"
  { assumption } { apply wadd_small >> arith } { simp [vget_above] } { simp [vget_above] }
  apply h1 "3" "3" "s" "load 16 raw (a + 48)" "key" "p + 16"
  { assumption } { apply wadd_small >> arith } { simp [vget_above] } { simp [vget_above] }
  apply h13
  { unfold [pack_input_def]; simp [vget_below, vget_own, first, row] }
  { repeat { apply pack_edit_write { arith } }; apply pack_same }
  { intro; have high "0 < j /\ 1 < j /\ 2 < j /\ 3 < j" { conjs >> arith }
    cases high; simp [vget_above] }
qed

theorem pack_edit_add_step: mask_compare (\d n m. Wide (Wthree 0 16 0 d n m)) (\x y. lane_add 0 x y 0)
proof
  unfold [mask_compare_def]; intro
  apply step_three "0" "16" "0" "d" "n" "m" "1" "16" "\x y. x + y" "a" "b" "lane_add 0 a b 0" "q"
  >> { assumption | simp [pow2_num] | arith | { intro; simp [wthree_def] } |
    { unfold [lane_add_def]; rewrite [pow2_zero] } }
qed

define pack_edit_add_code f p =
  f p = Wide (Wthree 0 16 0 0 0 20) /\ f (p + 4) = Wide (Wthree 0 16 0 1 1 20) /\
  f (p + 8) = Wide (Wthree 0 16 0 2 2 20) /\ f (p + 12) = Wide (Wthree 0 16 0 3 3 20);

theorem pack_edit_add: !raw a k f p R W v z c h nf vf post.
  pack_edit_add_code f p ==> p + 16 < WORD ==> pack_input v raw a ==> ordinary a 64 raw ==>
  k < 256 ==> vget v 20 = vall (lane_spread 0 k 0 0) ==>
  (!u. pack_input u (\j. MOD (raw j + k) 256) a ==> pack_fixed v u ==> (!j. 4 <= j ==> vget u j = vget v j) ==>
    returns f R W (Mach u z c (p + 16) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro; unfold_at h1 [pack_edit_add_code_def]
  apply pack_edit_rows "\d n m. Wide (Wthree 0 16 0 d n m)" "\x y. lane_add 0 x y 0" "20" "lane_spread 0 k 0 0" "\b. MOD (b + k) 256" "raw" "a"
  >> { assumption | apply pack_edit_add_step | arith | { intro; arith } |
    { intro
      have key "lane_at 0 (lane_spread 0 k 0 0) i 0 = k" { apply block_splat >> assumption }
      have sum "lane_at 0 (lane_add 0 x (lane_spread 0 k 0 0) 0) i 0 = MOD (lane_at 0 x i 0 + lane_at 0 (lane_spread 0 k 0 0) i 0) 256"
      { apply at_add "0" "1" "256" >> { simp [pow2_num] | arith } }
      rewrite [sum, key] } }
qed

define pack_edit_rule edit P f p q =
  !raw a R W v z c h nf vf post.
  pack_input v raw a ==> ordinary a 64 raw ==> P (vget v 20) ==>
  (!u. pack_input u (\j. edit (raw j)) a ==> pack_fixed v u ==>
    (!j. 4 <= j ==> vget u j = vget v j) ==>
    returns f R W (Mach u z c q h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post;

theorem pack_edit_none: !f p. pack_edit_rule pack_plain (\v. T) f p p
proof
  intro; unfold [pack_edit_rule_def]; intro
  have same "(\j. pack_plain (raw j)) = raw" { apply ext_eq; intro; simp [pack_plain_def] }
  apply h3 "v" { rewrite [same]; assumption } { apply pack_same } { simp }
qed

theorem pack_edit_plus: !k f p.
  pack_edit_add_code f p ==> p + 16 < WORD ==> k < 256 ==>
  pack_edit_rule (\x. MOD (x + k) 256) (\v. v = vall (lane_spread 0 k 0 0)) f p (p + 16)
proof
  intro; unfold [pack_edit_rule_def]; intro
  apply pack_edit_add "raw" "a" "k" >> assumption
qed

theorem pack_edit_limited: !edit. (!x. edit x < 256) ==> ~(edit = pack_plain)
proof
  intro; note bound h1 "256"; unfold_at bound [h2, pack_plain_def]; arith
qed

define pack_seed P f p q =
  !R W v z c h nf vf post r key e t.
  pack_line (\x. T) r v key e 0 0 t ==>
  (!u. pack_line P r u key e 0 0 t ==> returns f R W (Mach u z c q h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post;

theorem pack_seed_none: !f p. pack_seed (\x. T) f p p
proof intro; unfold [pack_seed_def]; intro; apply h2; assumption qed

theorem pack_seed_splat: !k f p.
  f p = Wide (Wconst 1 0 14 k 20) ==> p + 4 < WORD ==> k < 256 ==>
  pack_seed (\x. x = vall (lane_spread 0 k 0 0)) f p (p + 4)
proof
  intro; unfold [pack_seed_def]; intro
  apply setup_byte "20" "k" "p + 4" { assumption } { apply setup_pc >> arith } { assumption }
  apply h5
  unfold_at h4 [pack_line_def, pack_ptrs_def, pack_tables_def]
  unfold [pack_line_def, pack_ptrs_def, pack_tables_def]
  conjs >> { assumption | simp [setup_scalar, setup_lookup] |
    { intro; have old "setv v 20 (vall (lane_spread 0 k 0 0)) j = v j"
      { apply setup_saved >> { arith | assumption } }
      rewrite [old]; apply h9 >> assumption } }
qed
