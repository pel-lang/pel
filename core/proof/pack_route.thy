define pack_line P r v key e i k t =
  pack_ptrs r v e i k /\ v 1 = t /\
  vget v 27 = vall (lane_spread 0 key 0 0) /\ pack_tables v /\ P (vget v 20);

theorem pack_line_fixed: !P v r u key e i k t.
  pack_line P r v key e i k t ==> pack_fixed v u ==> pack_line P r u key e i k t
proof
  intro; unfold_at h1 [pack_line_def]; unfold [pack_line_def]
  have tables "pack_tables u" { apply pack_mixed_tables "v" >> assumption }
  unfold_at h2 [pack_fixed_def]; unfold_at h1 [pack_ptrs_def]; unfold [pack_ptrs_def]
  conjs >> { assumption | simp [h2, h8] |
    { intro; have eq "u j = v j" { apply h7 >> assumption }; rewrite [eq]; apply h12 >> assumption } }
qed

theorem pack_line_update: !P v r key e i k t w d a j b x.
  pack_line P r v key e i k t ==> d < 16 ==> ~(d = 0) ==> ~(d = 5) ==> ~(d = 9) ==>
  UPDATE v d a 1 = x ==> UPDATE v d a 3 = r 0 + b ==> UPDATE v d a 4 = r 0 + j ==>
  w = UPDATE v d a ==> pack_line P r w key e j b x
proof
  intro; unfold_at h1 [pack_line_def, pack_ptrs_def]; rewrite [h9]
  have small "d < 64" { arith }
  unfold [pack_line_def, pack_ptrs_def]; conjs
  { simp [UPDATE_def] }
  { assumption } { assumption }
  { have neq "~(5 = d)" { arith }; simp [UPDATE_def, neq] }
  { intro; simp [setup_late]; apply h13 >> assumption }
  { assumption } { simp [vget_upd] }
  { unfold [pack_tables_def]; unfold_at h16 [pack_tables_def]
    have neq "~(9 = d)" { arith }; conjs >> { simp [vget_upd] | simp [UPDATE_def, neq] } }
  { simp [vget_upd] }
qed

theorem pack_line_rest: !P r v key e i k t s.
  pack_line P r v key e i k t ==>
  pack_line P r (UPDATE v 1 (s)) key e i k s
proof
  intro; apply pack_line_update "P" "v" "r" "key" "e" "i" "k" "t" "UPDATE v 1 (s)" "1" "s" >>
    { assumption | arith | { unfold_at h1 [pack_line_def, pack_ptrs_def]; simp [UPDATE_def] >> arith } }
qed

theorem pack_line_bump: !P r v key e i k t.
  pack_line P r v key e i k t ==>
  pack_line P r (UPDATE v 3 (r 0 + k + 64)) key e i (k + 64) t
proof
  intro; apply pack_line_update "P" "v" "r" "key" "e" "i" "k" "t" "UPDATE v 3 (r 0 + k + 64)" "3" "r 0 + k + 64" >>
    { assumption | arith | { unfold_at h1 [pack_line_def, pack_ptrs_def]; simp [UPDATE_def] >> arith } }
qed

theorem pack_line_input: !P r v key e i k t.
  pack_line P r v key e i k t ==>
  pack_line P r (UPDATE v 4 (r 0 + i + 64)) key e (i + 64) k t
proof
  intro; apply pack_line_update "P" "v" "r" "key" "e" "i" "k" "t" "UPDATE v 4 (r 0 + i + 64)" "4" "r 0 + i + 64" >>
    { assumption | arith | { unfold_at h1 [pack_line_def, pack_ptrs_def]; simp [UPDATE_def] >> arith } }
qed

theorem pack_line_count: !P r v key e i k t x.
  pack_line P r v key e i k t ==>
  pack_line P r (UPDATE v 8 (x)) key e i k t
proof
  intro; apply pack_line_update "P" "v" "r" "key" "e" "i" "k" "t" "UPDATE v 8 (x)" "8" "x" >>
    { assumption | arith | { unfold_at h1 [pack_line_def, pack_ptrs_def]; simp [UPDATE_def] >> arith } }
qed

theorem pack_line_copy: !P v r u key e i k t a.
  pack_line P r v key e i k t ==> u 3 = r 0 + a ==> pack_tables u ==>
  (!j. j < 10 ==> ~(j = 3) ==> u j = v j) ==>
  (!j. 16 <= j ==> ~scratch j ==> u j = v j) ==> (!j. 20 <= j ==> vget u j = vget v j) ==>
  pack_line P r u key e i a t
proof
  intro; unfold_at h1 [pack_line_def, pack_ptrs_def]; unfold [pack_line_def, pack_ptrs_def]
  conjs >> { assumption | simp [h4, h6] |
    { intro; have eq "u j = v j" { apply h5 >> assumption }; rewrite [eq]; apply h10 >> assumption } }
qed

define pack_end P f R W r key e i k t q mem post =
  !v z c nf vf. pack_line P r v key e i k t ==> returns f R W (Mach v z c q mem nf vf) post;

define pack_copy_code f p q =
  ?off out. f p = Addi 3 3 64 /\ f (p + 4) = Cmp 3 4 /\
  f (p + 8) = Ext (Bcond 0 off) /\ f (p + 12) = Wide (Wtwin 2 0 0 1 3 124) /\
  f (p + 16) = Wide (Wtwin 2 0 2 3 3 126) /\ f (p + 20) = Branch out /\
  WADD (p + 8) off = q /\ WADD (p + 20) out = q;

define pack_write_code f p q =
  ?out. f p = Addi 3 3 64 /\ f (p + 4) = Wide (Wtwin 2 0 0 1 3 124) /\
  f (p + 8) = Wide (Wtwin 2 0 2 3 3 126) /\ f (p + 12) = Branch out /\
  WADD (p + 12) out = q;

define pack_full_code edit f p q =
  (edit = pack_plain /\ p + 24 < WORD /\ pack_copy_code f p q) \/
  (~(edit = pack_plain) /\ pack_write_code f p q);

define pack_route_code edit f p d =
  ?off. f p = Cbz 8 172 /\ f (p + 4) = Cmp 8 9 /\ f (p + 8) = Ext (Bcond 0 off) /\
  WADD (p + 8) off = d /\ pack_mixed_code f (p + 12) /\ pack_full_code edit f d (p + 172);

theorem pack_fork: !edit d x f R W v z c p m nf vf post.
  pack_route_code edit f p d ==> p + 172 < WORD ==> v 8 = x ==> v 9 = 578721382704613384 ==>
  (x = 0 ==> returns f R W (Mach v z c (p + 172) m nf vf) post) ==>
  (x = 578721382704613384 ==> pack_full_code edit f d (p + 172) ==>
    !z c nf vf. returns f R W (Mach v z c d m nf vf) post) ==>
  (~(x = 0) ==> ~(x = 578721382704613384) ==> pack_mixed_code f (p + 12) ==>
    !z c nf vf. returns f R W (Mach v z c (p + 12) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro; unfold_at h1 [pack_route_code_def]
  have next "WADD p 4 = p + 4" { apply setup_pc >> arith }
  have skip "WADD p 172 = p + 172" { apply wadd_small >> arith }
  have cmp "WADD (p + 4) 4 = p + 8" { apply setup_pc >> arith }
  have jump "WADD (p + 8) 4 = p + 12" { apply setup_pc >> arith }
  apply enter "Cbz 8 172" { assumption }; rewrite [go_def, h3, next, skip]
  cases "x = 0"
  { simp [h13]; apply h5; assumption }
  simp [h13]
  apply enter "Cmp 8 9" { assumption }; rewrite [go_def, h3, h4, cmp]
  apply enter "Ext (Bcond 0 off)" { assumption }
  have eq "!a b n d. aholds 0 a b n d = a" { intro; simp [aholds_def] }
  rewrite [go_def, ago_def, eq, jump, h10]
  cases "x = 578721382704613384"
    { simp [h14]; apply h6 >> assumption }
    { simp [h14]; apply h7 >> assumption }
qed

define pack_input v m a =
  vget v 0 = vall (load 16 m a) /\ vget v 1 = vall (load 16 m (a + 16)) /\
  vget v 2 = vall (load 16 m (a + 32)) /\ vget v 3 = vall (load 16 m (a + 48));

theorem pack_full: !edit P raw r key e i k t q f R W v z c p m nf vf post.
  pack_full_code edit f p q ==> p + 16 < WORD ==> r 0 + r 1 < WORD ==> i + 64 <= r 1 ==>
  permits W (r 0) (r 1) ==> k <= i ==> pack_line P r v key e (i + 64) k t ==>
  pack_input v raw (r 0 + i) ==>
  pack_end P f R W r key e (i + 64) (k + 64) t q
    (if k = i /\ edit = pack_plain then m else pack_store_pairs m (r 0 + k) (\j. load 16 raw (r 0 + i + 16 * j))) post ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro; unfold_at h8 [pack_input_def]
  have pointers "v 3 = r 0 + k /\ v 4 = r 0 + i + 64"
  { unfold_at h7 [pack_line_def, pack_ptrs_def]; split >> arith }
  cases pointers
  have access "permits W (r 0 + k) 64"
  { unfold_at h5 [permits_def]; unfold [permits_def]; intro
    have shift "r 0 + k + i' = r 0 + (k + i')" { arith }
    rewrite [shift]; apply h5; arith }
  have after "pack_line P r (UPDATE v 3 (r 0 + k + 64)) key e (i + 64) (k + 64) t"
  { apply pack_line_bump; assumption }
  unfold_at h1 [pack_full_code_def]
  cases h1
  { cases h1
    have same "edit = pack_plain" { assumption }
    unfold_at h9 [pack_end_def]; simp_at h9 [same]
    unfold_at h16 [pack_copy_code_def]
    apply pack_dense "r 0" "i" "k" "\j. load 16 raw (r 0 + i + 16 * j)" "q" "off" "out" >>
      { assumption | arith | simp |
        { intro; cases "k = i" >> { { simp_at h9; simp_at after; simp; apply h9; assumption } | arith | { simp_at h9; apply h9; assumption } } } } }
  { cases h1
    have diff "~(edit = pack_plain)" { assumption }
    unfold_at h9 [pack_end_def]; simp_at h9 [diff]
    unfold_at h15 [pack_write_code_def]
    apply pack_dense_map "r 0" "k" "\j. load 16 raw (r 0 + i + 16 * j)" "q" "out" >>
      { assumption | arith | simp | { apply h9; assumption } } }
qed

theorem pack_route: !edit P r key e keep rank i t mask d f R W v z c p m nf vf post.
  pack_route_code edit f p d ==> p + 172 < WORD ==> d + 16 < WORD ==>
  r 0 + r 1 < WORD ==> permits W (r 0) (r 1) ==> pack_rank rank keep (r 1) ==> i + 64 <= r 1 ==>
  pack_line P r v key e (i + 64) (rank i) t ==> pack_input v (\j. edit (m j)) (r 0 + i) ==>
  drop_masks (\j. keep (i + j)) mask ==> v 8 = selector_counts mask ==>
  vget v 4 = vall mask ==> vget v 5 = vall (lane_cnt 0 mask 0 0) ==>
  pack_end P f R W r key e (i + 64) (rank (i + 64)) t (p + 172)
    (selector_run edit mask m (r 0) i (rank i) rank) post ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have info "v 3 = r 0 + rank i /\ pack_tables v"
  { unfold_at h8 [pack_line_def, pack_ptrs_def]; split >> assumption }
  cases info
  use selector_extremes "rank" "keep" "r 1" "i" "mask"
  apply pack_fork "edit" "d" "selector_counts mask"
    { assumption } { assumption } { assumption } { unfold_at h16 [pack_tables_def]; assumption }
  { intro
    have none "rank (i + 64) = rank i" { simp_at h17 [h19]; assumption }
    unfold_at h14 [pack_end_def, selector_run_def]
    simp_at h14 [h19, none]; apply h14; assumption }
  { intro
    have full "rank (i + 64) = rank i + 64" { simp_at h18 [h19]; assumption }
    have small "rank i <= i" { apply pack_limit "rank" "keep" "r 1" { assumption } { arith } }
    apply pack_full "edit" "P" "\j. edit (m j)" "r" "key" "e" "i" "rank i" "t" "p + 172" >>
      { assumption | { unfold_at h14 [selector_run_def]; simp_at h14 [h19, full]; assumption } } }
  { intro; unfold_at h9 [pack_input_def]
    apply pack_mixed "\j. edit (m j)" "f" "R" "W" "p + 12" "r 0" "r 1" "keep" "rank" "i" "mask"
      { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption }
      { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
      { assumption } { assumption }
    intro
    have next "p + 12 + 160 = p + 172" { arith }
    rewrite [next]
    unfold_at h14 [pack_end_def, selector_run_def]; simp_at h14 [h19, h20]; apply h14
    apply pack_line_copy "P" "v" "r" "u" "key" "e" "i + 64" "rank i" >> assumption }
qed
