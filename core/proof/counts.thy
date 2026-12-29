define count_operand stack data (r:num -> num) h =
  if stack then load 8 h (r 31 + data) else data;

define count_access stack data R (r:num -> num) =
  stack ==> MOD (r 31) 16 = 0 /\ r 31 + data + 8 < WORD /\
    (!j. j < 8 ==> R (r 31 + data + j));

define count_path R W span s t =
  ?n path. span = 4 * n /\ path 0 = s /\ path n = t /\
    (!i. i < n ==> path (i + 1) = dstep (path i) R W);

define count_block stack data span image =
  extent image = span /\ 0 < span /\ 4 + span < WORD /\ data < WORD /\
  (stack ==> data < 32768 /\ MOD data 8 = 0) /\ (?h. loaded image h 4) /\
  (!R W r z c p h nf vf.
    aligned p ==> loaded image h p ==> p + span < WORD ==> count_access stack data R r ==>
    count_path R W span (Mach r z c p h nf vf)
      (Mach (UPDATE r 1 (count_operand stack data r h)) z c (p + span) h nf vf));

theorem count_stop: !R W s. count_path R W 0 s s
proof
  intro; unfold [count_path_def]; exists "0" "\i:num. s"; simp
qed

theorem count_enter: !i rest R W span r z c p h nf vf t.
  fetch h p = i ==> span = 4 + rest ==>
  count_path R W rest (go i R W r z c p h nf vf) t ==>
  count_path R W span (Mach r z c p h nf vf) t
proof
  intro; unfold_at h3 [count_path_def]; unfold [count_path_def]
  exists "n + 1" "\j:num. if j = 0 then Mach r z c p h nf vf else path (DIFF j 1)"
  conjs
  { arith }
  { simp }
  { have next "DIFF (n + 1) 1 = n" { arith }
    have high "~(n + 1 = 0)" { arith }
    simp [next, high] }
  { intro
    have next "DIFF (i' + 1) 1 = i'" { arith }
    have high "~(i' + 1 = 0)" { arith }
    cases "i' = 0"
    { simp [dstep_def] }
    { have before "DIFF i' 1 + 1 = i'" { diffs; arith }
      have at "path (DIFF i' 1 + 1) = dstep (path (DIFF i' 1)) R W" { apply h6; arith }
      unfold_at at [before]; simp [next, high] } }
qed

theorem count_path_state: !span R W s t. count_path R W span s t ==> at_state R W s (\u. u = t)
proof
  intro; unfold_at h1 [count_path_def]
  have reach "!j. j <= n ==> runs R W (path 0) (path j)"
  { apply num_induct
    { intro; apply runs_rule1 }
    { intro
      have next "SUC n' = n' + 1" { arith }
      rewrite [next]
      note more page_runs_trans "R" "W" "path 0" "path n'"
      apply more { apply h5; arith }
      apply runs_rule2
      have step "path (n' + 1) = dstep (path n') R W" { apply h4; arith }
      rewrite [step]; apply runs_rule1 } }
  have done "runs R W (path 0) (path n)" { apply reach; arith }
  unfold_at done [h2, h3]; unfold [at_state_def]; exists "t"; simp
qed

theorem count_ready: !stack data span image R W r z c p h nf vf.
  count_block stack data span image ==>
  aligned p ==> loaded image h p ==> p + span < WORD ==> count_access stack data R r ==>
  at_state R W (Mach r z c p h nf vf)
    (\t. t = Mach (UPDATE r 1 (count_operand stack data r h)) z c (p + span) h nf vf)
proof
  intro; unfold_at h1 [count_block_def]
  apply count_path_state "span"; apply h11 >> assumption
qed

theorem count_stack: !data R W r z c p h nf vf.
  fetch h p = Ldrx 1 data ==> p + 4 < WORD ==> count_access T data R r ==>
  count_path R W 4 (Mach r z c p h nf vf)
    (Mach (UPDATE r 1 (count_operand T data r h)) z c (p + 4) h nf vf)
proof
  intro
  have access "(MOD (r 31) 16 = 0 /\ r 31 + data + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + data + j))) = T"
  { unfold_at h3 [count_access_def]; simp_at h3; simp }
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  apply count_enter "Ldrx 1 data" "0" { assumption } { arith }
  rewrite [go_def, access, select_yes, pc, count_operand_def, select_yes]; apply count_stop
qed

theorem count_fill: !nb ir im data R W r z c p h nf vf.
  fetch h p = Ext (LogI 1 1 1 31 nb ir im) ==> amask 1 nb ir im = data ==>
  data < WORD ==> p + 4 < WORD ==>
  count_path R W 4 (Mach r z c p h nf vf)
    (Mach (UPDATE r 1 (count_operand F data r h)) z c (p + 4) h nf vf)
proof
  intro
  have load "ago (LogI 1 1 1 31 nb ir im) R W r z c p h nf vf = Mach (UPDATE r 1 data) z c (WADD p 4) h nf vf" { apply mask_load >> assumption }
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  apply count_enter "Ext (LogI 1 1 1 31 nb ir im)" "0" { assumption } { arith }
  rewrite [go_def, load, pc, count_operand_def, select_no]; apply count_stop
qed

theorem count_start: !low q rest span R W r z c p h nf vf t.
  fetch h p = Movz 1 low ==> WADD p 4 = q ==> span = 4 + rest ==>
  count_path R W rest (Mach (UPDATE r 1 low) z c q h nf vf) t ==>
  count_path R W span (Mach r z c p h nf vf) t
proof
  intro; apply count_enter "Movz 1 low" "rest" { assumption } { assumption }
  rewrite [go_def, h2]; assumption
qed

theorem count_keep: !lane part next q rest span old R W r z c p h nf vf t.
  fetch h p = Ext (Movw 1 3 1 lane part) ==>
  MOD (ains (MOD old WORD) (16 * lane) 16 part) WORD = next ==>
  WADD p 4 = q ==> span = 4 + rest ==>
  count_path R W rest (Mach (UPDATE r 1 next) z c q h nf vf) t ==>
  count_path R W span (Mach (UPDATE r 1 old) z c p h nf vf) t
proof
  intro
  have source "aget 1 (UPDATE r 1 old) 1 = MOD old WORD" { simp [aget_def, alim_def, UPDATE_def] }
  have over "UPDATE (UPDATE r 1 old) 1 next = UPDATE r 1 next"
  { unfold [UPDATE_def]; apply ext_eq; intro; cases "x = 1" >> simp }
  have write "aput 1 (UPDATE r 1 old) 1 (ains (MOD old WORD) (16 * lane) 16 part) = UPDATE r 1 next"
  { simp [aput_def, alim_def, h2, over] }
  apply count_enter "Ext (Movw 1 3 1 lane part)" "rest" { assumption } { assumption }
  rewrite [go_def, ago_def, source, h3]; simp [write]
qed

theorem count_at: !stack data span k image R W r z c p h nf vf.
  site_at k (count_block stack data span) image ==>
  aligned (p + k) ==> loaded image h p ==> p + extent image < WORD ==>
  count_access stack data R r ==>
  at_state R W (Mach r z c (p + k) h nf vf)
    (\t. t = Mach (UPDATE r 1 (count_operand stack data r h)) z c (p + k + span) h nf vf)
proof
  intro; unfold_at h1 [site_at_def]
  apply count_ready "stack" "data" "span" "piece"
  { assumption }
  { assumption }
  { apply h7; assumption }
  { unfold_at h1 [count_block_def]; arith }
  { assumption }
qed
