define argument_stack R (h:num -> num) sp n k (b:num -> num) (l:num -> num) =
  MOD sp 16 = 0 /\ 268435456 + n <= sp /\ k < 2147483648 /\
  ordinary sp (8 * k + 16) h /\ permits R sp (8 * k + 16) /\
  load 8 h sp = k /\ load 8 h (sp + 8 * (k + 1)) = 0 /\
  (k = 0 ==> b 0 = 0) /\
  (0 < k ==> sp + 8 * k + 16 <= b 0) /\
  b k < WORD /\ b k < b 0 + 9223372036854775808 /\
  (!i. i < k ==> load 8 h (sp + 8 * (i + 1)) = b i /\
    b 0 <= b i /\ b (i + 1) = b i + l i + 1 /\
    (!j. j < l i ==> ~(h (b i + j) = 0)) /\ h (b i + l i) = 0) /\
  (!q. b 0 <= q ==> q < b k ==> R q /\ h q < 256);

define argv_pair (r:num -> num) sp k (b:num -> num) =
  r 0 = b 0 /\ r 1 = DIFF (b k) (b 0) /\ r 30 = 4198416 /\ r 31 = sp;

define argv_loop (h:num -> num) =
  fetch h 4198452 = Ldrb 13 1 12 /\ fetch h 4198456 = Addi 1 1 1 /\
  fetch h 4198460 = Cbz 13 8 /\ fetch h 4198464 = Branch 18446744073709551604;

define advanced (r:num -> num) q v = UPDATE (UPDATE r 13 v) 1 q;

theorem argv_then: !R W s t. runs R W s t ==> !u. runs R W t u ==> runs R W s u
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem argv_byte: !R W (r:num -> num) z c h nf vf.
  argv_loop h ==> r 12 = 0 ==> r 1 + 1 < WORD ==> R (r 1) ==>
  runs R W (Mach r z c 4198452 h nf vf)
    (Mach (advanced r (r 1 + 1) (h (r 1))) z c (if h (r 1) = 0 then 4198468 else 4198452) h nf vf)
proof
  intro; unfold_at h1 [argv_loop_def]
  have read "WADD (r 1) (r 12) = r 1" { apply wadd_small >> arith }
  have next "WADD (r 1) 1 = r 1 + 1" { apply wadd_small >> arith }
  apply runs_rule2; rewrite [dstep_def,h1,go_def,read,h4,select_yes]
  have a "WADD 4198452 4 = 4198456" { simp [WADD_def,WORD_def] }
  rewrite [a]
  have e "UPDATE r 13 (h (r 1)) 1 = r 1" { simp [UPDATE_def] }
  apply runs_rule2; rewrite [dstep_def,h5,go_def,e,next]
  have b "WADD 4198456 4 = 4198460" { simp [WADD_def,WORD_def] }
  rewrite [b]
  have v "UPDATE (UPDATE r 13 (h (r 1))) 1 (r 1 + 1) 13 = h (r 1)" { simp [UPDATE_def] }
  unfold [advanced_def]
  apply runs_rule2; rewrite [dstep_def,h6,go_def,v]
  cases "h (r 1) = 0"
  { simp [WADD_def,WORD_def]; apply runs_rule1 }
  { simp [WADD_def,WORD_def]
    apply runs_rule2; rewrite [dstep_def,h7,go_def]; simp [WADD_def,WORD_def]; apply runs_rule1 }
qed

theorem argv_scan: !n R W (r:num -> num) z c h nf vf.
  argv_loop h ==> r 12 = 0 ==> r 1 + n + 1 < WORD ==>
  (!j. j <= n ==> R (r 1 + j)) ==> (!j. j < n ==> ~(h (r 1 + j) = 0)) ==> h (r 1 + n) = 0 ==>
  runs R W (Mach r z c 4198452 h nf vf) (Mach (advanced r (r 1 + n + 1) 0) z c 4198468 h nf vf)
proof
  apply num_induct
  { intro
    have ok "R (r 1)" { have head "R (r 1 + 0)" { apply h4; arith }; simp_at head; assumption }
    have step "runs R W (Mach r z c 4198452 h nf vf) (Mach (advanced r (r 1 + 1) (h (r 1))) z c (if h (r 1) = 0 then 4198468 else 4198452) h nf vf)"
      { apply argv_byte >> { assumption | arith } }
    simp_at h6; simp_at step [h6]; simp }
  { intro
    have ok "R (r 1)" { have head "R (r 1 + 0)" { apply h5; arith }; simp_at head; assumption }
    have live "~(h (r 1) = 0)" { have head "~(h (r 1 + 0) = 0)" { apply h6; arith }; simp_at head; assumption }
    have step "runs R W (Mach r z c 4198452 h nf vf) (Mach (advanced r (r 1 + 1) (h (r 1))) z c (if h (r 1) = 0 then 4198468 else 4198452) h nf vf)"
      { apply argv_byte >> { assumption | arith } }
    simp_at step [live]
    obtain "?u. u = advanced r (r 1 + 1) (h (r 1))" { exists "advanced r (r 1 + 1) (h (r 1))"; simp }
    have pos "u 1 = r 1 + 1" { simp [h8,advanced_def,UPDATE_def] }
    have wide "u 12 = 0" { simp [h8,advanced_def,UPDATE_def] }
    have tail "u 1 + n = r 1 + SUC n" { arith }
    have eq "advanced u (u 1 + n + 1) 0 = advanced r (r 1 + SUC n + 1) 0"
      { rewrite [tail]; rewrite [h9]; unfold [advanced_def,UPDATE_def]; apply ext_eq; intro
        cases "x = 1" >> { simp | { cases "x = 13" >> simp } } }
    have rest "runs R W (Mach u z c 4198452 h nf vf) (Mach (advanced u (u 1 + n + 1) 0) z c 4198468 h nf vf)"
      { apply h1 { assumption } { assumption } { arith }
        { intro; have here "u 1 + j = r 1 + (1 + j)" { arith }; rewrite [here]; apply h5; arith }
        { intro1; intro1; have here "u 1 + j = r 1 + (1 + j)" { arith }; rewrite [here]; apply h6; arith }
        { rewrite [tail]; assumption } }
    unfold_at rest [eq]; unfold_last [h9]
    note path argv_then "R" "W" "Mach r z c 4198452 h nf vf" "Mach (advanced r (r 1 + 1) (h (r 1))) z c 4198452 h nf vf"
    apply path >> assumption }
qed

theorem argv_stack_words: !R h sp n k b l.
  argument_stack R h sp n k b l ==>
  MOD sp 16 = 0 /\ sp + 8 * k + 16 < WORD /\
  (!i j. i <= k + 1 ==> j < 8 ==> R (sp + 8 * i + j)) /\
  load 8 h sp = k /\ load 8 h (sp + 8) = b 0
proof
  intro; unfold_at h1 [argument_stack_def]
  unfold_at h4 [ordinary_def]; unfold_at h5 [permits_def]
  conjs
  { assumption }
  { arith }
  { intro
    have shift "sp + 8 * i + j = sp + (8 * i + j)" { arith }
    rewrite [shift]; apply h5; arith }
  { assumption }
  { cases "k = 0"
    { have empty "b 0 = 0" { apply h8; assumption }
      simp_at h7; simp [empty] }
    { have starts "load 8 h (sp + 8 * (0 + 1)) = b 0 /\ b 0 <= b 0 /\ b (0 + 1) = b 0 + l 0 + 1 /\ (!j. j < l 0 ==> ~(h (b 0 + j) = 0)) /\ h (b 0 + l 0) = 0"
        { apply h12; arith }
      simp_at starts; assumption } }
qed

theorem argv_last: !R h sp n i b l.
  argument_stack R h sp n (i + 1) b l ==>
  load 8 h (sp + 8 * (i + 1)) = b i /\ b 0 <= b i /\
  b i + l i + 1 = b (i + 1) /\ b i + l i + 1 < WORD /\
  (!j. j <= l i ==> R (b i + j)) /\
  (!j. j < l i ==> ~(h (b i + j) = 0)) /\ h (b i + l i) = 0
proof
  intro; unfold_at h1 [argument_stack_def]
  have last "load 8 h (sp + 8 * (i + 1)) = b i /\ b 0 <= b i /\ b (i + 1) = b i + l i + 1 /\ (!j. j < l i ==> ~(h (b i + j) = 0)) /\ h (b i + l i) = 0"
    { apply h12; arith }
  cases last
  conjs >> { assumption | arith | { intro; have byte "R (b i + j) /\ h (b i + j) < 256" { apply h13 >> arith }; cases byte; assumption } }
qed

theorem argv_span: !R h sp n k b l.
  argument_stack R h sp n k b l ==>
  ordinary (b 0) (DIFF (b k) (b 0)) h /\
  permits R (b 0) (DIFF (b k) (b 0)) /\
  DIFF (b k) (b 0) < 9223372036854775808 /\
  (DIFF (b k) (b 0) = 0 \/ 268435456 + n <= b 0)
proof
  intro; unfold_at h1 [argument_stack_def]
  have range "b 0 <= b k"
  { cases "k = 0" { simp }
    have same "DIFF k 1 + 1 = k" { diffs; arith }
    have final "DIFF k 1 < k" { diffs; arith }
    note phase h12 "DIFF k 1"; unfold_at phase [same]; arith }
  conjs
  { unfold [ordinary_def]; split { diffs; arith }
    intro; have m "R (b 0 + i) /\ h (b 0 + i) < 256" { apply h13 >> { diffs; arith } }; cases m; assumption }
  { unfold [permits_def]; intro; have m "R (b 0 + i) /\ h (b 0 + i) < 256" { apply h13 >> { diffs; arith } }; cases m; assumption }
  { diffs; arith }
  { cases "k = 0" { left; simp; diffs; arith }
    right; have upper "sp + 8 * k + 16 <= b 0" { apply h9; arith }; arith }
qed

define argv_head (r:num -> num) k a = UPDATE (UPDATE (UPDATE r 10 k) 0 a) 1 0;

define argv_path (h:num -> num) =
  fetch h 4198424 = Ldrx 10 0 /\ fetch h 4198428 = Ldrx 0 8 /\
  fetch h 4198432 = Movz 1 0 /\ fetch h 4198436 = Cbz 10 36 /\
  fetch h 4198440 = Spadd 11 0 /\ fetch h 4198444 = Ldrq 1 11 10 /\
  fetch h 4198448 = Movz 12 0 /\ argv_loop h /\ fetch h 4198468 = Sub 1 1 0;

theorem argv_count: !R W (r:num -> num) z c h nf vf n k b l.
  argv_path h ==> argument_stack R h (r 31) n k b l ==>
  runs R W (Mach r z c 4198424 h nf vf)
    (Mach (argv_head r k (b 0)) z c (if k = 0 then 4198472 else 4198440) h nf vf)
proof
  intro; unfold_at h1 [argv_path_def]
  note meta argv_stack_words "R" "h" "r 31" "n" "k" "b" "l"
  cases meta
  have count "(MOD (r 31) 16 = 0 /\ r 31 + 0 + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + 0 + j))) = T"
    { have limit "r 31 + 0 + 8 < WORD" { arith }
      have allow "!j. j < 8 ==> R (r 31 + 0 + j)" { intro; have byte "R (r 31 + 8 * 0 + j)" { apply h13 >> arith }; simp_at byte; simp }
      simp_at allow; simp_at limit; simp }
  have first "(MOD (r 31) 16 = 0 /\ r 31 + 8 + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + 8 + j))) = T"
    { have limit "r 31 + 8 + 8 < WORD" { arith }
      have allow "!j. j < 8 ==> R (r 31 + 8 + j)" { intro; have byte "R (r 31 + 8 * 1 + j)" { apply h13 >> arith }; simp_at byte; simp }
      simp_at allow; simp_at limit; simp }
  apply runs_rule2; rewrite [dstep_def,h1,go_def,count,select_yes]
  have sp "UPDATE r 10 k 31 = r 31" { simp [UPDATE_def] }
  simp [WADD_def,WORD_def]
  apply runs_rule2; rewrite [dstep_def,h3,go_def,sp,first,select_yes]
  simp [WADD_def,WORD_def]
  apply runs_rule2; rewrite [dstep_def,h4,go_def]; simp [WADD_def,WORD_def]
  apply runs_rule2; rewrite [dstep_def,h5,go_def]
  have argc "argv_head r k (b 0) 10 = k" { simp [argv_head_def,UPDATE_def] }
  unfold_at argc [argv_head_def]; simp [argv_head_def,WADD_def,WORD_def]; apply runs_rule1
qed

define seeking (r:num -> num) q = UPDATE (UPDATE (UPDATE r 11 (r 31)) 1 q) 12 0;

theorem argv_seek: !R W (r:num -> num) z c h nf vf n k b l q.
  argv_path h ==> argument_stack R h (r 31) n k b l ==>
  r 10 = k ==> load 8 h (r 31 + 8 * k) = q ==>
  runs R W (Mach r z c 4198440 h nf vf) (Mach (seeking r q) z c 4198452 h nf vf)
proof
  intro; unfold_at h1 [argv_path_def]
  note meta argv_stack_words "R" "h" "r 31" "n" "k" "b" "l"
  cases meta
  have stack "WADD (r 31) 0 = r 31" { apply wadd_small >> arith }
  have valid "(r 31 + 8 * k + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + 8 * k + j))) = T"
  { have limit "r 31 + 8 * k + 8 < WORD" { arith }
    have allow "!j. j < 8 ==> R (r 31 + 8 * k + j)" { intro; apply h15 >> arith }
    simp }
  have from "UPDATE r 11 (r 31) 11 = r 31" { simp [UPDATE_def] }
  have index "UPDATE r 11 (r 31) 10 = k" { simp [UPDATE_def] }
  apply runs_rule2; rewrite [dstep_def,h8,go_def,stack]; simp [WADD_def,WORD_def]
  apply runs_rule2; rewrite [dstep_def,h9,go_def,from,index,valid,h4,select_yes]; simp [WADD_def,WORD_def]
  apply runs_rule2; rewrite [dstep_def,h10,go_def]; simp [seeking_def,WADD_def,WORD_def]; apply runs_rule1
qed

theorem argv_positive: !R W (r:num -> num) z c h nf vf n i b l.
  argv_path h ==> argument_stack R h (r 31) n (i + 1) b l ==>
  r 10 = i + 1 ==> r 0 = b 0 ==> r 30 = 4198416 ==>
  ?u. runs R W (Mach r z c 4198440 h nf vf) (Mach u z c 4198472 h nf vf) /\
      argv_pair u (r 31) (i + 1) b
proof
  intro
  note last argv_last "R" "h" "r 31" "n" "i" "b" "l"
  cases last
  have head "runs R W (Mach r z c 4198440 h nf vf) (Mach (seeking r (b i)) z c 4198452 h nf vf)"
    { apply argv_seek "R" "W" "r" "z" "c" "h" "nf" "vf" "n" "i + 1" "b" "l" >> assumption }
  have scan "runs R W (Mach (seeking r (b i)) z c 4198452 h nf vf) (Mach (advanced (seeking r (b i)) (b (i + 1)) 0) z c 4198468 h nf vf)"
    { have loop "argv_loop h" { unfold_at h1 [argv_path_def]; assumption }
      have start "seeking r (b i) 1 = b i" { simp [seeking_def,UPDATE_def] }
      have zero "seeking r (b i) 12 = 0" { simp [seeking_def,UPDATE_def] }
      have fits "seeking r (b i) 1 + l i + 1 < WORD" { arith }
      have read "!j. j <= l i ==> R (seeking r (b i) 1 + j)" { rewrite [start]; assumption }
      have bytes "!j. j < l i ==> ~(h (seeking r (b i) 1 + j) = 0)" { rewrite [start]; assumption }
      have stop "h (seeking r (b i) 1 + l i) = 0" { rewrite [start]; assumption }
      note result argv_scan "l i" "R" "W" "seeking r (b i)" "z" "c" "h" "nf" "vf"
      unfold_at result [start]; unfold_last [h8]; assumption }
  obtain "?t. t = advanced (seeking r (b i)) (b (i + 1)) 0" { exists "advanced (seeking r (b i)) (b (i + 1)) 0"; simp }
  have high "t 1 = b (i + 1)" { simp [advanced_def,UPDATE_def] }
  have low "t 0 = b 0" { simp [advanced_def,seeking_def,UPDATE_def] }
  have sub "WSUB (t 1) (t 0) = DIFF (b (i + 1)) (b 0)" { rewrite [high,low]; apply checked_sub >> arith }
  exists "UPDATE t 1 (DIFF (b (i + 1)) (b 0))"
  split
  { note reach argv_then "R" "W" "Mach r z c 4198440 h nf vf" "Mach (seeking r (b i)) z c 4198452 h nf vf"
    apply reach
    have middle "runs R W (Mach (seeking r (b i)) z c 4198452 h nf vf) (Mach t z c 4198468 h nf vf)" { rewrite [h13]; assumption }
    note again argv_then "R" "W" "Mach (seeking r (b i)) z c 4198452 h nf vf" "Mach t z c 4198468 h nf vf"
    apply again
    have op "fetch h 4198468 = Sub 1 1 0" { unfold_at h1 [argv_path_def]; assumption }
    apply runs_rule2; rewrite [dstep_def,op,go_def,sub]; simp [WADD_def,WORD_def]; apply runs_rule1 }
  { simp [argv_pair_def,advanced_def,seeking_def,UPDATE_def] }
qed

theorem argv_read: !R W (r:num -> num) z c h nf vf n k b l.
  argv_path h ==> argument_stack R h (r 31) n k b l ==> r 30 = 4198416 ==>
  ?u. runs R W (Mach r z c 4198424 h nf vf) (Mach u z c 4198472 h nf vf) /\
      argv_pair u (r 31) k b
proof
  intro
  note start argv_count "R" "W" "r" "z" "c" "h" "nf" "vf" "n" "k" "b" "l"
  cases "k = 0"
  { exists "argv_head r k (b 0)"
    split { simp_at start; simp }
    simp [argv_pair_def,argv_head_def,UPDATE_def]; diffs; arith }
  { simp_at start
    obtain "?i. k = i + 1" { exists "DIFF k 1"; diffs; arith }
    obtain "?s. s = argv_head r k (b 0)" { exists "argv_head r k (b 0)"; simp }
    have sp "s 31 = r 31" { simp [argv_head_def,UPDATE_def] }
    have args "argument_stack R h (s 31) n (i + 1) b l" { rewrite [sp]; simp_at h2; assumption }
    have count "s 10 = i + 1" { simp [argv_head_def,UPDATE_def] }
    have first "s 0 = b 0" { simp [argv_head_def,UPDATE_def] }
    have lr "s 30 = 4198416" { simp [argv_head_def,UPDATE_def] }
    note later argv_positive "R" "W" "s" "z" "c" "h" "nf" "vf" "n" "i" "b" "l"
    cases later
    exists "u"
    split
    { have early "runs R W (Mach r z c 4198424 h nf vf) (Mach s z c 4198440 h nf vf)" { rewrite [h7]; assumption }
      note reach argv_then "R" "W" "Mach r z c 4198424 h nf vf" "Mach s z c 4198440 h nf vf"
      apply reach; assumption }
    { unfold_at h9 [sp]; rewrite [h6]; assumption } }
qed

theorem argv_put: !d lo hi a p1 p2 R W (r:num -> num) z c p h nf vf t.
  fetch h p = Movz d lo ==> WADD p 4 = p1 ==>
  fetch h p1 = Ext (Movw 1 3 d 1 hi) ==> WADD p1 4 = p2 ==>
  MOD (ains (MOD lo WORD) 16 16 hi) WORD = a ==> ~(d = 31) ==>
  runs R W (Mach (UPDATE r d a) z c p2 h nf vf) t ==>
  runs R W (Mach r z c p h nf vf) t
proof
  intro
  have load "aget 1 (UPDATE r d lo) d = MOD lo WORD"
    { simp [aget_def, alim_def, UPDATE_def] }
  have keep "UPDATE (UPDATE r d lo) d a = UPDATE r d a"
    { unfold [UPDATE_def]; apply ext_eq; intro; cases "x = d" >> simp }
  have next "aput 1 (UPDATE r d lo) d (ains (MOD lo WORD) 16 16 hi) = UPDATE r d a"
    { simp [aput_def,alim_def,h5,keep] }
  apply runs_rule2; rewrite [dstep_def,h1,go_def,h2]
  apply runs_rule2; rewrite [dstep_def,h3,go_def,ago_def,load,select_no,next,h4]; assumption
qed

theorem argv_add: !d n m a p1 R W (r:num -> num) z c p h nf vf t.
  fetch h p = Add d n m ==> WADD p 4 = p1 ==> WADD (r n) (r m) = a ==>
  runs R W (Mach (UPDATE r d a) z c p1 h nf vf) t ==>
  runs R W (Mach r z c p h nf vf) t
proof
  intro
  apply runs_rule2; rewrite [dstep_def,h1,go_def,h2,h3]; assumption
qed

theorem argv_entry: !R W r z c h nf vf.
  fetch h 4198400 = Branch 12 ==> fetch h 4198412 = Ext (Bl 12) ==>
  runs R W (Mach r z c 4198400 h nf vf) (Mach (UPDATE r 30 4198416) z c 4198424 h nf vf)
proof
  intro
  apply runs_rule2; rewrite [dstep_def,h1,go_def]; simp [WADD_def,WORD_def]
  apply runs_rule2; rewrite [dstep_def,h2,go_def,ago_def]; simp [WADD_def,WORD_def]
  apply runs_rule1
qed
