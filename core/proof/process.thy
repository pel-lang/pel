define launched (r:num -> num) n =
  UPDATE (UPDATE (UPDATE r 0 268435456) 1 n) 30 4198416;

define departing (r:num -> num) h log s =
  ?u z c m nf vf.
    s = Mach (UPDATE u 8 94) z c 4198420 m nf vf /\
    rings 0 m 4198420 /\
    expected r h log (Mach u z c 4198416 m nf vf);

define process pay (visible:(num -> num) -> (num -> num) -> journal -> (num -> num) -> (num -> num) -> bool) start n image =
  !R W r z c (h:num -> num) nf vf.
    loaded start h 4198400 ==> rings 0 h 4198420 ==>
    loaded image h 4198424 ==> 4198424 + extent image <= 268435456 ==>
    untouched W 4198400 (4198424 + extent image) ==>
    permits R 268435456 n ==> permits W 268435456 n ==>
    (!i. i < n ==> h (268435456 + i) = 0) ==>
    admitted R W (launched r n) h /\
    records pay (visible (launched r n) h) 0 legal reply linux_answer R W NoEvents (Mach r z c 4198400 h nf vf)
      (departing (launched r n) h);

theorem records_bind: !P pay watch ring ask respond answer R W log s Q.
  records pay watch ring ask respond answer R W log s P ==>
  (!j t. P j t ==> records pay watch ring ask respond answer R W j t Q) ==>
  records pay watch ring ask respond answer R W log s Q
proof
  intro; unfold_at h1 [records_def]; unfold [records_def]; intro
  apply h1
  { intro
    have finish "records pay watch ring ask respond answer R W log' s' Q" { apply h2; assumption }
    unfold_at finish [records_def]; apply h7 >> assumption }
  { assumption }
  { assumption }
qed

theorem records_steps: !t pay watch ring ask respond answer R W log s Q.
  runs R W s t ==> records pay watch ring ask respond answer R W log t Q ==>
  records pay watch ring ask respond answer R W log s Q
proof
  intro; unfold_at h2 [records_def]; unfold [records_def]; intro
  apply h4 "log" "s" "t" { assumption } { apply h2 >> assumption }
qed

theorem records_return: !pay watch ring ask respond answer R W log s Q.
  Q log s ==> records pay watch ring ask respond answer R W log s Q
proof intro; unfold [records_def]; intro; apply h2; assumption qed

theorem launch_kept: !n h m.
  framed (byte_in 268435456 n) h m ==> fetch m 4198416 = fetch h 4198416
proof
  intro; unfold_at h1 [framed_def]
  have a "m 4198416 = h 4198416" { apply h1; simp [byte_in_def] }
  have b "m 4198417 = h 4198417" { apply h1; simp [byte_in_def] }
  have d "m 4198418 = h 4198418" { apply h1; simp [byte_in_def] }
  have e "m 4198419 = h 4198419" { apply h1; simp [byte_in_def] }
        unfold [fetch_def]; rewrite [a,b,d,e]
qed

theorem process_depart: !n pay watch R W r h log t.
  fetch h 4198416 = Movz 8 94 ==> rings 0 h 4198420 ==>
  expected (launched r n) h log t ==>
  records pay watch 0 legal reply linux_answer R W log t (departing (launched r n) h)
proof
  intro
  have back "expected (launched r n) h log t" { assumption }
  unfold_at back [expected_def, agreed_def]
  have land "?u i j k l. t = Mach u i j (launched r n 30) m k l /\ (\u. u 0 = v /\ (!i. 19 <= i ==> ~passing i ==> u i = launched r n i)) u"
    { apply landed; assumption }
  cases land
  have ret "t = Mach u i j 4198416 m k l" { have raw "t = Mach u i j (launched r n 30) m k l" { assumption }
      rewrite [raw]; simp [launched_def, UPDATE_def] }
  have keep "framed (byte_in 268435456 n) h m"
    { have frame "framed (byte_in (launched r n 0) (launched r n 1)) h m" { assumption }
      simp_at frame [launched_def, UPDATE_def]; assumption }
  have clear "untouched (byte_in 268435456 n) 4198416 4198424"
    { unfold [untouched_def, byte_in_def]; intro; arith }
  have fetches "fetch m 4198416 = Movz 8 94"
    { have again "fetch m 4198416 = fetch h 4198416" { apply launch_kept "n"; assumption }
      rewrite [again,h1] }
  have ring "rings 0 m 4198420"
    { apply rings_kept "byte_in 268435456 n" "4198416" "4198424" "0" "h"
        { assumption } { arith } { arith } { unfold_at keep [framed_def]; assumption } { assumption } }
  apply records_steps "Mach (UPDATE u 8 94) i j 4198420 m k l"
  { rewrite [ret]; apply runs_rule2; rewrite [dstep_def, fetches, go_def]
    simp [WADD_def, WORD_def]; apply runs_rule1 }
  { apply records_return; unfold [departing_def]
    exists "u"; exists "i"; exists "j"; exists "m"; exists "k"; exists "l"
    split { simp } { split { assumption } { unfold_at h3 [ret]; assumption } } }
qed

theorem from_zero_range: !(h:num -> num) a n q.
  (!i. i < n ==> h (a + i) = 0) ==> a <= q ==> q < a + n ==> h q = 0
proof
  intro
  have offset "a + DIFF q a = q" { diffs; arith }
  have bound "DIFF q a < n" { diffs; arith }
  have value "h (a + DIFF q a) = 0" { apply h1; assumption }
  unfold_at value [offset]; assumption
qed

theorem launch_call: !lo hi n R W r z c h nf vf.
  MOD (ains (MOD lo WORD) 16 16 hi) WORD = n ==>
  fetch h 4198400 = Ext (Movw 1 2 0 1 4096) ==>
  fetch h 4198404 = Movz 1 lo ==>
  fetch h 4198408 = Ext (Movw 1 3 1 1 hi) ==>
  fetch h 4198412 = Ext (Bl 12) ==>
  runs R W (Mach r z c 4198400 h nf vf)
    (Mach (launched r n) z c 4198424 h nf vf)
proof
  intro
  have base "aput 1 r 0 (4096 * pow2 16) = UPDATE r 0 268435456"
    { simp [aput_def, alim_def, WORD_def, pow2_num] }
  have keep "!s. UPDATE (UPDATE (s:num -> num) 1 lo) 1 n = UPDATE s 1 n"
    { intro; unfold [UPDATE_def]; apply ext_eq; intro; cases "x = 1" >> simp }
  have load "!s. aget 1 (UPDATE s 1 lo) 1 = MOD lo WORD"
    { intro; simp [aget_def, alim_def, UPDATE_def] }
  have next "!s. aput 1 (UPDATE s 1 lo) 1 (ains (MOD lo WORD) 16 16 hi) = UPDATE s 1 n"
    { intro; simp [aput_def, alim_def, h1, keep] }
  apply runs_rule2; rewrite [dstep_def, h2, go_def, ago_def]
  simp [base, WADD_def, WORD_def]
  apply runs_rule2; rewrite [dstep_def, h3, go_def]
  simp [WADD_def, WORD_def]
  apply runs_rule2; rewrite [dstep_def, h4, go_def, ago_def]
  simp [load, next]; simp [WADD_def, WORD_def]
  apply runs_rule2; rewrite [dstep_def, h5, go_def, ago_def]
  simp [launched_def, WADD_def, WORD_def]; apply runs_rule1
qed
