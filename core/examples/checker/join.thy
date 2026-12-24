theorem obeys_change: !ring ask reply answer other_ask other_reply R W s P Q. (!t. P t ==> Q t) ==>
  (!r h w v e m d. other_reply R W r h w v e m ==> answer r v e w d ==> reply R W r h w v e m) ==>
  (!r h. ask R W r h ==> other_ask R W r h) ==>
  obeys ring ask reply answer R W s P ==> obeys ring other_ask other_reply answer R W s Q
proof
  intro; unfold [obeys_def]; intro; unfold_at h4 [obeys_def]
  apply h4 "X" { intro; apply h5; apply h1; assumption } { assumption }
  { intro; apply h7 >> { assumption | { apply h3; assumption } | { intro; apply h10 "w" "v" "e" >> { assumption | { apply h2 "r" "h" "w" "v" "e" "m" "d" >> assumption } } } } }
qed

theorem settles_weaken: !t keep m q (other:(num -> num) -> bool). (!r. keep r ==> other r) ==> settles t keep m q ==> settles t other m q
proof
  apply mach_induct; intro; unfold_at h2 [settles_def]; unfold [settles_def]
  conjs { assumption } { assumption } { apply h1; assumption }
qed

theorem answer_sizes: !r v e (w:num -> num) d. macos_answer r v e w d ==> v <= 18446744073709551615 /\ e <= 18446744073709551615 /\ (~(e = 0) ==> v = 0)
proof
  intro; unfold_at h1 [macos_answer_def, WORD_def]; cases h1 { conjs { arith } { arith } { intro; absurd } } { conjs { arith } { arith } { intro; assumption } }
qed

theorem kept_at: !r w p q i. others_kept r w p q ==> 41 <= i ==> i <= 46 ==> ~(i = p) ==> ~(i = q) ==> ~(i = 44) ==> w i = r i
proof intro; unfold_at h1 [others_kept_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; apply h1 >> assumption qed

theorem counted_is: !r w e. failures_counted r w e ==> w 44 = spec_failures (r 44) e
proof
  intro; unfold_at h1 [failures_counted_def, failures_def]; unfold [spec_failures_def]
  by_cases "e = 0" { simp_at h1 [h2]; simp [h1, h2] }
  by_cases "e = 4" { simp_at h1 [h3]; simp [h1, h3] }
  simp_at h1 [h2, h3]; simp [h1, h2, h3]
qed

theorem quiet_is: !e. spec_clean_in_system e = 1 <=> e = 0 \/ e = 4 \/ e = 35
proof
  intro; unfold [spec_clean_in_system_def]
  by_cases "e = 0" { simp [h1] }
  by_cases "e = 4" { simp [h2] }
  by_cases "e = 35" { simp [h3] }
  simp [h1, h2, h3]
qed

theorem read_gives: !r h w v e m. read_answer r h w v e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives1 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) m
proof
  intro; unfold_at h1 [read_answer_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]
  have k3 "w 43 = r 43" { apply kept_at "r" "w" "41" "42" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "41" "42" >> { assumption | arith } }
  have k6 "w 46 = r 46" { apply kept_at "r" "w" "41" "42" >> { assumption | arith } }
  have k4 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  unfold [gives1_def]; conjs >> { assumption | arith | { intro; apply h7 >> assumption } | { intro; have qu "e = 0 \/ e = 4 \/ e = 35" { apply iff_to "spec_clean_in_system e = 1" { apply quiet_is } { assumption } }; apply h8 >> assumption } |
    { intro; have pv "0 < v" { assumption }; simp [h10, pv] } | { intro; have v0 "v = 0" { assumption }; have e0 "e = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp [h10, v0, e0, r2] } |
    { intro; have v0 "v = 0" { assumption }; have e0 "~(e = 0)" { assumption }; simp [h10, v0, e0] } | { intro; have v0 "v = 0" { assumption }; have r2 "r 2 = 0" { assumption }; simp [h10, v0, r2] } | { probe; fail } }
qed

theorem write_gives: !r h w v e m. write_answer r h w v e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives2 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) m
proof
  intro; unfold_at h1 [write_answer_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]
  have k1 "w 41 = r 41" { apply kept_at "r" "w" "43" "46" >> { assumption | arith } }
  have k2 "w 42 = r 42" { apply kept_at "r" "w" "43" "46" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "43" "46" >> { assumption | arith } }
  unfold [gives2_def]; conjs >> { assumption | arith | { intro; have o1 "r 0 = 1" { assumption }; simp_at h7 [o1]; apply h7; apply iff_to "spec_clean_in_system e = 1" { apply quiet_is } { assumption } } |
    { intro; have o1 "~(r 0 = 1)" { assumption }; simp_at h7 [o1]; assumption } | { intro; apply h9 >> assumption } |
    { intro; have ne "~(e = 0)" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; absurd }; simp_at h10 [nc]; apply counted_is; assumption } |
    { intro; have ne "0 < v" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h10 [nc]; apply counted_is; assumption } |
    { intro; have ne "r 2 = 0" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h10 [nc]; apply counted_is; assumption } |
    { intro; have e0 "e = 0" { assumption }; have v0 "v = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp_at h10 [e0, v0, r2]; assumption } |
    { unfold [spec_soiled_def]; assumption } | { probe; fail } }
qed

theorem open_gives: !r h w v e m. plain_answer r h w e m ==> v < 4294967296 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives3 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) m
proof
  intro; unfold_at h1 [plain_answer_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]
  have k1 "w 41 = r 41" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k2 "w 42 = r 42" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k3 "w 43 = r 43" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k6 "w 46 = r 46" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k4 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  unfold [gives3_def]; conjs >> { assumption | arith }
qed

theorem close_gives: !r h w v e m. plain_answer r h w e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives4 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) m
proof
  intro; unfold_at h1 [plain_answer_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]
  have k1 "w 41 = r 41" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k2 "w 42 = r 42" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k3 "w 43 = r 43" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k6 "w 46 = r 46" { apply kept_at "r" "w" "44" "44" >> { assumption | arith } }
  have k4 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  unfold [gives4_def]; conjs >> { assumption | arith }
qed

theorem same_1: !a r h v e x1 x2 x3 x4 x5 x6 m. asked1 a r ==> gives1 r h v e x1 x2 x3 x4 x5 x6 m ==> gives1 a h v e x1 x2 x3 x4 x5 x6 m
proof intro; simp_at h1 [asked1_def]; have b1 "a 1 = r 1" { arith }; have b2 "a 2 = r 2" { arith }; have b41 "a 41 = r 41" { arith }; have b42 "a 42 = r 42" { arith }; have b43 "a 43 = r 43" { arith }; have b44 "a 44 = r 44" { arith }; have b45 "a 45 = r 45" { arith }; have b46 "a 46 = r 46" { arith }; have b50 "a 50 = r 50" { arith }; have b51 "a 51 = r 51" { arith }; have gr "gives1 r h v e x1 x2 x3 x4 x5 x6 m" { assumption }; unfold_at gr [gives1_def]; unfold [gives1_def]; rewrite [b1, b2, b41, b42, b43, b44, b45, b46, b50, b51]; conjs >> assumption qed

theorem same_2: !a r h v e x1 x2 x3 x4 x5 x6 m. asked2 a r ==> gives2 r h v e x1 x2 x3 x4 x5 x6 m ==> gives2 a h v e x1 x2 x3 x4 x5 x6 m
proof intro; simp_at h1 [asked2_def]; have b0 "a 0 = r 0" { arith }; have b1 "a 1 = r 1" { arith }; have b2 "a 2 = r 2" { arith }; have b41 "a 41 = r 41" { arith }; have b42 "a 42 = r 42" { arith }; have b43 "a 43 = r 43" { arith }; have b44 "a 44 = r 44" { arith }; have b45 "a 45 = r 45" { arith }; have b46 "a 46 = r 46" { arith }; have b52 "a 52 = r 52" { arith }; have b53 "a 53 = r 53" { arith }; have gr "gives2 r h v e x1 x2 x3 x4 x5 x6 m" { assumption }; unfold_at gr [gives2_def]; unfold [gives2_def]; rewrite [b0, b1, b2, b41, b42, b43, b44, b45, b46, b52, b53]; conjs >> assumption qed

theorem same_3: !a r h v e x1 x2 x3 x4 x5 x6 m. asked3 a r ==> gives3 r h v e x1 x2 x3 x4 x5 x6 m ==> gives3 a h v e x1 x2 x3 x4 x5 x6 m
proof intro; simp_at h1 [asked3_def]; have b41 "a 41 = r 41" { arith }; have b42 "a 42 = r 42" { arith }; have b43 "a 43 = r 43" { arith }; have b44 "a 44 = r 44" { arith }; have b45 "a 45 = r 45" { arith }; have b46 "a 46 = r 46" { arith }; have gr "gives3 r h v e x1 x2 x3 x4 x5 x6 m" { assumption }; unfold_at gr [gives3_def]; unfold [gives3_def]; rewrite [b41, b42, b43, b44, b45, b46]; conjs >> assumption qed

theorem same_4: !a r h v e x1 x2 x3 x4 x5 x6 m. asked4 a r ==> gives4 r h v e x1 x2 x3 x4 x5 x6 m ==> gives4 a h v e x1 x2 x3 x4 x5 x6 m
proof intro; simp_at h1 [asked4_def]; have b41 "a 41 = r 41" { arith }; have b42 "a 42 = r 42" { arith }; have b43 "a 43 = r 43" { arith }; have b44 "a 44 = r 44" { arith }; have b45 "a 45 = r 45" { arith }; have b46 "a 46 = r 46" { arith }; have gr "gives4 r h v e x1 x2 x3 x4 x5 x6 m" { assumption }; unfold_at gr [gives4_def]; unfold [gives4_def]; rewrite [b41, b42, b43, b44, b45, b46]; conjs >> assumption qed

theorem asked_1: !R W a r (h:num -> num). asked1 a r ==> needs1 R W a h ==> read_asked R W r h
proof intro; unfold_at h1 [asked1_def]; unfold_at h2 [needs1_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [read_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b1, b2, b50, b51, b52, b53]; conjs >> { assumption | { probe; fail } } qed

theorem asked_2: !R W a r (h:num -> num). asked2 a r ==> needs2 R W a h ==> write_asked R r h
proof intro; unfold_at h1 [asked2_def]; unfold_at h2 [needs2_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [write_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b1, b2, b50, b51, b52, b53]; conjs >> { assumption | { probe; fail } } qed

theorem asked_3: !R W a r (h:num -> num). asked3 a r ==> needs3 R W a h ==> open_asked R r h
proof intro; unfold_at h1 [asked3_def]; unfold_at h2 [needs3_def]; have b0 "r 0 = a 0" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [open_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b50, b51, b52, b53]; conjs >> { assumption | { have e1 "DIFF (a 1) 1 + 1 = a 1" { diffs; arith }; exists "DIFF (a 1) 1"; rewrite [e1]; conjs >> assumption } } qed

theorem asked_4: !R W a r (h:num -> num). asked4 a r ==> needs4 R W a h ==> close_asked r h
proof intro; unfold_at h1 [asked4_def]; unfold_at h2 [needs4_def]; have b0 "r 0 = a 0" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [close_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b50, b51, b52, b53]; conjs >> { assumption | { probe; fail } } qed

theorem read_as: !R W r h w v e m d. system_answers R W r h w v e m ==> macos_answer r v e w d ==> reply R W r h w v e m
proof
  intro; note sz answer_sizes "r" "v" "e" "w" "d"; cases sz; unfold_at h1 [system_answers_def]; unfold [reply_def]; conjs
  { intro; apply same_1 "a" "r" { assumption }; apply read_gives >> { assumption | { apply h1; apply asked_1 "R" "W" "a" >> assumption } } }
  { intro; apply same_2 "a" "r" { assumption }; apply write_gives >> { assumption | { apply h6; apply asked_2 "R" "W" "a" >> assumption } } }
  { intro; have q "v < 4294967296 /\ plain_answer r h w e m" { apply h7; apply asked_3 "R" "W" "a" >> assumption }; cases q; apply same_3 "a" "r" { assumption }; apply open_gives >> assumption }
  intro; apply same_4 "a" "r" { assumption }; apply close_gives >> { assumption | { apply h8; apply asked_4 "R" "W" "a" >> assumption } }
qed

theorem asks_as: !R W r h. legal R W r h ==> calls_allowed R W r h
proof
  intro; unfold_at h1 [legal_def]; unfold [calls_allowed_def]; cases h1
  { left; apply asked_1 "R" "W" "a" >> assumption }
  { right; left; apply asked_2 "R" "W" "a" >> assumption }
  { right; right; left; apply asked_3 "R" "W" "a" >> assumption }
  right; right; right; apply asked_4 "R" "W" "a" >> assumption
qed

theorem started: !R W r h. well_started R W r h ==> admitted R W r h
proof
  intro; unfold_at h1 [well_started_def, bytes_read_def, stack_end_def]
  have nine "r 9 * 4 = 23072768" { arith }
  have a0 "area_at r 0 = r 0" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s0 "area_size r 0 = r 1" { simp [area_size_def, input_size_def, output_size_def] }
  have a1 "area_at r 1 = r 2" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s1 "area_size r 1 = r 3 * 4" { simp [area_size_def, input_size_def, output_size_def] }
  have a2 "area_at r 2 = r 4" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s2 "area_size r 2 = r 5" { simp [area_size_def, input_size_def, output_size_def] }
  have a3 "area_at r 3 = r 6" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s3 "area_size r 3 = r 7" { simp [area_size_def, input_size_def, output_size_def] }
  have a4 "area_at r 4 = r 8" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s4 "area_size r 4 = 23072768" { simp [area_size_def, input_size_def, output_size_def, h9] }
  have a5 "area_at r 5 = r 50" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s5 "area_size r 5 = r 51" { simp [area_size_def, input_size_def, output_size_def] }
  have a6 "area_at r 6 = r 52" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s6 "area_size r 6 = r 53" { simp [area_size_def, input_size_def, output_size_def] }
  have a7 "area_at r 7 = DIFF (r 31) 4096" { simp [area_at_def, input_at_def, output_at_def, stack_end_def] }; have s7 "area_size r 7 = 4096" { simp [area_size_def, input_size_def, output_size_def] }
  have o0 "ordinary (r 0) (r 1) h /\ r 1 < 9223372036854775808" { have g "buffer (area_at r 0) (area_size r 0) h" { apply h1; arith }; simp_at g [a0, s0, buffer_def]; conjs >> { assumption | arith } }; cases o0
  have p0 "permits R (r 0) (r 1) /\ permits W (r 0) (r 1)" { have g "permits R (area_at r 0) (area_size r 0) /\ permits W (area_at r 0) (area_size r 0)" { apply h3 >> { arith | { intro; have no "F" { arith }; absurd } } }; simp_at g [a0, s0]; conjs >> assumption }; cases p0
  have o1 "ordinary (r 2) (r 3 * 4) h /\ r 3 * 4 < 9223372036854775808" { have g "buffer (area_at r 1) (area_size r 1) h" { apply h1; arith }; simp_at g [a1, s1, buffer_def]; conjs >> { assumption | arith } }; cases o1
  have p1 "permits R (r 2) (r 3 * 4) /\ permits W (r 2) (r 3 * 4)" { have g "permits R (area_at r 1) (area_size r 1) /\ permits W (area_at r 1) (area_size r 1)" { apply h3 >> { arith | { intro; have no "F" { arith }; absurd } } }; simp_at g [a1, s1]; conjs >> assumption }; cases p1
  have o2 "ordinary (r 4) (r 5) h /\ r 5 < 9223372036854775808" { have g "buffer (area_at r 2) (area_size r 2) h" { apply h1; arith }; simp_at g [a2, s2, buffer_def]; conjs >> { assumption | arith } }; cases o2
  have p2 "permits R (r 4) (r 5) /\ permits W (r 4) (r 5)" { have g "permits R (area_at r 2) (area_size r 2) /\ permits W (area_at r 2) (area_size r 2)" { apply h3 >> { arith | { intro; have no "F" { arith }; absurd } } }; simp_at g [a2, s2]; conjs >> assumption }; cases p2
  have o3 "ordinary (r 6) (r 7) h /\ r 7 < 9223372036854775808" { have g "buffer (area_at r 3) (area_size r 3) h" { apply h1; arith }; simp_at g [a3, s3, buffer_def]; conjs >> { assumption | arith } }; cases o3
  have p3 "permits R (r 6) (r 7) /\ permits W (r 6) (r 7)" { have g "permits R (area_at r 3) (area_size r 3) /\ permits W (area_at r 3) (area_size r 3)" { apply h3 >> { arith | { intro; have no "F" { arith }; absurd } } }; simp_at g [a3, s3]; conjs >> assumption }; cases p3
  have o4 "ordinary (r 8) 23072768 h /\ 23072768 < 9223372036854775808" { have g "buffer (area_at r 4) (area_size r 4) h" { apply h1; arith }; simp_at g [a4, s4, buffer_def]; conjs >> { assumption | arith } }; cases o4
  have p4 "permits R (r 8) 23072768 /\ permits W (r 8) 23072768" { have g "permits R (area_at r 4) (area_size r 4) /\ permits W (area_at r 4) (area_size r 4)" { apply h3 >> { arith | { intro; have no "F" { arith }; absurd } } }; simp_at g [a4, s4]; conjs >> assumption }; cases p4
  have o5 "ordinary (r 50) (r 51) h /\ r 51 < 9223372036854775808" { have g "buffer (area_at r 5) (area_size r 5) h" { apply h1; arith }; simp_at g [a5, s5, buffer_def]; conjs >> { assumption | arith } }; cases o5
  have o6 "ordinary (r 52) (r 53) h /\ r 53 < 9223372036854775808" { have g "buffer (area_at r 6) (area_size r 6) h" { apply h1; arith }; simp_at g [a6, s6, buffer_def]; conjs >> { assumption | arith } }; cases o6
  have o7 "ordinary (DIFF (r 31) 4096) (4096) h /\ 4096 < 9223372036854775808" { have g "buffer (area_at r 7) (area_size r 7) h" { apply h1; arith }; simp_at g [a7, s7, buffer_def]; conjs >> { assumption | arith } }; cases o7
  have p7 "permits R (DIFF (r 31) 4096) (4096) /\ permits W (DIFF (r 31) 4096) (4096)" { have g "permits R (area_at r 7) (area_size r 7) /\ permits W (area_at r 7) (area_size r 7)" { apply h3 >> { arith | { intro; have no "F" { arith }; absurd } } }; simp_at g [a7, s7]; conjs >> assumption }; cases p7
  have q01 "separate (r 0) (r 1) (r 2) (r 3 * 4)" { have g "separate (area_at r 0) (area_size r 0) (area_at r 1) (area_size r 1)" { apply h2 >> arith }; simp_at g [a0, s0, a1, s1]; assumption }
  have q02 "separate (r 0) (r 1) (r 4) (r 5)" { have g "separate (area_at r 0) (area_size r 0) (area_at r 2) (area_size r 2)" { apply h2 >> arith }; simp_at g [a0, s0, a2, s2]; assumption }
  have q03 "separate (r 0) (r 1) (r 6) (r 7)" { have g "separate (area_at r 0) (area_size r 0) (area_at r 3) (area_size r 3)" { apply h2 >> arith }; simp_at g [a0, s0, a3, s3]; assumption }
  have q04 "separate (r 0) (r 1) (r 8) 23072768" { have g "separate (area_at r 0) (area_size r 0) (area_at r 4) (area_size r 4)" { apply h2 >> arith }; simp_at g [a0, s0, a4, s4]; assumption }
  have q07 "separate (r 0) (r 1) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 0) (area_size r 0) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a0, s0, a7, s7]; assumption }
  have q12 "separate (r 2) (r 3 * 4) (r 4) (r 5)" { have g "separate (area_at r 1) (area_size r 1) (area_at r 2) (area_size r 2)" { apply h2 >> arith }; simp_at g [a1, s1, a2, s2]; assumption }
  have q13 "separate (r 2) (r 3 * 4) (r 6) (r 7)" { have g "separate (area_at r 1) (area_size r 1) (area_at r 3) (area_size r 3)" { apply h2 >> arith }; simp_at g [a1, s1, a3, s3]; assumption }
  have q14 "separate (r 2) (r 3 * 4) (r 8) 23072768" { have g "separate (area_at r 1) (area_size r 1) (area_at r 4) (area_size r 4)" { apply h2 >> arith }; simp_at g [a1, s1, a4, s4]; assumption }
  have q15 "separate (r 2) (r 3 * 4) (r 50) (r 51)" { have g "separate (area_at r 1) (area_size r 1) (area_at r 5) (area_size r 5)" { apply h2 >> arith }; simp_at g [a1, s1, a5, s5]; assumption }
  have q16 "separate (r 2) (r 3 * 4) (r 52) (r 53)" { have g "separate (area_at r 1) (area_size r 1) (area_at r 6) (area_size r 6)" { apply h2 >> arith }; simp_at g [a1, s1, a6, s6]; assumption }
  have q17 "separate (r 2) (r 3 * 4) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 1) (area_size r 1) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a1, s1, a7, s7]; assumption }
  have q23 "separate (r 4) (r 5) (r 6) (r 7)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 3) (area_size r 3)" { apply h2 >> arith }; simp_at g [a2, s2, a3, s3]; assumption }
  have q24 "separate (r 4) (r 5) (r 8) 23072768" { have g "separate (area_at r 2) (area_size r 2) (area_at r 4) (area_size r 4)" { apply h2 >> arith }; simp_at g [a2, s2, a4, s4]; assumption }
  have q25 "separate (r 4) (r 5) (r 50) (r 51)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 5) (area_size r 5)" { apply h2 >> arith }; simp_at g [a2, s2, a5, s5]; assumption }
  have q26 "separate (r 4) (r 5) (r 52) (r 53)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 6) (area_size r 6)" { apply h2 >> arith }; simp_at g [a2, s2, a6, s6]; assumption }
  have q27 "separate (r 4) (r 5) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a2, s2, a7, s7]; assumption }
  have q34 "separate (r 6) (r 7) (r 8) 23072768" { have g "separate (area_at r 3) (area_size r 3) (area_at r 4) (area_size r 4)" { apply h2 >> arith }; simp_at g [a3, s3, a4, s4]; assumption }
  have q35 "separate (r 6) (r 7) (r 50) (r 51)" { have g "separate (area_at r 3) (area_size r 3) (area_at r 5) (area_size r 5)" { apply h2 >> arith }; simp_at g [a3, s3, a5, s5]; assumption }
  have q36 "separate (r 6) (r 7) (r 52) (r 53)" { have g "separate (area_at r 3) (area_size r 3) (area_at r 6) (area_size r 6)" { apply h2 >> arith }; simp_at g [a3, s3, a6, s6]; assumption }
  have q37 "separate (r 6) (r 7) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 3) (area_size r 3) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a3, s3, a7, s7]; assumption }
  have q45 "separate (r 8) 23072768 (r 50) (r 51)" { have g "separate (area_at r 4) (area_size r 4) (area_at r 5) (area_size r 5)" { apply h2 >> arith }; simp_at g [a4, s4, a5, s5]; assumption }
  have q46 "separate (r 8) 23072768 (r 52) (r 53)" { have g "separate (area_at r 4) (area_size r 4) (area_at r 6) (area_size r 6)" { apply h2 >> arith }; simp_at g [a4, s4, a6, s6]; assumption }
  have q47 "separate (r 8) 23072768 (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 4) (area_size r 4) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a4, s4, a7, s7]; assumption }
  have q57 "separate (r 50) (r 51) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 5) (area_size r 5) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a5, s5, a7, s7]; assumption }
  have q67 "separate (r 52) (r 53) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 6) (area_size r 6) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a6, s6, a7, s7]; assumption }
  unfold [admitted_def]; conjs >> { assumption | arith | { diffs; arith } | { rewrite [nine]; assumption } | { probe; fail } }
qed

theorem same_input: !r h. input r h = text h (r 50) (r 51)
proof intro; unfold [input_def, text_def, input_at_def, input_size_def] qed

theorem bytes_clean: !h a n. ordinary a n h ==> clean h a n
proof
  intro; unfold_at h1 [ordinary_def]; unfold [clean_def, text_def]; intro
  by_cases "i < n" { simp [h3]; apply h2; assumption } simp [h3]
qed

theorem ends_well: !R W r h t. well_started R W r h ==> expected r h t ==> theorems_hold r h t
proof
  intro; have si "ordinary (r 50) (r 51) h" { have ad "admitted R W r h" { apply started; assumption }; unfold_at ad [admitted_def]; assumption }
  unfold_at h2 [expected_def, agreed_def]; unfold [theorems_hold_def, result_def, way_back_def, bytes_read_def, input_size_def, same_input]; exists "v" "also41" "m"; split
  { apply settles_weaken "t" "\u. u 0 = v /\ u 41 = also41 /\ u 42 = also42 /\ u 43 = also43 /\ u 44 = also44 /\ u 45 = also45 /\ u 46 = also46 /\ (!i. 19 <= i ==> ~passing i ==> u i = r i)" { intro; conjs >> assumption } { assumption } }
  intro; split { apply h8; assumption }
  intro; apply every_line_holds "h" "r 50" "r 51" "load 4 rest (r 2)" "also41" >> { assumption | { apply h11; assumption } | { apply bytes_clean; assumption } }
qed

define first_registers = (\j. (if j = 52 then 5911884824 else (if j = 50 then 5911884824 else (if j = 31 then 5911888928 else (if j = 9 then 5768192 else (if j = 8 then 5888812056 else (if j = 7 then 4096 else (if j = 6 then 5888807960 else (if j = 5 then 16 else (if j = 4 then 5888807944 else (if j = 3 then 1472201986 else 0)))))))))));

theorem eight_areas: !i. i < 8 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7
proof intro; arith qed

theorem first_at: !i. i < 8 ==> area_at first_registers i = (if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 5888807944 else if i = 3 then 5888807960 else if i = 4 then 5888812056 else if i = 5 then 5911884824 else if i = 6 then 5911884824 else 5911884832) /\ area_size first_registers i = (if i = 0 then 0 else if i = 1 then 5888807944 else if i = 2 then 16 else if i = 3 then 4096 else if i = 4 then 23072768 else if i = 5 then 0 else if i = 6 then 0 else 4096)
proof
  intro; have k "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { apply eight_areas; assumption }
  cases k >> { conjs >> { simp [h2, area_at_def, area_size_def, first_registers_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def] } }
qed

theorem page_starts: ?r h. well_started (\i. T) (\i. T) r h
proof
  exists "first_registers"; exists "\j. 0"; unfold [well_started_def, bytes_read_def, stack_end_def]; conjs
  { intro; note fa first_at "i"; cases fa; rewrite [h2, h3]; unfold [buffer_def, ordinary_def, WORD_def]; have k "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { apply eight_areas; assumption }; conjs { cases k >> { simp [h4] } } { intro; arith } { cases k >> { simp [h4] } } }
  { intro; have k "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { apply eight_areas; arith }; have l "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { apply eight_areas; assumption }
    have fi "i < 8" { arith }; note fa first_at "i"; note fb first_at "j"; cases fa; cases fb; rewrite [h3, h4, h5, h6]
    cases k >> { { cases l >> { { have no "F" { arith }; absurd } | { simp [separate_def, h7, h8] } | { probe; fail } } } } }
  { intro; have pp "!R b c. (!q. R q) ==> permits R b c" { intro; unfold [permits_def]; intro; apply h4 }; conjs { apply pp; intro; simp } { apply pp; intro; simp } }
  { simp [first_registers_def] }
  { simp [first_registers_def] }
  simp [first_registers_def, WORD_def]
qed

theorem page_answers: answerable calls_allowed system_answers macos_answer
proof
  unfold [answerable_def]; intro
  exists "\i. if i = 0 then 0 else if i = 1000 then 0 else if i = 42 /\ r 16 = 3 /\ 0 < r 2 then 1 else if i = 44 /\ r 16 = 4 /\ 0 < r 2 then r 44 + 1 else if i = 46 /\ r 16 = 4 /\ r 0 = r 45 then 1 else r i"
  exists "0"; exists "F"; exists "h"; conjs
  { unfold [system_answers_def]; conjs
    { intro; have a1 "r 16 = 3" { unfold_at h3 [read_asked_def, call_number_def]; assumption }; unfold [read_answer_def, others_kept_def, failures_counted_def, live_def, framed_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } }
    { intro; have a1 "r 16 = 4" { unfold_at h3 [write_asked_def, call_number_def]; assumption }; unfold [write_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } }
    { intro; have a1 "r 16 = 5" { unfold_at h3 [open_asked_def, call_number_def]; assumption }; unfold [plain_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } }
    { intro; have a1 "r 16 = 6" { unfold_at h3 [close_asked_def, call_number_def]; assumption }; unfold [plain_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } } }
  { simp }
  unfold [macos_answer_def]; conjs
  { simp [WORD_def] }
  { intro; have n0 "~(i = 0)" { assumption }; have g "~ghost i" { assumption }; unfold_at g [ghost_def]
    have n1 "~(i = 1000)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { left; assumption }; absurd }; have n2 "~(i = 42)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n3 "~(i = 44)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n4 "~(i = 46)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; simp [n0, n1, n2, n3, n4] }
  simp; assumption
qed

theorem page_conforms: !image. guaranteed image ==> conforms_io_data 16 calls_allowed system_answers macos_answer well_started theorems_hold image
proof
  intro; unfold_at h1 [guaranteed_def, request_def, conforms_io_data_def]; unfold [conforms_io_data_def]; intro
  apply obeys_change "16" "legal" "reply" "macos_answer" "calls_allowed" "system_answers" "R" "W" "Mach r z c p h nf vf" "expected r h"
  { intro; apply ends_well "R" "W" >> assumption }
  { intro; apply read_as "R" "W" "r'" "h'" "w" "v" "e" "m" "d" >> assumption }
  { intro; apply asks_as; assumption }
  apply h1 >> { assumption | { apply started; assumption } }
qed

theorem fits: !image. guaranteed image ==> policy image
proof intro; unfold [policy_def]; conjs { apply page_conforms; assumption } { apply page_starts } { apply page_answers } qed
