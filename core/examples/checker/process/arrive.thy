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

theorem answer_sizes: !r v e (w:num -> num) d. linux_answer r v e w d ==> v <= 18446744073709551615 /\ e <= 18446744073709551615 /\ (~(e = 0) ==> v = 0)
proof
  intro; unfold_at h1 [linux_answer_def, WORD_def]; cases h1 { conjs { arith } { arith } { intro; absurd } } { conjs { arith } { arith } { intro; assumption } }
qed

theorem kept_at: !r w p q i. others_kept r w p q ==> 41 <= i ==> i <= 47 ==> ~(i = p) ==> ~(i = q) ==> ~(i = 44) ==> w i = r i
proof intro; unfold_at h1 [others_kept_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]; apply h1 >> assumption qed

theorem counted_is: !r w e. failures_counted r w e ==> w 44 = spec_failures (r 44) e
proof
  intro; unfold_at h1 [failures_counted_def, failures_def]; unfold [spec_failures_def]
  by_cases "e = 0" { simp_at h1 [h2]; simp [h1, h2] }
  by_cases "e = 4" { simp_at h1 [h3]; simp [h1, h3] }
  simp_at h1 [h2, h3]; simp [h1, h2, h3]
qed

theorem read_gives: !r h w v e m. read_answer r h w v e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives1 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) m
proof
  intro; unfold_at h1 [read_answer_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]
  have k3 "w 43 = r 43" { apply kept_at "r" "w" "41" "42" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "41" "42" >> { assumption | arith } }
  have k6 "w 46 = r 46" { apply kept_at "r" "w" "41" "42" >> { assumption | arith } }
  have k4 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  unfold [gives1_def]; conjs >> { assumption | arith | { intro; apply h7 >> assumption } | { intro; apply h8 >> assumption } |
    { intro; have pv "0 < v" { assumption }; simp [h10, pv] } | { intro; have v0 "v = 0" { assumption }; have e0 "e = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp [h10, v0, e0, r2] } |
    { intro; have v0 "v = 0" { assumption }; have e0 "~(e = 0)" { assumption }; simp [h10, v0, e0] } | { intro; have v0 "v = 0" { assumption }; have r2 "r 2 = 0" { assumption }; simp [h10, v0, r2] } }
qed

theorem write_gives: !r h w v e m. write_answer r h w v e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives2 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) m
proof
  intro; unfold_at h1 [write_answer_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]
  have k1 "w 41 = r 41" { apply kept_at "r" "w" "43" "46" >> { assumption | arith } }
  have k2 "w 42 = r 42" { apply kept_at "r" "w" "43" "46" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "43" "46" >> { assumption | arith } }
  unfold [gives2_def]; conjs >> { assumption | arith | { intro; have o1 "r 0 = 1" { assumption }; simp [h5, o1] } | { intro; have o1 "~(r 0 = 1)" { assumption }; simp [h5, o1] } | { intro; apply h6 >> assumption } | { intro; apply h7 >> assumption } |
    { intro; have ne "~(e = 0)" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; absurd }; simp_at h8 [nc]; apply counted_is; assumption } |
    { intro; have ne "0 < v" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h8 [nc]; apply counted_is; assumption } |
    { intro; have ne "r 2 = 0" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h8 [nc]; apply counted_is; assumption } |
    { intro; have e0 "e = 0" { assumption }; have v0 "v = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp_at h8 [e0, v0, r2]; assumption } |
    { unfold [spec_soiled_def]; assumption } }
qed

theorem open_gives: !r h w v e m. plain_answer r h w e m ==> v < 4294967296 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives3 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) m
proof
  intro; unfold_at h1 [plain_answer_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]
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
  intro; unfold_at h1 [plain_answer_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]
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
proof intro; unfold_at h1 [asked1_def]; unfold_at h2 [needs1_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [read_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b1, b2, b50, b51, b52, b53]; conjs >> { assumption } qed

theorem asked_2: !R W a r (h:num -> num). asked2 a r ==> needs2 R W a h ==> write_asked R r h
proof intro; unfold_at h1 [asked2_def]; unfold_at h2 [needs2_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [write_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b1, b2, b50, b51, b52, b53]; conjs >> { assumption } qed

theorem asked_3: !R W a r (h:num -> num). asked3 a r ==> needs3 R W a h ==> open_asked R r h
proof intro; unfold_at h1 [asked3_def]; unfold_at h2 [needs3_def]; have b0 "r 1 = a 0" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [open_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b50, b51, b52, b53]; conjs >> { assumption | { have e1 "DIFF (a 1) 1 + 1 = a 1" { diffs; arith }; exists "DIFF (a 1) 1"; rewrite [e1]; conjs >> assumption } } qed

theorem asked_4: !R W a r (h:num -> num). asked4 a r ==> needs4 R W a h ==> close_asked r h
proof intro; unfold_at h1 [asked4_def]; unfold_at h2 [needs4_def]; have b0 "r 0 = a 0" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; unfold [close_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def]; rewrite [b0, b50, b51, b52, b53]; conjs >> { assumption } qed

theorem read_as: !room room_size R W r h w v e m d. system_answers room room_size R W r h w v e m ==> linux_answer r v e w d ==> reply R W r h w v e m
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
  right; right; right; left; apply asked_4 "R" "W" "a" >> assumption
qed
