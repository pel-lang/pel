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

theorem kept_at: !r w p q o i. others_kept r w p q o ==> 41 <= i ==> i <= 48 ==> ~(i = p) ==> ~(i = q) ==> ~(i = o) ==> ~(i = 44) ==> w i = r i
proof intro; unfold_at h1 [others_kept_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; apply h1 >> assumption qed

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
  gives1 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 48) m
proof
  intro; unfold_at h1 [read_answer_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]
  have k3 "w 43 = r 43" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k7 "w 47 = r 47" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k8 "w 48 = spec_reader_read (r 48) (r 0) (r 2) v e" { have g "w 48 = open_after_read r v e" { assumption }; note ri read_is "r" "v" "e"; unfold_at g [ri]; assumption }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k6 "w 46 = r 46" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k4 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  unfold [gives1_def]; conjs >> { assumption | arith | { intro; apply h7 >> assumption } | { intro; have qu "e = 0 \/ e = 4 \/ e = 35" { apply iff_to "spec_clean_in_system e = 1" { apply quiet_is } { assumption } }; apply h8 >> assumption } |
    { intro; have pv "0 < v" { assumption }; simp [h10, pv] } | { intro; have v0 "v = 0" { assumption }; have e0 "e = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp [h10, v0, e0, r2] } |
    { intro; have v0 "v = 0" { assumption }; have e0 "~(e = 0)" { assumption }; simp [h10, v0, e0] } | { intro; have v0 "v = 0" { assumption }; have r2 "r 2 = 0" { assumption }; simp [h10, v0, r2] } | { probe; fail } }
qed

theorem write_gives: !r h w v e m. write_answer r h w v e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives2 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 48) m
proof
  intro; unfold_at h1 [write_answer_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]
  have k1 "w 41 = r 41" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k2 "w 42 = r 42" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k7 "w 47 = r 47" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k8 "w 48 = r 48" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  unfold [gives2_def]; conjs >> { assumption | arith | { intro; have o1 "r 0 = 1" { assumption }; simp_at h7 [o1]; apply h7; apply iff_to "spec_clean_in_system e = 1" { apply quiet_is } { assumption } } |
    { intro; have o1 "~(r 0 = 1)" { assumption }; simp_at h7 [o1]; assumption } | { intro; apply h9 >> assumption } |
    { intro; have ne "~(e = 0)" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; absurd }; simp_at h10 [nc]; apply counted_is; assumption } |
    { intro; have ne "0 < v" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h10 [nc]; apply counted_is; assumption } |
    { intro; have ne "r 2 = 0" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h10 [nc]; apply counted_is; assumption } |
    { intro; have e0 "e = 0" { assumption }; have v0 "v = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp_at h10 [e0, v0, r2]; assumption } |
    { unfold [spec_soiled_def]; assumption } | { probe; fail } }
qed

define moved (r:num -> num) = (\i:num. if i = 0 then r 0 else if i = 1 then r 3 else r i);

theorem open_gives: !r h w v e m. open_answer r h w v e m ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives3 (moved r) h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 48) m
proof
  intro; unfold_at h1 [open_answer_def]
  have kept "others_kept r w 47 48 48" { have g "others_kept r w names_opened file_open file_open" { assumption }; unfold_at g [names_opened_def, file_open_def]; assumption }
  have k41 "w 41 = r 41" { apply kept_at "r" "w" "47" "48" "48" >> { assumption | arith } }
  have k42 "w 42 = r 42" { apply kept_at "r" "w" "47" "48" "48" >> { assumption | arith } }
  have k43 "w 43 = r 43" { apply kept_at "r" "w" "47" "48" "48" >> { assumption | arith } }
  have k45 "w 45 = r 45" { apply kept_at "r" "w" "47" "48" "48" >> { assumption | arith } }
  have k46 "w 46 = r 46" { apply kept_at "r" "w" "47" "48" "48" >> { assumption | arith } }
  have k44 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  note oi opened_is "r" "h" "r 0" "r 3" "v" "e"
  have both "if e = 0 then w names_opened = r names_opened + r 3 /\ w file_open = (if opened_next r h (r 0) (r 3) then v + 1 else lost_track) else w names_opened = r names_opened /\ w file_open = r file_open" { assumption }
  unfold_at both [names_opened_def, file_open_def]; unfold_at oi [file_open_def]
  have turn "spec_reader_opened (r 48) h (r 54) (r 55) (r 47) h (r 0) (r 3) v e = (if e = 0 then (if opened_next r h (r 0) (r 3) then v + 1 else lost_track) else r 48)" { rewrite [h9, reflexive] }
  have k48 "w 48 = spec_reader_opened (r 48) h (r 54) (r 55) (r 47) h (r 0) (r 3) v e" { rewrite [turn]; by_cases "e = 0" { simp_at h8 [h10]; simp [h10]; assumption } simp_at h8 [h10]; simp [h10]; assumption }
  have none "~(e = 0) ==> w 47 = r 47" { intro; have e1 "~(e = 0)" { assumption }; simp_at h8 [e1]; assumption }
  have some "e = 0 ==> w 47 = r 47 + r 3" { intro; have e1 "e = 0" { assumption }; simp_at h8 [e1]; assumption }
  have m0 "moved r 0 = r 0" { simp [moved_def] }
  have m1 "moved r 1 = r 3" { simp [moved_def] }
  have m41 "moved r 41 = r 41" { simp [moved_def] }
  have m42 "moved r 42 = r 42" { simp [moved_def] }
  have m43 "moved r 43 = r 43" { simp [moved_def] }
  have m44 "moved r 44 = r 44" { simp [moved_def] }
  have m45 "moved r 45 = r 45" { simp [moved_def] }
  have m46 "moved r 46 = r 46" { simp [moved_def] }
  have m47 "moved r 47 = r 47" { simp [moved_def] }
  have m48 "moved r 48 = r 48" { simp [moved_def] }
  have m54 "moved r 54 = r 54" { simp [moved_def] }
  have m55 "moved r 55 = r 55" { simp [moved_def] }
  unfold [gives3_def]; rewrite [m0, m1, m41, m42, m43, m44, m45, m46, m47, m48, m54, m55]; conjs >> { assumption | arith }
qed

theorem close_gives: !r h w v e m. close_answer r h w e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives4 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 48) m
proof
  intro; note ci closed_is "r"; unfold_at h1 [close_answer_def, ci]
  have kept "others_kept r w 48 48 48" { have g "others_kept r w file_open file_open file_open" { assumption }; unfold_at g [file_open_def]; assumption }
  have k48 "w 48 = spec_reader_closed (r 48) (r 0)" { have g "w file_open = spec_reader_closed (r 48) (r 0)" { assumption }; unfold_at g [file_open_def]; assumption }
  have k41 "w 41 = r 41" { apply kept_at "r" "w" "48" "48" "48" >> { assumption | arith } }
  have k42 "w 42 = r 42" { apply kept_at "r" "w" "48" "48" "48" >> { assumption | arith } }
  have k43 "w 43 = r 43" { apply kept_at "r" "w" "48" "48" "48" >> { assumption | arith } }
  have k45 "w 45 = r 45" { apply kept_at "r" "w" "48" "48" "48" >> { assumption | arith } }
  have k46 "w 46 = r 46" { apply kept_at "r" "w" "48" "48" "48" >> { assumption | arith } }
  have k47 "w 47 = r 47" { apply kept_at "r" "w" "48" "48" "48" >> { assumption | arith } }
  have k44 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  unfold [gives4_def]; conjs >> { assumption | arith }
qed

theorem same_1: !a r h v e x1 x2 x3 x4 x5 x6 x7 x8 m. asked1 a r ==> gives1 r h v e x1 x2 x3 x4 x5 x6 x7 x8 m ==> gives1 a h v e x1 x2 x3 x4 x5 x6 x7 x8 m
proof intro; simp_at h1 [asked1_def]; have b0 "a 0 = r 0" { arith }; have b1 "a 1 = r 1" { arith }; have b2 "a 2 = r 2" { arith }; have b41 "a 41 = r 41" { arith }; have b42 "a 42 = r 42" { arith }; have b43 "a 43 = r 43" { arith }; have b44 "a 44 = r 44" { arith }; have b45 "a 45 = r 45" { arith }; have b46 "a 46 = r 46" { arith }; have b47 "a 47 = r 47" { arith }; have b48 "a 48 = r 48" { arith }; have b50 "a 50 = r 50" { arith }; have b51 "a 51 = r 51" { arith }; have gr "gives1 r h v e x1 x2 x3 x4 x5 x6 x7 x8 m" { assumption }; unfold_at gr [gives1_def]; unfold [gives1_def]; rewrite [b0, b1, b2, b41, b42, b43, b44, b45, b46, b47, b48, b50, b51]; conjs >> assumption qed

theorem same_2: !a r h v e x1 x2 x3 x4 x5 x6 x7 x8 m. asked2 a r ==> gives2 r h v e x1 x2 x3 x4 x5 x6 x7 x8 m ==> gives2 a h v e x1 x2 x3 x4 x5 x6 x7 x8 m
proof intro; simp_at h1 [asked2_def]; have b0 "a 0 = r 0" { arith }; have b1 "a 1 = r 1" { arith }; have b2 "a 2 = r 2" { arith }; have b41 "a 41 = r 41" { arith }; have b42 "a 42 = r 42" { arith }; have b43 "a 43 = r 43" { arith }; have b44 "a 44 = r 44" { arith }; have b45 "a 45 = r 45" { arith }; have b46 "a 46 = r 46" { arith }; have b47 "a 47 = r 47" { arith }; have b48 "a 48 = r 48" { arith }; have b52 "a 52 = r 52" { arith }; have b53 "a 53 = r 53" { arith }; have gr "gives2 r h v e x1 x2 x3 x4 x5 x6 x7 x8 m" { assumption }; unfold_at gr [gives2_def]; unfold [gives2_def]; rewrite [b0, b1, b2, b41, b42, b43, b44, b45, b46, b47, b48, b52, b53]; conjs >> assumption qed

theorem same_3: !a r h v e x1 x2 x3 x4 x5 x6 x7 x8 m. asked3 a r ==> gives3 (moved r) h v e x1 x2 x3 x4 x5 x6 x7 x8 m ==> gives3 a h v e x1 x2 x3 x4 x5 x6 x7 x8 m
proof intro; simp_at h1 [asked3_def]; have b0 "a 0 = moved r 0" { simp [moved_def]; arith }; have b1 "a 1 = moved r 1" { simp [moved_def]; arith }; have b41 "a 41 = moved r 41" { simp [moved_def]; arith }; have b42 "a 42 = moved r 42" { simp [moved_def]; arith }; have b43 "a 43 = moved r 43" { simp [moved_def]; arith }; have b44 "a 44 = moved r 44" { simp [moved_def]; arith }; have b45 "a 45 = moved r 45" { simp [moved_def]; arith }; have b46 "a 46 = moved r 46" { simp [moved_def]; arith }; have b47 "a 47 = moved r 47" { simp [moved_def]; arith }; have b48 "a 48 = moved r 48" { simp [moved_def]; arith }; have b54 "a 54 = moved r 54" { simp [moved_def]; arith }; have b55 "a 55 = moved r 55" { simp [moved_def]; arith }; have gr "gives3 (moved r) h v e x1 x2 x3 x4 x5 x6 x7 x8 m" { assumption }; unfold_at gr [gives3_def]; unfold [gives3_def]; rewrite [b0, b1, b41, b42, b43, b44, b45, b46, b47, b48, b54, b55]; conjs >> assumption qed

theorem same_4: !a r h v e x1 x2 x3 x4 x5 x6 x7 x8 m. asked4 a r ==> gives4 r h v e x1 x2 x3 x4 x5 x6 x7 x8 m ==> gives4 a h v e x1 x2 x3 x4 x5 x6 x7 x8 m
proof intro; simp_at h1 [asked4_def]; have b0 "a 0 = r 0" { arith }; have b41 "a 41 = r 41" { arith }; have b42 "a 42 = r 42" { arith }; have b43 "a 43 = r 43" { arith }; have b44 "a 44 = r 44" { arith }; have b45 "a 45 = r 45" { arith }; have b46 "a 46 = r 46" { arith }; have b47 "a 47 = r 47" { arith }; have b48 "a 48 = r 48" { arith }; have gr "gives4 r h v e x1 x2 x3 x4 x5 x6 x7 x8 m" { assumption }; unfold_at gr [gives4_def]; unfold [gives4_def]; rewrite [b0, b41, b42, b43, b44, b45, b46, b47, b48]; conjs >> assumption qed

theorem asked_1: !R W a r (h:num -> num). asked1 a r ==> needs1 R W a h ==> read_asked R W r h
proof intro; unfold_at h1 [asked1_def]; unfold_at h2 [needs1_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [read_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b1, b2, b50, b51, b52, b53, b54, b55]; conjs >> { assumption | { probe; fail } } qed

theorem asked_2: !R W a r (h:num -> num). asked2 a r ==> needs2 R W a h ==> write_asked R r h
proof intro; unfold_at h1 [asked2_def]; unfold_at h2 [needs2_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [write_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b1, b2, b50, b51, b52, b53, b54, b55]; conjs >> { assumption | { probe; fail } } qed

theorem asked_3: !R W a r (h:num -> num). asked3 a r ==> needs3 R W a h ==> open_asked R r h
proof intro; unfold_at h1 [asked3_def]; unfold_at h2 [needs3_def]; have b0 "r 0 = a 0" { assumption }; have b3 "r 3 = a 1" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [open_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b3, b50, b51, b52, b53, b54, b55]; conjs >> { assumption | { have e1 "DIFF (a 1) 1 + 1 = a 1" { diffs; arith }; exists "DIFF (a 1) 1"; rewrite [e1]; conjs >> { assumption | { rewrite [reflexive] } } } } qed

theorem asked_4: !R W a r (h:num -> num). asked4 a r ==> needs4 R W a h ==> close_asked r h
proof intro; unfold_at h1 [asked4_def]; unfold_at h2 [needs4_def]; have b0 "r 0 = a 0" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [close_asked_def, buffer_def, files_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b50, b51, b52, b53, b54, b55]; conjs >> { assumption | { probe; fail } } qed

theorem read_as: !R W r h w v e m d. system_answers R W r h w v e m ==> macos_answer r v e w d ==> reply R W r h w v e m
proof
  intro; note sz answer_sizes "r" "v" "e" "w" "d"; cases sz; unfold_at h1 [system_answers_def]; unfold [reply_def]; conjs
  { intro; apply same_1 "a" "r" { assumption }; apply read_gives >> { assumption | { apply h1; apply asked_1 "R" "W" "a" >> assumption } } }
  { intro; apply same_2 "a" "r" { assumption }; apply write_gives >> { assumption | { apply h6; apply asked_2 "R" "W" "a" >> assumption } } }
  { intro; apply same_3 "a" "r" { assumption }; apply open_gives >> { assumption | { apply h7; apply asked_3 "R" "W" "a" >> assumption } } }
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
  intro; unfold_at h1 [well_started_def, bytes_read_def, stack_end_def, names_opened_def, file_open_def]
  have nine "r 9 * 4 = 23072768" { arith }
  have a0 "area_at r 0 = r 0" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s0 "area_size r 0 = r 1" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have a1 "area_at r 1 = r 2" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s1 "area_size r 1 = r 3 * 4" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have a2 "area_at r 2 = r 4" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s2 "area_size r 2 = r 5" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have a3 "area_at r 3 = r 6" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s3 "area_size r 3 = r 7" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have a4 "area_at r 4 = r 8" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s4 "area_size r 4 = 23072768" { simp [area_size_def, input_size_def, output_size_def, names_size_def, h9] }
  have a5 "area_at r 5 = r 50" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s5 "area_size r 5 = r 51" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have a6 "area_at r 6 = r 52" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s6 "area_size r 6 = r 53" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have a7 "area_at r 7 = DIFF (r 31) 4096" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s7 "area_size r 7 = 4096" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have a8 "area_at r 8 = r 54" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }; have s8 "area_size r 8 = r 55" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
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
  have o8 "ordinary (r 54) (r 55) h /\ r 55 < 9223372036854775808" { have g "buffer (area_at r 8) (area_size r 8) h" { apply h1; arith }; simp_at g [a8, s8, buffer_def]; conjs >> { assumption | arith } }; cases o8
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
  have q18 "separate (r 2) (r 3 * 4) (r 54) (r 55)" { have g "separate (area_at r 1) (area_size r 1) (area_at r 8) (area_size r 8)" { apply h2 >> arith }; simp_at g [a1, s1, a8, s8]; assumption }
  have q17 "separate (r 2) (r 3 * 4) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 1) (area_size r 1) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a1, s1, a7, s7]; assumption }
  have q23 "separate (r 4) (r 5) (r 6) (r 7)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 3) (area_size r 3)" { apply h2 >> arith }; simp_at g [a2, s2, a3, s3]; assumption }
  have q24 "separate (r 4) (r 5) (r 8) 23072768" { have g "separate (area_at r 2) (area_size r 2) (area_at r 4) (area_size r 4)" { apply h2 >> arith }; simp_at g [a2, s2, a4, s4]; assumption }
  have q25 "separate (r 4) (r 5) (r 50) (r 51)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 5) (area_size r 5)" { apply h2 >> arith }; simp_at g [a2, s2, a5, s5]; assumption }
  have q26 "separate (r 4) (r 5) (r 52) (r 53)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 6) (area_size r 6)" { apply h2 >> arith }; simp_at g [a2, s2, a6, s6]; assumption }
  have q28 "separate (r 4) (r 5) (r 54) (r 55)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 8) (area_size r 8)" { apply h2 >> arith }; simp_at g [a2, s2, a8, s8]; assumption }
  have q27 "separate (r 4) (r 5) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 2) (area_size r 2) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a2, s2, a7, s7]; assumption }
  have q34 "separate (r 6) (r 7) (r 8) 23072768" { have g "separate (area_at r 3) (area_size r 3) (area_at r 4) (area_size r 4)" { apply h2 >> arith }; simp_at g [a3, s3, a4, s4]; assumption }
  have q35 "separate (r 6) (r 7) (r 50) (r 51)" { have g "separate (area_at r 3) (area_size r 3) (area_at r 5) (area_size r 5)" { apply h2 >> arith }; simp_at g [a3, s3, a5, s5]; assumption }
  have q36 "separate (r 6) (r 7) (r 52) (r 53)" { have g "separate (area_at r 3) (area_size r 3) (area_at r 6) (area_size r 6)" { apply h2 >> arith }; simp_at g [a3, s3, a6, s6]; assumption }
  have q38 "separate (r 6) (r 7) (r 54) (r 55)" { have g "separate (area_at r 3) (area_size r 3) (area_at r 8) (area_size r 8)" { apply h2 >> arith }; simp_at g [a3, s3, a8, s8]; assumption }
  have q37 "separate (r 6) (r 7) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 3) (area_size r 3) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a3, s3, a7, s7]; assumption }
  have q45 "separate (r 8) 23072768 (r 50) (r 51)" { have g "separate (area_at r 4) (area_size r 4) (area_at r 5) (area_size r 5)" { apply h2 >> arith }; simp_at g [a4, s4, a5, s5]; assumption }
  have q46 "separate (r 8) 23072768 (r 52) (r 53)" { have g "separate (area_at r 4) (area_size r 4) (area_at r 6) (area_size r 6)" { apply h2 >> arith }; simp_at g [a4, s4, a6, s6]; assumption }
  have q48 "separate (r 8) 23072768 (r 54) (r 55)" { have g "separate (area_at r 4) (area_size r 4) (area_at r 8) (area_size r 8)" { apply h2 >> arith }; simp_at g [a4, s4, a8, s8]; assumption }
  have q47 "separate (r 8) 23072768 (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 4) (area_size r 4) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a4, s4, a7, s7]; assumption }
  have q57 "separate (r 50) (r 51) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 5) (area_size r 5) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a5, s5, a7, s7]; assumption }
  have q67 "separate (r 52) (r 53) (DIFF (r 31) 4096) (4096)" { have g "separate (area_at r 6) (area_size r 6) (area_at r 7) (area_size r 7)" { apply h2 >> arith }; simp_at g [a6, s6, a7, s7]; assumption }
  have q78 "separate (DIFF (r 31) 4096) (4096) (r 54) (r 55)" { have g "separate (area_at r 7) (area_size r 7) (area_at r 8) (area_size r 8)" { apply h2 >> arith }; simp_at g [a7, s7, a8, s8]; assumption }
  have q87 "separate (r 54) (r 55) (DIFF (r 31) 4096) (4096)" { have g "separate (DIFF (r 31) 4096) (4096) (r 54) (r 55)" { assumption }; unfold_at g [separate_def]; unfold [separate_def]; cases h46 { absurd } { left; assumption } { right; right; right; assumption } { right; right; left; assumption } }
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
  intro; have ad "admitted R W r h" { apply started; assumption }; unfold_at ad [admitted_def]
  have si "ordinary (r 50) (r 51) h" { assumption }
  have sa "ordinary (r 0) (r 1) h" { assumption }; have la "r 1 < 9223372036854775808" { assumption }; have ln "r 55 < 9223372036854775808" { assumption }
  have ex "expected r h t" { assumption }; unfold_at ex [expected_def, agreed_def]
  unfold [theorems_hold_def, result_def, way_back_def, bytes_read_def, names_opened_def, file_open_def, input_size_def, names_size_def, same_input]; exists "v" "also41" "also47" "also48" "m"; split
  { apply settles_weaken "t" "\u. u 0 = v /\ u 41 = also41 /\ u 42 = also42 /\ u 43 = also43 /\ u 44 = also44 /\ u 45 = also45 /\ u 46 = also46 /\ u 47 = also47 /\ u 48 = also48 /\ (!i. 19 <= i ==> ~passing i ==> u i = r i)" { intro; conjs >> assumption } { assumption } }
  have shown "v = 0 ==> spec_shown_files h (r 50) (r 51) (load 4 rest (r 2)) also41 = 1" { assumption }
  have fits "v = 0 ==> also41 <= r 51" { assumption }
  have g48 "v = 0 ==> ~(spec_names_asked (r 1) h (r 54) (r 55) h (r 0) (r 1) = 18446744073709551615) ==> also48 = 0" { assumption }
  have g47 "v = 0 ==> ~(spec_names_asked (r 1) h (r 54) (r 55) h (r 0) (r 1) = 18446744073709551615) ==> also47 = spec_names_asked (r 1) h (r 54) (r 55) h (r 0) (r 1)" { assumption }
  have logic "v = 0 ==> spec_is_logic h (r 50) 17008 = 1" { assumption }
  have least "v = 0 ==> 17008 <= also41" { assumption }
  intro; have v0 "v = 0" { assumption }; conjs { apply least; assumption } { apply fits; assumption }
  { apply known_start "h" "r 50" "r 51" "also41" { apply logic; assumption } { apply least; assumption } { apply fits; assumption } }
  { intro; apply every_line_holds "h" "r 50" "r 51" "load 4 rest (r 2)" "also41" >> { assumption | { apply shown; assumption } | { apply bytes_clean; assumption } } }
  intro; have wish "names_are_arguments r h" { assumption }
  have here "spec_names_asked (r 1) h (r 54) (r 55) h (r 0) (r 1) = r 55"
  { unfold_at wish [names_are_arguments_def, names_at_def, names_size_def]
    have words "words_at h a e k" { unfold [words_at_def]; split >> assumption }
    have first "a 0 = r 0" { assumption }
    unfold_at sa [ordinary_def]; have bytes "!i. i < r 1 ==> h (r 0 + i) < 256" { assumption }
    have goal "spec_names_asked (r 1) h (r 54) (r 55) h (a 0) (r 1) = r 55"
    { apply wish_meant "h" "h" "k" "a" "e" >> { assumption | arith | { rewrite [first]; assumption } | { intro; rewrite [reflexive] } |
      { rewrite [first]; intro; split { rewrite [reflexive] } { have g "h (r 0 + DIFF x (r 0)) < 256" { apply bytes; diffs; arith }; have q "r 0 + DIFF x (r 0) = x" { diffs; arith }; unfold_at g [q]; assumption } } } }
    unfold_at goal [first]; assumption }
  have some "~(spec_names_asked (r 1) h (r 54) (r 55) h (r 0) (r 1) = 18446744073709551615)" { rewrite [here]; arith }
  split { apply g48 >> assumption } { have g "also47 = spec_names_asked (r 1) h (r 54) (r 55) h (r 0) (r 1)" { apply g47 >> assumption }; rewrite [g]; assumption }
qed

define first_registers = (\j:num. if j = 0 then 8796093022208 else if j = 1 then 12 else if j = 3 then 1472201986 else if j = 4 then 5888807944 else if j = 5 then 16 else if j = 6 then 5888807960 else if j = 7 then 4096 else if j = 8 then 5888812056 else if j = 9 then 5768192 else if j = 31 then 5911888928 else if j = 50 then 5911884824 else if j = 52 then 5911884824 else if j = 54 then 4398046511104 else if j = 55 then 2 else 0);
define sample = (\x:num. if x = 8796093022208 then 112 else if x = 8796093022210 then 45 else if x = 8796093022211 then 45 else if x = 8796093022212 then 108 else if x = 8796093022213 then 111 else if x = 8796093022214 then 103 else if x = 8796093022215 then 105 else if x = 8796093022216 then 99 else if x = 8796093022218 then 97 else if x = 4398046511104 then 97 else 0);

theorem which_area: !i. i < 9 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8
proof intro; arith qed

theorem first_at: !i. i < 9 ==> area_at first_registers i = (if i = 0 then 8796093022208 else if i = 1 then 0 else if i = 2 then 5888807944 else if i = 3 then 5888807960 else if i = 4 then 5888812056 else if i = 5 then 5911884824 else if i = 6 then 5911884824 else if i = 7 then 5911884832 else 4398046511104) /\ area_size first_registers i = (if i = 0 then 12 else if i = 1 then 5888807944 else if i = 2 then 16 else if i = 3 then 4096 else if i = 4 then 23072768 else if i = 5 then 0 else if i = 6 then 0 else if i = 7 then 4096 else 2)
proof
  intro; note k which_area "i"
  cases k >> { conjs >> { simp [h2, area_at_def, area_size_def, first_registers_def, result_def, call_number_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def] >> { diffs; arith } } }
qed

theorem sample_small: !x. sample x < 256
proof
  intro; unfold [sample_def]
  by_cases "x = 8796093022208" { have at "x = 8796093022208" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022210" { have at "x = 8796093022210" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022211" { have at "x = 8796093022211" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022212" { have at "x = 8796093022212" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022213" { have at "x = 8796093022213" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022214" { have at "x = 8796093022214" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022215" { have at "x = 8796093022215" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022216" { have at "x = 8796093022216" { assumption }; rewrite [at]; simp }
  by_cases "x = 8796093022218" { have at "x = 8796093022218" { assumption }; rewrite [at]; simp }
  by_cases "x = 4398046511104" { have at "x = 4398046511104" { assumption }; rewrite [at]; simp }
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
qed

theorem sample_word: !x. 8796093022210 <= x ==> x < 8796093022217 ==> 0 < sample x
proof intro; have d "x = 8796093022210 \/ x = 8796093022211 \/ x = 8796093022212 \/ x = 8796093022213 \/ x = 8796093022214 \/ x = 8796093022215 \/ x = 8796093022216" { arith }; cases d >> { simp [h3, sample_def] } qed

theorem sample_ends: !i. i < 3 ==> (if i = 0 then 8796093022208 else if i = 1 then 8796093022210 else 8796093022218) <= (if i = 0 then 8796093022209 else if i = 1 then 8796093022217 else 8796093022219) /\ sample (if i = 0 then 8796093022209 else if i = 1 then 8796093022217 else 8796093022219) = 0 /\ (!x. (if i = 0 then 8796093022208 else if i = 1 then 8796093022210 else 8796093022218) <= x ==> x < (if i = 0 then 8796093022209 else if i = 1 then 8796093022217 else 8796093022219) ==> ~(sample x = 0))
proof
  intro; have three "i = 0 \/ i = 1 \/ i = 2" { arith }; cases three
  { have ii "i = 0" { assumption }; rewrite [ii]; simp; conjs { simp [sample_def] } { intro; have x0 "x = 8796093022208" { arith }; have v "sample 8796093022208 = 112" { simp [sample_def] }; have g "sample x = 0" { assumption }; unfold_at g [x0, v]; absurd } }
  { have ii "i = 1" { assumption }; rewrite [ii]; simp; conjs { simp [sample_def] } { intro; have g "0 < sample x" { apply sample_word >> arith }; arith } }
  have ii "i = 2" { assumption }; rewrite [ii]; simp; conjs { simp [sample_def] } { intro; have x0 "x = 8796093022218" { arith }; have v "sample 8796093022218 = 97" { simp [sample_def] }; have g "sample x = 0" { assumption }; unfold_at g [x0, v]; absurd }
qed

theorem sample_names: names_are_arguments first_registers sample
proof
  have r0 "first_registers 0 = 8796093022208" { simp [first_registers_def] }
  have r1 "first_registers 1 = 12" { simp [first_registers_def] }
  have g "first_registers names_at = 4398046511104" { simp [first_registers_def, names_at_def] }
  have z "first_registers names_size = 2" { simp [first_registers_def, names_size_def] }
  unfold [names_are_arguments_def]; rewrite [r0, r1, g, z]
  exists "0"; exists "\i:num. if i = 0 then 8796093022208 else if i = 1 then 8796093022210 else 8796093022218"; exists "\i:num. if i = 0 then 8796093022209 else if i = 1 then 8796093022217 else 8796093022219"; conjs
  { simp }
  { simp [logic_word_def, loaded_def, sample_def] }
  { intro; apply sample_ends; arith }
  { intro; have two "i = 0 \/ i = 1" { arith }; cases two >> { simp [h2] } }
  { intro; have i2 "i = 2" { arith }; have ld "loaded hide_word sample (if i = 0 then 8796093022208 else if i = 1 then 8796093022210 else 8796093022218)" { assumption }; simp_at ld [i2, hide_word_def, loaded_def, sample_def]; absurd }
  { simp }
  { simp }
  intro; have two "j = 0 \/ j = 1" { arith }; cases two >> { simp [h2, sample_def] }
qed

theorem page_starts: ?r h. well_started (\i. T) (\i. T) r h /\ names_are_arguments r h
proof
  exists "first_registers"; exists "sample"; split { unfold [well_started_def]; conjs
  { intro; note fa first_at "i"; cases fa; rewrite [h2, h3]; unfold [buffer_def, ordinary_def, WORD_def]; note k which_area "i"; conjs { cases k >> { simp [h4] } } { intro; apply sample_small } { cases k >> { simp [h4] } } }
  { intro; have ii "i < 9" { arith }; note k which_area "i"; note l which_area "j"; note fa first_at "i"; note fb first_at "j"; cases fa; cases fb; rewrite [h3, h4, h5, h6]
    cases k >> { { cases l >> { { have no "F" { arith }; absurd } | { simp [separate_def, h7, h8] } | { probe; fail } } } } }
  { intro; have pp "!R b c. (!q. R q) ==> permits R b c" { intro; unfold [permits_def]; intro; apply h4 }; conjs { apply pp; intro; simp } { apply pp; intro; simp } }
  { simp [first_registers_def, result_def] }
  { simp [first_registers_def, result_def] }
  { simp [first_registers_def, result_def] }
  { simp [first_registers_def, result_def] }
  { simp [first_registers_def, result_def] }
  { simp [first_registers_def, result_def] }
  { simp [first_registers_def, bytes_read_def] }
  { simp [first_registers_def, names_opened_def] }
  { simp [first_registers_def, file_open_def] }
  { simp [first_registers_def, stack_end_def] }
  { simp [first_registers_def, stack_end_def, WORD_def] }
  simp [first_registers_def, stack_end_def] }
  apply sample_names
qed

theorem page_answers: answerable calls_allowed system_answers macos_answer
proof
  unfold [answerable_def]; intro
  exists "\i. if i = 0 then 0 else if i = 1000 then 0 else if i = 42 /\ r 16 = 3 /\ 0 < r 2 then 1 else if i = 44 /\ r 16 = 4 /\ 0 < r 2 then r 44 + 1 else if i = 46 /\ r 16 = 4 /\ r 0 = r 45 then 1 else if i = 47 /\ r 16 = 5 then r 47 + r 3 else if i = 48 /\ r 16 = 3 then open_after_read r 0 0 else if i = 48 /\ r 16 = 5 then (if opened_next r h (r 0) (r 3) then 1 else lost_track) else if i = 48 /\ r 16 = 6 then (if r 48 = MOD (r 0) 4294967296 + 1 then lost_track else if r 48 = MOD (r 0) 4294967296 + 1 + read_out then 0 else r 48) else r i"
  exists "0"; exists "F"; exists "h"; conjs
  { unfold [system_answers_def]; conjs
    { intro; have a1 "r 16 = 3" { unfold_at h3 [read_asked_def, call_number_def]; assumption }; unfold [read_answer_def, others_kept_def, failures_counted_def, live_def, framed_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } }
    { intro; have a1 "r 16 = 4" { unfold_at h3 [write_asked_def, call_number_def]; assumption }; unfold [write_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } }
    { intro; have a1 "r 16 = 5" { unfold_at h3 [open_asked_def, call_number_def]; assumption }; unfold [open_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } }
    { intro; have a1 "r 16 = 6" { unfold_at h3 [close_asked_def, call_number_def]; assumption }; unfold [close_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, way_back_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = 1" { simp [a1, h4] } simp [a1, h4] } | { by_cases "r 0 = r 45" { simp [a1, h4] } simp [a1, h4] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h4, h5, h6, h7, h8] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } | { probe; fail } } } }
  { simp }
  unfold [macos_answer_def]; conjs
  { simp [WORD_def] }
  { intro; have n0 "~(i = 0)" { assumption }; have g "~ghost i" { assumption }; unfold_at g [ghost_def]
    have n1 "~(i = 1000)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { left; assumption }; absurd }; have n2 "~(i = 42)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n3 "~(i = 44)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n4 "~(i = 46)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n5 "~(i = 47)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n6 "~(i = 48)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; simp [n0, n1, n2, n3, n4, n5, n6] }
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
