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

theorem kept_at: !r w p q o i. others_kept r w p q o ==> 41 <= i ==> i <= 49 ==> ~(i = p) ==> ~(i = q) ==> ~(i = o) ==> ~(i = 44) ==> w i = r i
proof intro; unfold_at h1 [others_kept_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; apply h1 >> assumption qed

theorem counted_is: !r w e. failures_counted r w e ==> w 44 = spec_failures (r 44) e
proof
  intro; unfold_at h1 [failures_counted_def, failures_def]; unfold [spec_failures_def]
  by_cases "e = 0" { simp_at h1 [h2]; simp [h1, h2] }
  by_cases "e = 4" { simp_at h1 [h3]; simp [h1, h3] }
  simp_at h1 [h2, h3]; simp [h1, h2, h3]
qed

theorem read_gives: !r h w v e m. read_answer r h w v e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives1 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 48) m
proof
  intro; unfold_at h1 [read_answer_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]
  have k3 "w 43 = r 43" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k70 "w 47 = r 47" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k6 "w 46 = r 46" { apply kept_at "r" "w" "41" "42" "48" >> { assumption | arith } }
  have k4 "w 44 = spec_failures (r 44) e" { apply counted_is; assumption }
  have k8 "w 48 = spec_reader_read (r 48) (r 0) (r 2) v e" { have g "w 48 = open_after_read r v e" { assumption }; note ri read_is "r" "v" "e"; unfold_at g [ri]; assumption }
  unfold [gives1_def]; conjs >> { assumption | arith | { intro; apply h7 >> assumption } | { intro; apply h8 >> assumption } |
    { intro; have pv "0 < v" { assumption }; simp [h10, pv] } | { intro; have v0 "v = 0" { assumption }; have e0 "e = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp [h10, v0, e0, r2] } |
    { intro; have v0 "v = 0" { assumption }; have e0 "~(e = 0)" { assumption }; simp [h10, v0, e0] } | { intro; have v0 "v = 0" { assumption }; have r2 "r 2 = 0" { assumption }; simp [h10, v0, r2] } }
qed

theorem write_gives: !r h w v e m. write_answer r h w v e m ==> v <= 18446744073709551615 ==> e <= 18446744073709551615 ==> (~(e = 0) ==> v = 0) ==>
  gives2 r h v e (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 48) m
proof
  intro; unfold_at h1 [write_answer_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]
  have k1 "w 41 = r 41" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k2 "w 42 = r 42" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k70 "w 47 = r 47" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k80 "w 48 = r 48" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  have k5 "w 45 = r 45" { apply kept_at "r" "w" "43" "46" "46" >> { assumption | arith } }
  unfold [gives2_def]; conjs >> { assumption | arith | { intro; have o1 "r 0 = 1" { assumption }; simp [h5, o1] } | { intro; have o1 "~(r 0 = 1)" { assumption }; simp [h5, o1] } | { intro; apply h6 >> assumption } | { intro; apply h7 >> assumption } |
    { intro; have ne "~(e = 0)" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; absurd }; simp_at h8 [nc]; apply counted_is; assumption } |
    { intro; have ne "0 < v" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h8 [nc]; apply counted_is; assumption } |
    { intro; have ne "r 2 = 0" { assumption }; have nc "~(e = 0 /\ v = 0 /\ 0 < r 2)" { intro; have no "F" { arith }; absurd }; simp_at h8 [nc]; apply counted_is; assumption } |
    { intro; have e0 "e = 0" { assumption }; have v0 "v = 0" { assumption }; have r2 "0 < r 2" { assumption }; simp_at h8 [e0, v0, r2]; assumption } |
    { unfold [spec_soiled_def]; assumption } }
qed

define moved (r:num -> num) = (\i:num. if i = 0 then r 1 else if i = 1 then r 4 else r i);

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
  note oi opened_is "r" "h" "r 1" "r 4" "v" "e"
  have both "if e = 0 then w names_opened = r names_opened + r 4 /\ w file_open = (if opened_next r h (r 1) (r 4) then v + 1 else lost_track) else w names_opened = r names_opened /\ w file_open = r file_open" { assumption }
  unfold_at both [names_opened_def, file_open_def]; unfold_at oi [file_open_def]
  have turn "spec_reader_opened (r 48) h (r 54) (r 55) (r 47) h (r 1) (r 4) v e = (if e = 0 then (if opened_next r h (r 1) (r 4) then v + 1 else lost_track) else r 48)" { rewrite [h9, reflexive] }
  have k48 "w 48 = spec_reader_opened (r 48) h (r 54) (r 55) (r 47) h (r 1) (r 4) v e" { rewrite [turn]; by_cases "e = 0" { simp_at h8 [h10]; simp [h10]; assumption } simp_at h8 [h10]; simp [h10]; assumption }
  have none "~(e = 0) ==> w 47 = r 47" { intro; have e1 "~(e = 0)" { assumption }; simp_at h8 [e1]; assumption }
  have some "e = 0 ==> w 47 = r 47 + r 4" { intro; have e1 "e = 0" { assumption }; simp_at h8 [e1]; assumption }
  have m0 "moved r 0 = r 1" { simp [moved_def] }
  have m1 "moved r 1 = r 4" { simp [moved_def] }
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
proof intro; unfold_at h1 [asked1_def]; unfold_at h2 [needs1_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [read_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b1, b2, b50, b51, b52, b53, b54, b55]; conjs >> { assumption } qed

theorem asked_2: !R W a r (h:num -> num). asked2 a r ==> needs2 R W a h ==> write_asked R r h
proof intro; unfold_at h1 [asked2_def]; unfold_at h2 [needs2_def]; have b0 "r 0 = a 0" { assumption }; have b1 "r 1 = a 1" { assumption }; have b2 "r 2 = a 2" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [write_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b1, b2, b50, b51, b52, b53, b54, b55]; conjs >> { assumption } qed

theorem asked_3: !R W a r (h:num -> num). asked3 a r ==> needs3 R W a h ==> open_asked R r h
proof intro; unfold_at h1 [asked3_def]; unfold_at h2 [needs3_def]; have b0 "r 1 = a 0" { assumption }; have b4 "r 4 = a 1" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [open_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b4, b50, b51, b52, b53, b54, b55]; conjs >> { assumption | { have e1 "DIFF (a 1) 1 + 1 = a 1" { diffs; arith }; exists "DIFF (a 1) 1"; rewrite [e1]; conjs >> { assumption | { rewrite [reflexive] } } } } qed

theorem asked_4: !R W a r (h:num -> num). asked4 a r ==> needs4 R W a h ==> close_asked r h
proof intro; unfold_at h1 [asked4_def]; unfold_at h2 [needs4_def]; have b0 "r 0 = a 0" { assumption }; have b50 "r 50 = a 50" { assumption }; have b51 "r 51 = a 51" { assumption }; have b52 "r 52 = a 52" { assumption }; have b53 "r 53 = a 53" { assumption }; have b54 "r 54 = a 54" { assumption }; have b55 "r 55 = a 55" { assumption }; unfold [close_asked_def, buffer_def, files_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, names_opened_def, file_open_def, read_out_def, lost_track_def]; rewrite [b0, b50, b51, b52, b53, b54, b55]; conjs >> { assumption } qed

theorem read_as: !room room_size R W r h w v e m d. system_answers room room_size R W r h w v e m ==> linux_answer r v e w d ==> reply R W r h w v e m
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
  right; right; right; left; apply asked_4 "R" "W" "a" >> assumption
qed
