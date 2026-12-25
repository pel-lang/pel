theorem first_way: !c a (b:num). c ==> (if c then a else b) = a
proof intro; simp [h1] qed

theorem lost_reading: !(r:num -> num) v e. r file_open = lost_track ==> open_after_read r v e = lost_track
proof
  intro; unfold_at h1 [file_open_def, lost_track_def]; unfold [open_after_read_def, file_open_def, lost_track_def, read_out_def]
  apply first_way; by_cases "4294967296 <= r 0" { left; assumption }
  right; split { intro; have no "F" { arith }; absurd } { intro; have no "F" { arith }; absurd }
qed

theorem lost_stays: !(r:num -> num) h w v e m room room_size R W. r file_open = lost_track ==> calls_allowed R W r h ==> system_answers room room_size R W r h w v e m ==> w file_open = lost_track
proof
  intro; have lost "r file_open = lost_track" { assumption }
  unfold_at h2 [calls_allowed_def]; unfold_at h3 [system_answers_def]
  cases h2
  { have g "read_answer r h w v e m" { apply h3; assumption }; unfold_at g [read_answer_def]
    have a "w file_open = open_after_read r v e" { assumption }; rewrite [a]; apply lost_reading; assumption }
  { have g "write_answer r h w v e m" { apply h4; assumption }; unfold_at g [write_answer_def, others_kept_def, bytes_read_def, bytes_written_def, error_written_def, rooms_made_def, failures_def]
    have k "w 48 = r 48" { apply h14 >> arith }; unfold [file_open_def]; rewrite [k]; unfold_at lost [file_open_def]; assumption }
  { have g "open_answer r h w v e m" { apply h5; assumption }; unfold_at g [open_answer_def]
    have o "if e = 0 then w names_opened = r names_opened + r 4 /\ w file_open = (if opened_next r h (r 1) (r 4) then v + 1 else lost_track) else w names_opened = r names_opened /\ w file_open = r file_open" { assumption }
    have n "~opened_next r h (r 1) (r 4)" { intro; have b "opened_next r h (r 1) (r 4)" { assumption }; unfold_at b [opened_next_def]; have z "r file_open = 0" { assumption }; unfold_at lost [lost_track_def]; have no "F" { arith }; absurd }
    by_cases "e = 0" { have e0 "e = 0" { assumption }; simp_at o [e0, n]; assumption } have e1 "~(e = 0)" { assumption }; simp_at o [e1]; assumption }
  { have g "close_answer r h w e m" { apply h6; assumption }; unfold_at g [close_answer_def]
    have c "w file_open = (if r file_open = MOD (r 0) 4294967296 + 1 then lost_track else if r file_open = MOD (r 0) 4294967296 + 1 + read_out then 0 else r file_open)" { assumption }
    unfold_at lost [lost_track_def]; have small "MOD (r 0) 4294967296 < 4294967296" { arith }
    have n1 "~(4294967297 = MOD (r 0) 4294967296 + 1)" { intro; have no "F" { arith }; absurd }
    have n2 "~(4294967297 = MOD (r 0) 4294967296 + 1 + read_out)" { unfold [read_out_def]; intro; have no "F" { arith }; absurd }
    rewrite [c, h12, lost_track_def]; simp [n1, n2] }
  have g "map_answer room room_size r h w v e m" { apply h7; assumption }; unfold_at g [map_answer_def, others_kept_def, bytes_read_def, rooms_made_def, failures_def]
  have all "!i. 41 <= i ==> i <= 49 ==> ~(i = 49) ==> ~(i = 49) ==> ~(i = 49) ==> ~(i = 44) ==> w i = r i" { assumption }
  have k "w 48 = r 48" { apply all >> arith }; unfold [file_open_def]; rewrite [k]; unfold_at lost [file_open_def]; assumption
qed

theorem well_ended: !u z c q (g:num -> num) nf vf (r:num -> num) h. ends_well (Mach u z c q g nf vf) r h ==> u result = 0 ==> names_are_arguments r h ==> u file_open = 0 /\ u names_opened = r names_size
proof
  intro; unfold_at h1 [ends_well_def, h2]; have t "0 = 0" { rewrite [reflexive] }
  have all "17008 <= u bytes_read /\ u bytes_read <= r input_size /\ sha256 (input r h) 17008 logic_words /\ (!x. 17008 <= x ==> x < u bytes_read ==> theorem_line (input r h) x ==> line_holds (input r h) 17008 x) /\ (names_are_arguments r h ==> u file_open = 0 /\ u names_opened = r names_size)" { apply h5; assumption }
  cases all; apply h10; assumption
qed

theorem lost_never_ends_well: !u z c q (g:num -> num) nf vf (r:num -> num) h. u file_open = lost_track ==> u result = 0 ==> names_are_arguments r h ==> ~ends_well (Mach u z c q g nf vf) r h
proof
  intro; note w well_ended "u" "z" "c" "q" "g" "nf" "vf" "r" "h"; have o "u file_open = 0 /\ u names_opened = r names_size" { apply w >> assumption }
  cases o; unfold_at h1 [lost_track_def]; have no "F" { arith }; absurd
qed

theorem fewer_never_end_well: !u z c q (g:num -> num) nf vf (r:num -> num) h. ~(u names_opened = r names_size) ==> u result = 0 ==> names_are_arguments r h ==> ~ends_well (Mach u z c q g nf vf) r h
proof
  intro; note w well_ended "u" "z" "c" "q" "g" "nf" "vf" "r" "h"; have o "u file_open = 0 /\ u names_opened = r names_size" { apply w >> assumption }
  cases o; absurd
qed

theorem open_never_ends_well: !u z c q (g:num -> num) nf vf (r:num -> num) h. 0 < u file_open ==> u result = 0 ==> names_are_arguments r h ==> ~ends_well (Mach u z c q g nf vf) r h
proof
  intro; note w well_ended "u" "z" "c" "q" "g" "nf" "vf" "r" "h"; have o "u file_open = 0 /\ u names_opened = r names_size" { apply w >> assumption }
  cases o; have no "F" { arith }; absurd
qed

theorem other_name: !(r:num -> num) h w v m i. open_answer r h w v 0 m ==> i < r 4 ==> ~(h (r names_at + (r names_opened + i)) = h (r 1 + i)) ==> w file_open = lost_track
proof
  intro; unfold_at h1 [open_answer_def]; have n "~opened_next r h (r 1) (r 4)" { intro; have b "opened_next r h (r 1) (r 4)" { assumption }; unfold_at b [opened_next_def]
    have all "!i. i < r 4 ==> r names_opened + i < r names_size /\ h (r names_at + (r names_opened + i)) = h (r 1 + i)" { assumption }
    have g "r names_opened + i < r names_size /\ h (r names_at + (r names_opened + i)) = h (r 1 + i)" { apply all; assumption }; cases g; absurd }
  simp_at h7 [n]; assumption
qed

theorem closed_early: !(r:num -> num) h w e m. close_answer r h w e m ==> r file_open = MOD (r 0) 4294967296 + 1 ==> w file_open = lost_track
proof
  intro; unfold_at h1 [close_answer_def]
  have c "w file_open = (if r file_open = MOD (r 0) 4294967296 + 1 then lost_track else if r file_open = MOD (r 0) 4294967296 + 1 + read_out then 0 else r file_open)" { assumption }
  rewrite [c]; apply first_way; assumption
qed
