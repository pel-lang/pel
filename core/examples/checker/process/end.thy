theorem inside_apart: !a n b k x y. separate b k a n ==> (x = 0 /\ y = 0 \/ a <= x /\ x + y <= a + n) ==> separate x y b k
proof
  intro; unfold_at h1 [separate_def]; unfold [separate_def]
  by_cases "y = 0" { left; assumption }
  by_cases "k = 0" { right; left; assumption }
  have in "a <= x /\ x + y <= a + n" { cases h2 { absurd } { split >> assumption } }
  cases in; right; right
  have four "k = 0 \/ n = 0 \/ b + k <= a \/ a + n <= b" { assumption }
  cases four { absurd } { have no "F" { arith }; absurd } { right; arith } { left; arith }
qed

theorem turned: !a n b k. separate a n b k ==> separate b k a n
proof intro; unfold_at h1 [separate_def]; unfold [separate_def]; cases h1 { right; left; assumption } { left; assumption } { right; right; right; assumption } { right; right; left; assumption } qed

theorem buffer_opens: !b n h. buffer b n h ==> ordinary b n h /\ n < 9223372036854775808
proof intro; unfold_at h1 [buffer_def]; split >> assumption qed

theorem seated_opens: !room room_size n p r h u m. seated room room_size n p r h u m ==>
  u 30 = p + 296 /\ u 2 = room 0 /\ u 3 = 1606419712 /\ u 4 = room 1 /\ u 5 = 67108864 /\ u 6 = room 2 /\ u 7 = 16777216 /\ u 8 = room 3 /\ u 9 = 5768192 /\
    (u 0 = 0 /\ u 1 = 0 \/ r 31 <= u 0 /\ u 0 + u 1 <= r 31 + n) /\ stage room room_size 4 r h u m /\ (0 < load 8 h (r 31) ==> taken r h (u 0) (u 1))
proof intro; unfold_at h1 [seated_def, spanned_def]; conjs >> assumption qed

theorem stage_opens: !room room_size k r h w m. stage room room_size k r h w m ==> w 31 = r 31 /\ (!i. 41 <= i ==> i <= 48 ==> w i = r i) /\ (!i. 50 <= i ==> i <= 55 ==> w i = r i)
proof intro; unfold_at h1 [stage_def]; conjs >> assumption qed

theorem lifted: !room room_size n p R W r h u m. well_started room room_size n R W r h ==> seated room room_size n p r h u m ==> admitted R W u m
proof
  intro; note po seated_opens "room" "room_size" "n" "p" "r" "h" "u" "m"; cases po
  have st "stage room room_size 4 r h u m" { assumption }
  note so stage_opens "room" "room_size" "4" "r" "h" "u" "m"; cases so
  have ws "well_started room room_size n R W r h" { assumption }
  unfold_at ws [well_started_def, bytes_read_def, stack_end_def, names_opened_def, file_open_def]
  have bufs "!i. i < 9 ==> buffer (area_at room r i) (area_size room_size r n i) h" { assumption }
  have seps "!i j. i < j ==> j < 9 ==> separate (area_at room r i) (area_size room_size r n i) (area_at room r j) (area_size room_size r n j)" { assumption }
  have reads "!i. i < 6 ==> permits R (area_at room r i) (area_size room_size r n i)" { assumption }
  have writes "!i. i < 5 ==> permits W (area_at room r i) (area_size room_size r n i)" { assumption }
  have low "!i. 41 <= i ==> i <= 48 ==> u i = r i" { assumption }
  have far "!i. 50 <= i ==> i <= 55 ==> u i = r i" { assumption }
  have u31 "u 31 = r 31" { assumption }
  have u41 "u 41 = r 41" { apply low >> arith }
  have u47 "u 47 = r 47" { apply low >> arith }
  have u48 "u 48 = r 48" { apply low >> arith }
  have u54 "u 54 = r 54" { apply far >> arith }
  have u55 "u 55 = r 55" { apply far >> arith }
  have u50 "u 50 = r 50" { apply far >> arith }
  have u51 "u 51 = r 51" { apply far >> arith }
  have u52 "u 52 = r 52" { apply far >> arith }
  have u53 "u 53 = r 53" { apply far >> arith }
  have text "u 0 = 0 /\ u 1 = 0 \/ r 31 <= u 0 /\ u 0 + u 1 <= r 31 + n" { assumption }
  have z0 "room_size 0 = 6425678848" { have e "room_size 0 = sized 0" { apply room_sized "room" "4" "r" "h" "u" "m" >> { assumption | arith } }; rewrite [e]; simp [sized_def] }
  have z1 "room_size 1 = 67108864" { have e "room_size 1 = sized 1" { apply room_sized "room" "4" "r" "h" "u" "m" >> { assumption | arith } }; rewrite [e]; simp [sized_def] }
  have z2 "room_size 2 = 16777216" { have e "room_size 2 = sized 2" { apply room_sized "room" "4" "r" "h" "u" "m" >> { assumption | arith } }; rewrite [e]; simp [sized_def] }
  have z3 "room_size 3 = 23072768" { have e "room_size 3 = sized 3" { apply room_sized "room" "4" "r" "h" "u" "m" >> { assumption | arith } }; rewrite [e]; simp [sized_def] }
  have a0 "area_at room r 0 = (room 0)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s0 "area_size room_size r n 0 = 6425678848" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def, z0] }
  have o0 "ordinary (room 0) 6425678848 m /\ 6425678848 < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 0) (area_size room_size r n 0) h" { apply bufs; arith }; unfold_at g [a0, s0]; assumption } }; cases o0
  have reads0 "permits R (room 0) 6425678848" { have g "permits R (area_at room r 0) (area_size room_size r n 0)" { apply reads; arith }; unfold_at g [a0, s0]; assumption }
  have writes0 "permits W (room 0) 6425678848" { have g "permits W (area_at room r 0) (area_size room_size r n 0)" { apply writes; arith }; unfold_at g [a0, s0]; assumption }
  have a1 "area_at room r 1 = (room 1)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s1 "area_size room_size r n 1 = 67108864" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def, z1] }
  have o1 "ordinary (room 1) 67108864 m /\ 67108864 < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 1) (area_size room_size r n 1) h" { apply bufs; arith }; unfold_at g [a1, s1]; assumption } }; cases o1
  have reads1 "permits R (room 1) 67108864" { have g "permits R (area_at room r 1) (area_size room_size r n 1)" { apply reads; arith }; unfold_at g [a1, s1]; assumption }
  have writes1 "permits W (room 1) 67108864" { have g "permits W (area_at room r 1) (area_size room_size r n 1)" { apply writes; arith }; unfold_at g [a1, s1]; assumption }
  have a2 "area_at room r 2 = (room 2)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s2 "area_size room_size r n 2 = 16777216" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def, z2] }
  have o2 "ordinary (room 2) 16777216 m /\ 16777216 < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 2) (area_size room_size r n 2) h" { apply bufs; arith }; unfold_at g [a2, s2]; assumption } }; cases o2
  have reads2 "permits R (room 2) 16777216" { have g "permits R (area_at room r 2) (area_size room_size r n 2)" { apply reads; arith }; unfold_at g [a2, s2]; assumption }
  have writes2 "permits W (room 2) 16777216" { have g "permits W (area_at room r 2) (area_size room_size r n 2)" { apply writes; arith }; unfold_at g [a2, s2]; assumption }
  have a3 "area_at room r 3 = (room 3)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s3 "area_size room_size r n 3 = 23072768" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def, z3] }
  have o3 "ordinary (room 3) 23072768 m /\ 23072768 < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 3) (area_size room_size r n 3) h" { apply bufs; arith }; unfold_at g [a3, s3]; assumption } }; cases o3
  have reads3 "permits R (room 3) 23072768" { have g "permits R (area_at room r 3) (area_size room_size r n 3)" { apply reads; arith }; unfold_at g [a3, s3]; assumption }
  have writes3 "permits W (room 3) 23072768" { have g "permits W (area_at room r 3) (area_size room_size r n 3)" { apply writes; arith }; unfold_at g [a3, s3]; assumption }
  have a4 "area_at room r 4 = (DIFF (r 31) 4096)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s4 "area_size room_size r n 4 = 4096" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have o4 "ordinary (DIFF (r 31) 4096) 4096 m /\ 4096 < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 4) (area_size room_size r n 4) h" { apply bufs; arith }; unfold_at g [a4, s4]; assumption } }; cases o4
  have reads4 "permits R (DIFF (r 31) 4096) 4096" { have g "permits R (area_at room r 4) (area_size room_size r n 4)" { apply reads; arith }; unfold_at g [a4, s4]; assumption }
  have writes4 "permits W (DIFF (r 31) 4096) 4096" { have g "permits W (area_at room r 4) (area_size room_size r n 4)" { apply writes; arith }; unfold_at g [a4, s4]; assumption }
  have a5 "area_at room r 5 = (r 31)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s5 "area_size room_size r n 5 = n" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have o5 "ordinary (r 31) n m /\ n < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 5) (area_size room_size r n 5) h" { apply bufs; arith }; unfold_at g [a5, s5]; assumption } }; cases o5
  have reads5 "permits R (r 31) n" { have g "permits R (area_at room r 5) (area_size room_size r n 5)" { apply reads; arith }; unfold_at g [a5, s5]; assumption }
  have a6 "area_at room r 6 = (r 50)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s6 "area_size room_size r n 6 = (r 51)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have o6 "ordinary (r 50) (r 51) m /\ (r 51) < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 6) (area_size room_size r n 6) h" { apply bufs; arith }; unfold_at g [a6, s6]; assumption } }; cases o6
  have a7 "area_at room r 7 = (r 52)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s7 "area_size room_size r n 7 = (r 53)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have o7 "ordinary (r 52) (r 53) m /\ (r 53) < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 7) (area_size room_size r n 7) h" { apply bufs; arith }; unfold_at g [a7, s7]; assumption } }; cases o7
  have a8 "area_at room r 8 = (r 54)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have s8 "area_size room_size r n 8 = (r 55)" { simp [area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, bytes_read_def] }
  have o8 "ordinary (r 54) (r 55) m /\ (r 55) < 9223372036854775808" { apply buffer_opens; apply buffer_kept "room" "room_size" "4" "r" "h" "u" { assumption } { have g "buffer (area_at room r 8) (area_size room_size r n 8) h" { apply bufs; arith }; unfold_at g [a8, s8]; assumption } }; cases o8
  have q01 "separate (room 0) 6425678848 (room 1) 67108864" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 1) (area_size room_size r n 1)" { apply seps >> arith }; unfold_at g [a0, s0, a1, s1]; assumption }
  have q02 "separate (room 0) 6425678848 (room 2) 16777216" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 2) (area_size room_size r n 2)" { apply seps >> arith }; unfold_at g [a0, s0, a2, s2]; assumption }
  have q03 "separate (room 0) 6425678848 (room 3) 23072768" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 3) (area_size room_size r n 3)" { apply seps >> arith }; unfold_at g [a0, s0, a3, s3]; assumption }
  have q04 "separate (room 0) 6425678848 (DIFF (r 31) 4096) 4096" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 4) (area_size room_size r n 4)" { apply seps >> arith }; unfold_at g [a0, s0, a4, s4]; assumption }
  have q05 "separate (room 0) 6425678848 (r 31) n" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 5) (area_size room_size r n 5)" { apply seps >> arith }; unfold_at g [a0, s0, a5, s5]; assumption }
  have q06 "separate (room 0) 6425678848 (r 50) (r 51)" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 6) (area_size room_size r n 6)" { apply seps >> arith }; unfold_at g [a0, s0, a6, s6]; assumption }
  have q07 "separate (room 0) 6425678848 (r 52) (r 53)" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 7) (area_size room_size r n 7)" { apply seps >> arith }; unfold_at g [a0, s0, a7, s7]; assumption }
  have q08 "separate (room 0) 6425678848 (r 54) (r 55)" { have g "separate (area_at room r 0) (area_size room_size r n 0) (area_at room r 8) (area_size room_size r n 8)" { apply seps >> arith }; unfold_at g [a0, s0, a8, s8]; assumption }
  have q12 "separate (room 1) 67108864 (room 2) 16777216" { have g "separate (area_at room r 1) (area_size room_size r n 1) (area_at room r 2) (area_size room_size r n 2)" { apply seps >> arith }; unfold_at g [a1, s1, a2, s2]; assumption }
  have q13 "separate (room 1) 67108864 (room 3) 23072768" { have g "separate (area_at room r 1) (area_size room_size r n 1) (area_at room r 3) (area_size room_size r n 3)" { apply seps >> arith }; unfold_at g [a1, s1, a3, s3]; assumption }
  have q14 "separate (room 1) 67108864 (DIFF (r 31) 4096) 4096" { have g "separate (area_at room r 1) (area_size room_size r n 1) (area_at room r 4) (area_size room_size r n 4)" { apply seps >> arith }; unfold_at g [a1, s1, a4, s4]; assumption }
  have q15 "separate (room 1) 67108864 (r 31) n" { have g "separate (area_at room r 1) (area_size room_size r n 1) (area_at room r 5) (area_size room_size r n 5)" { apply seps >> arith }; unfold_at g [a1, s1, a5, s5]; assumption }
  have q16 "separate (room 1) 67108864 (r 50) (r 51)" { have g "separate (area_at room r 1) (area_size room_size r n 1) (area_at room r 6) (area_size room_size r n 6)" { apply seps >> arith }; unfold_at g [a1, s1, a6, s6]; assumption }
  have q17 "separate (room 1) 67108864 (r 52) (r 53)" { have g "separate (area_at room r 1) (area_size room_size r n 1) (area_at room r 7) (area_size room_size r n 7)" { apply seps >> arith }; unfold_at g [a1, s1, a7, s7]; assumption }
  have q18 "separate (room 1) 67108864 (r 54) (r 55)" { have g "separate (area_at room r 1) (area_size room_size r n 1) (area_at room r 8) (area_size room_size r n 8)" { apply seps >> arith }; unfold_at g [a1, s1, a8, s8]; assumption }
  have q23 "separate (room 2) 16777216 (room 3) 23072768" { have g "separate (area_at room r 2) (area_size room_size r n 2) (area_at room r 3) (area_size room_size r n 3)" { apply seps >> arith }; unfold_at g [a2, s2, a3, s3]; assumption }
  have q24 "separate (room 2) 16777216 (DIFF (r 31) 4096) 4096" { have g "separate (area_at room r 2) (area_size room_size r n 2) (area_at room r 4) (area_size room_size r n 4)" { apply seps >> arith }; unfold_at g [a2, s2, a4, s4]; assumption }
  have q25 "separate (room 2) 16777216 (r 31) n" { have g "separate (area_at room r 2) (area_size room_size r n 2) (area_at room r 5) (area_size room_size r n 5)" { apply seps >> arith }; unfold_at g [a2, s2, a5, s5]; assumption }
  have q26 "separate (room 2) 16777216 (r 50) (r 51)" { have g "separate (area_at room r 2) (area_size room_size r n 2) (area_at room r 6) (area_size room_size r n 6)" { apply seps >> arith }; unfold_at g [a2, s2, a6, s6]; assumption }
  have q27 "separate (room 2) 16777216 (r 52) (r 53)" { have g "separate (area_at room r 2) (area_size room_size r n 2) (area_at room r 7) (area_size room_size r n 7)" { apply seps >> arith }; unfold_at g [a2, s2, a7, s7]; assumption }
  have q28 "separate (room 2) 16777216 (r 54) (r 55)" { have g "separate (area_at room r 2) (area_size room_size r n 2) (area_at room r 8) (area_size room_size r n 8)" { apply seps >> arith }; unfold_at g [a2, s2, a8, s8]; assumption }
  have q34 "separate (room 3) 23072768 (DIFF (r 31) 4096) 4096" { have g "separate (area_at room r 3) (area_size room_size r n 3) (area_at room r 4) (area_size room_size r n 4)" { apply seps >> arith }; unfold_at g [a3, s3, a4, s4]; assumption }
  have q35 "separate (room 3) 23072768 (r 31) n" { have g "separate (area_at room r 3) (area_size room_size r n 3) (area_at room r 5) (area_size room_size r n 5)" { apply seps >> arith }; unfold_at g [a3, s3, a5, s5]; assumption }
  have q36 "separate (room 3) 23072768 (r 50) (r 51)" { have g "separate (area_at room r 3) (area_size room_size r n 3) (area_at room r 6) (area_size room_size r n 6)" { apply seps >> arith }; unfold_at g [a3, s3, a6, s6]; assumption }
  have q37 "separate (room 3) 23072768 (r 52) (r 53)" { have g "separate (area_at room r 3) (area_size room_size r n 3) (area_at room r 7) (area_size room_size r n 7)" { apply seps >> arith }; unfold_at g [a3, s3, a7, s7]; assumption }
  have q38 "separate (room 3) 23072768 (r 54) (r 55)" { have g "separate (area_at room r 3) (area_size room_size r n 3) (area_at room r 8) (area_size room_size r n 8)" { apply seps >> arith }; unfold_at g [a3, s3, a8, s8]; assumption }
  have q45 "separate (DIFF (r 31) 4096) 4096 (r 31) n" { have g "separate (area_at room r 4) (area_size room_size r n 4) (area_at room r 5) (area_size room_size r n 5)" { apply seps >> arith }; unfold_at g [a4, s4, a5, s5]; assumption }
  have q46 "separate (DIFF (r 31) 4096) 4096 (r 50) (r 51)" { have g "separate (area_at room r 4) (area_size room_size r n 4) (area_at room r 6) (area_size room_size r n 6)" { apply seps >> arith }; unfold_at g [a4, s4, a6, s6]; assumption }
  have t46 "separate (r 50) (r 51) (DIFF (r 31) 4096) 4096" { apply turned; assumption }
  have q47 "separate (DIFF (r 31) 4096) 4096 (r 52) (r 53)" { have g "separate (area_at room r 4) (area_size room_size r n 4) (area_at room r 7) (area_size room_size r n 7)" { apply seps >> arith }; unfold_at g [a4, s4, a7, s7]; assumption }
  have q48 "separate (DIFF (r 31) 4096) 4096 (r 54) (r 55)" { have g "separate (area_at room r 4) (area_size room_size r n 4) (area_at room r 8) (area_size room_size r n 8)" { apply seps >> arith }; unfold_at g [a4, s4, a8, s8]; assumption }
  have t47 "separate (r 52) (r 53) (DIFF (r 31) 4096) 4096" { apply turned; assumption }
  have t48 "separate (r 54) (r 55) (DIFF (r 31) 4096) 4096" { apply turned; assumption }
  have x0 "separate (u 0) (u 1) (room 0) 6425678848" { apply inside_apart "r 31" "n" >> assumption }
  have x1 "separate (u 0) (u 1) (room 1) 67108864" { apply inside_apart "r 31" "n" >> assumption }
  have x2 "separate (u 0) (u 1) (room 2) 16777216" { apply inside_apart "r 31" "n" >> assumption }
  have x3 "separate (u 0) (u 1) (room 3) 23072768" { apply inside_apart "r 31" "n" >> assumption }
  have x4 "separate (u 0) (u 1) (DIFF (r 31) 4096) 4096" { apply inside_apart "r 31" "n" >> assumption }
  have xo "ordinary (u 0) (u 1) m /\ u 1 < 9223372036854775808"
  { have own "ordinary (r 31) n m" { assumption }; unfold_at own [ordinary_def]; have by "!i. i < n ==> m (r 31 + i) < 256" { assumption }
    have big "WORD = 18446744073709551616" { simp [WORD_def] }
    unfold [ordinary_def]; cases text { conjs { arith } { intro; have no "F" { arith }; absurd } { arith } }
    conjs { arith } { intro; have g "m (r 31 + DIFF (u 0 + i) (r 31)) < 256" { apply by; diffs; arith }; have e "r 31 + DIFF (u 0 + i) (r 31) = u 0 + i" { diffs; arith }; unfold_at g [e]; assumption } { arith } }
  cases xo
  have xr "permits R (u 0) (u 1)"
  { unfold [permits_def]; intro; cases text { have no "F" { arith }; absurd } apply permits_at "R" "r 31" "n" >> { assumption | arith } }
  have k0 "1606419712 * 4 = 6425678848" { arith }
  have k1 "5768192 * 4 = 23072768" { arith }
  have i2 "u 2 = room 0" { assumption }
  have i3 "u 3 = 1606419712" { assumption }
  have i4 "u 4 = room 1" { assumption }
  have i5 "u 5 = 67108864" { assumption }
  have i6 "u 6 = room 2" { assumption }
  have i7 "u 7 = 16777216" { assumption }
  have i8 "u 8 = room 3" { assumption }
  have i9 "u 9 = 5768192" { assumption }
  have own "ordinary (r 31) n m" { assumption }; unfold_at own [ordinary_def]
  unfold [admitted_def]; rewrite [i2, i3, i4, i5, i6, i7, i8, i9, u31, u41, u47, u48, u50, u51, u52, u53, u54, u55, k0, k1]
  conjs >> { assumption | arith | { diffs; arith } }
qed

theorem start_extent: !xs. extent (start xs) = 880 + extent xs
proof intro; simp [start_def, start_code_bytes_def, start_text_bytes_def, extent_def] >> arith qed

theorem start_facts: !f p. installed start_code f p ==> f p = Ldrx 19 0 /\ f (p + 4) = Spadd 20 8 /\ f (p + 8) = Movz 0 0 /\ f (p + 12) = Movz 1 5120 /\ f (p + 16) = Ext (Movw 1 3 1 1 32512) /\ f (p + 20) = Ext (Movw 1 3 1 2 1) /\ f (p + 24) = Movz 2 3 /\ f (p + 28) = Ext (Movw 1 0 4 0 0) /\ f (p + 32) = Movz 5 0 /\ f (p + 36) = Movz 3 16418 /\ f (p + 40) = Movz 8 222 /\ f (p + 48) = Ext (AddI 1 0 1 31 0 4095) /\ f (p + 52) = Bhs 252 /\ f (p + 56) = Mov 21 0 /\ f (p + 60) = Movz 0 0 /\ f (p + 64) = Movz 1 0 /\ f (p + 68) = Ext (Movw 1 3 1 1 1024) /\ f (p + 72) = Movz 2 3 /\ f (p + 76) = Ext (Movw 1 0 4 0 0) /\ f (p + 80) = Movz 5 0 /\ f (p + 84) = Movz 3 16418 /\ f (p + 88) = Movz 8 222 /\ f (p + 96) = Ext (AddI 1 0 1 31 0 4095) /\ f (p + 100) = Bhs 216 /\ f (p + 104) = Mov 22 0 /\ f (p + 108) = Movz 0 0 /\ f (p + 112) = Movz 1 0 /\ f (p + 116) = Ext (Movw 1 3 1 1 256) /\ f (p + 120) = Movz 2 3 /\ f (p + 124) = Ext (Movw 1 0 4 0 0) /\ f (p + 128) = Movz 5 0 /\ f (p + 132) = Movz 3 16418 /\ f (p + 136) = Movz 8 222 /\ f (p + 144) = Ext (AddI 1 0 1 31 0 4095) /\ f (p + 148) = Bhs 180 /\ f (p + 152) = Mov 23 0 /\ f (p + 156) = Movz 0 0 /\ f (p + 160) = Movz 1 4096 /\ f (p + 164) = Ext (Movw 1 3 1 1 352) /\ f (p + 168) = Movz 2 3 /\ f (p + 172) = Ext (Movw 1 0 4 0 0) /\ f (p + 176) = Movz 5 0 /\ f (p + 180) = Movz 3 16418 /\ f (p + 184) = Movz 8 222 /\ f (p + 192) = Ext (AddI 1 0 1 31 0 4095) /\ f (p + 196) = Bhs 144 /\ f (p + 200) = Mov 24 0 /\ f (p + 204) = Movz 0 0 /\ f (p + 208) = Movz 1 0 /\ f (p + 212) = Cbz 19 32 /\ f (p + 216) = Ext (Ldst 3 1 0 20 0 0) /\ f (p + 220) = Subi 8 19 1 /\ f (p + 224) = Ldrq 8 20 8 /\ f (p + 228) = Ext (Ldst 0 1 9 8 2 1) /\ f (p + 232) = Ext (Cbr 0 1 9 18446744073709551612) /\ f (p + 236) = Sub 1 8 0 /\ f (p + 240) = Ext (Tbr 1 1 63 112) /\ f (p + 244) = Mov 2 21 /\ f (p + 248) = Movz 3 1280 /\ f (p + 252) = Ext (Movw 1 3 3 1 24512) /\ f (p + 256) = Mov 4 22 /\ f (p + 260) = Movz 5 0 /\ f (p + 264) = Ext (Movw 1 3 5 1 1024) /\ f (p + 268) = Mov 6 23 /\ f (p + 272) = Movz 7 0 /\ f (p + 276) = Ext (Movw 1 3 7 1 256) /\ f (p + 280) = Mov 8 24 /\ f (p + 284) = Movz 9 1024 /\ f (p + 288) = Ext (Movw 1 3 9 1 88) /\ f (p + 292) = Ext (Bl 588) /\ f (p + 296) = Movz 8 94 /\ f (p + 304) = Adr 1 80 /\ f (p + 308) = Movz 2 112 /\ f (p + 312) = Branch 52 /\ f (p + 316) = Adr 1 180 /\ f (p + 320) = Movz 2 116 /\ f (p + 324) = Branch 40 /\ f (p + 328) = Adr 1 284 /\ f (p + 332) = Movz 2 114 /\ f (p + 336) = Branch 28 /\ f (p + 340) = Ext (Pcrel 0 1 386) /\ f (p + 344) = Movz 2 116 /\ f (p + 348) = Branch 16 /\ f (p + 352) = Ext (Pcrel 0 1 490) /\ f (p + 356) = Movz 2 34 /\ f (p + 360) = Branch 4 /\ f (p + 364) = Movz 0 2 /\ f (p + 368) = Movz 8 64 /\ f (p + 376) = Movz 0 125 /\ f (p + 380) = Branch 18446744073709551532
proof intro; unfold_at h1 [start_code_def, installed_def, add_assoc]; simp_at h1 []; conjs >> assumption qed

theorem obeys_follow: !ring ask rep answer R W s P Q. obeys ring ask rep answer R W s Q ==> (!t. Q t ==> obeys ring ask rep answer R W t P) ==> obeys ring ask rep answer R W s P
proof
  intro; unfold [obeys_def]; intro; unfold_at h1 [obeys_def]
  apply h1 "X" { intro; have o "obeys ring ask rep answer R W s' P" { apply h2; assumption }; unfold_at o [obeys_def]; apply h7 >> assumption } { assumption } { assumption }
qed

theorem same_input: !r h. input r h = text h (r 50) (r 51)
proof intro; unfold [input_def, text_def, input_at_def, input_size_def] qed

theorem text_kept: !h m a n. (!x. a <= x ==> x < a + n ==> m x = h x) ==> text m a n = text h a n
proof
  intro; apply ext_eq; intro; unfold [text_def]; by_cases "x < n" { have e "m (a + x) = h (a + x)" { apply h1 >> arith }; simp [h2, e] } simp [h2]
qed

theorem bytes_clean: !h a n. ordinary a n h ==> clean h a n
proof
  intro; unfold_at h1 [ordinary_def]; unfold [clean_def, text_def]; intro
  by_cases "i < n" { simp [h3]; apply h2; assumption } simp [h3]
qed

theorem area_same: !room room_size k r h w m b n x. stage room room_size k r h w m ==> k <= 4 ==> (!i. i < 4 ==> separate (room i) (room_size i) b n) ==>
  b <= x ==> x < b + n ==> m x = h x
proof
  intro; unfold_at h1 [stage_def]
  have bm "!x. m x = h x \/ (m x = 0 /\ ?i. i < k /\ byte_in (room i) (room_size i) x)" { assumption }
  note bx bm "x"; cases bx { assumption }
  have at "byte_in (room i) (room_size i) x" { assumption }
  note atb byte_at "room i" "room_size i" "x"; cases atb
  have sp "separate (room i) (room_size i) b n" { have all "!i. i < 4 ==> separate (room i) (room_size i) b n" { assumption }; apply all; arith }
  unfold_at sp [separate_def]; have no "F" { have four "room_size i = 0 \/ n = 0 \/ room i + room_size i <= b \/ b + n <= room i" { assumption }; cases four >> arith }; absurd
qed

theorem rooms_apart: !room room_size n R W r h j b k. well_started room room_size n R W r h ==> 3 < j ==> j < 9 ==> area_at room r j = b ==> area_size room_size r n j = k ==>
  !i. i < 4 ==> separate (room i) (room_size i) b k
proof
  intro; unfold_at h1 [well_started_def]
  have seps "!i j. i < j ==> j < 9 ==> separate (area_at room r i) (area_size room_size r n i) (area_at room r j) (area_size room_size r n j)" { assumption }
  have eb "area_at room r j = b" { assumption }
  have ek "area_size room_size r n j = k" { assumption }
  have g "separate (area_at room r i) (area_size room_size r n i) (area_at room r j) (area_size room_size r n j)" { apply seps >> arith }
  have i4 "i < 4" { assumption }
  have ai "area_at room r i = room i" { simp [area_at_def, i4] }
  have si "area_size room_size r n i = room_size i" { simp [area_size_def, i4] }
  unfold_at g [ai, si, eb, ek]; assumption
qed

theorem not_in: !W b n x. permits W b n ==> ~W x ==> ~byte_in b n x
proof intro; intro; unfold_at h3 [byte_in_def]; have wx "W x" { apply permits_at "W" "b" "n" >> assumption }; absurd qed

theorem none_of: !a b c d. ~a ==> ~b ==> ~c ==> ~d ==> ~(a \/ b \/ c \/ d)
proof intro; intro; cases h5 >> absurd qed

theorem wish_here: !room room_size n p R W r h u m. well_started room room_size n R W r h ==> seated room room_size n p r h u m ==> names_are_arguments r h ==>
  spec_names_asked (u 1) m (u 54) (u 55) m (u 0) (u 1) = r 55
proof
  intro
  have wish "names_are_arguments r h" { assumption }
  unfold_at wish [names_are_arguments_def, stack_end_def, names_at_def, names_size_def]
  note po seated_opens "room" "room_size" "n" "p" "r" "h" "u" "m"; cases po
  have st "stage room room_size 4 r h u m" { assumption }
  note so stage_opens "room" "room_size" "4" "r" "h" "u" "m"; cases so
  have far "!i. 50 <= i ==> i <= 55 ==> u i = r i" { assumption }
  have u54 "u 54 = r 54" { apply far >> arith }
  have u55 "u 55 = r 55" { apply far >> arith }
  have count "load 8 h (r 31) = k + 3" { assumption }
  have tk "taken r h (u 0) (u 1)" { have g "0 < load 8 h (r 31) ==> taken r h (u 0) (u 1)" { assumption }; apply g; rewrite [count]; arith }
  unfold_at tk [taken_def, count]
  have ws "well_started room room_size n R W r h" { assumption }
  have apart5 "!i. i < 4 ==> separate (room i) (room_size i) (r 31) n" { apply rooms_apart "room" "room_size" "n" "R" "W" "r" "h" "5" >> { assumption | arith | { simp [area_at_def, area_size_def, stack_end_def] } } }
  have apart8 "!i. i < 4 ==> separate (room i) (room_size i) (r 54) (r 55)" { apply rooms_apart "room" "room_size" "n" "R" "W" "r" "h" "8" >> { assumption | arith | { simp [area_at_def, area_size_def, names_at_def, names_size_def] } } }
  have wo "well_started room room_size n R W r h" { assumption }
  unfold_at wo [well_started_def]
  have bufs "!i. i < 9 ==> buffer (area_at room r i) (area_size room_size r n i) h" { assumption }
  have a5 "area_at room r 5 = r 31" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }
  have s5 "area_size room_size r n 5 = n" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
  have b5 "buffer (r 31) n h" { have g "buffer (area_at room r 5) (area_size room_size r n 5) h" { apply bufs; arith }; unfold_at g [a5, s5]; assumption }
  unfold_at b5 [buffer_def, ordinary_def]
  have bytes "!i. i < n ==> h (r 31 + i) < 256" { assumption }
  have ended "u 0 + u 1 = z + 1" { assumption }
  have in "r 31 <= u 0 /\ u 0 + u 1 <= r 31 + n" { have two "u 0 = 0 /\ u 1 = 0 \/ r 31 <= u 0 /\ u 0 + u 1 <= r 31 + n" { assumption }; cases two { have no "F" { arith }; absurd } { split >> assumption } }
  cases in
  have first "argument r h 0 = u 0" { unfold [argument_def, stack_end_def]; arith }
  have last "argument r h (k + 2) = load 8 h (r 31 + 8 * (k + 3))" { unfold [argument_def, stack_end_def]; have q "r 31 + 8 * (k + 2 + 1) = r 31 + 8 * (k + 3)" { arith }; rewrite [q, reflexive] }
  have each "!i. i < k + 3 ==> argument r h i <= e i /\ h (e i) = 0 /\ (!x. argument r h i <= x ==> x < e i ==> ~(h x = 0))" { assumption }
  have own "argument r h (k + 2) <= e (k + 2) /\ h (e (k + 2)) = 0 /\ (!x. argument r h (k + 2) <= x ==> x < e (k + 2) ==> ~(h x = 0))" { apply each; arith }
  unfold_at own [last]
  have same "z = e (k + 2)" { apply same_end "h" "load 8 h (r 31 + 8 * (k + 3))" >> assumption }
  have words "words_at h (argument r h) e k" { unfold [words_at_def]; split >> assumption }
  have goal "spec_names_asked (u 1) m (r 54) (r 55) m (argument r h 0) (u 1) = r 55"
  { apply wish_meant "h" "m" "k" "argument r h" "e" >> { assumption | arith | { rewrite [first]; arith } |
    { rewrite [first]; intro; conjs { apply area_same "room" "room_size" "4" "r" "h" "u" "m" "r 31" "n" >> { assumption | arith } }
      { have g "h (r 31 + DIFF x (r 31)) < 256" { apply bytes; diffs; arith }; have q "r 31 + DIFF x (r 31) = x" { diffs; arith }; unfold_at g [q]; assumption } } |
    { intro; apply area_same "room" "room_size" "4" "r" "h" "u" "m" "r 54" "r 55" >> { assumption | arith } } } }
  unfold_at goal [first]; rewrite [u54, u55]; assumption
qed

theorem comes_back: !room room_size n p R W r h u m t. well_started room room_size n R W r h ==> seated room room_size n p r h u m ==> expected u m t ==>
  ?w z c g nf vf. t = Mach w z c (p + 296) g nf vf /\ w 0 <= 2 /\
    (w 0 = 0 ==> 17008 <= w 41 /\ w 41 <= r 51 /\ sha256 (input r h) 17008 logic_words /\ (!x. 17008 <= x ==> x < w 41 ==> theorem_line (input r h) x ==> line_holds (input r h) 17008 x) /\ (names_are_arguments r h ==> w 48 = 0 /\ w 47 = r 55)) /\ (!x. ~W x ==> g x = m x)
proof
  intro
  have ad "admitted R W u m" { apply lifted "room" "room_size" "n" "p" "R" "W" "r" "h" >> assumption }
  unfold_at ad [admitted_def]
  note po seated_opens "room" "room_size" "n" "p" "r" "h" "u" "m"; cases po
  have st "stage room room_size 4 r h u m" { assumption }
  note so stage_opens "room" "room_size" "4" "r" "h" "u" "m"; cases so
  have far "!i. 50 <= i ==> i <= 55 ==> u i = r i" { assumption }
  have u50 "u 50 = r 50" { apply far >> arith }
  have u51 "u 51 = r 51" { apply far >> arith }
  have u31 "u 31 = r 31" { assumption }
  have ex "expected u m t" { assumption }
  unfold_at ex [expected_def, agreed_def]
  have full "settles t (\u'. u' 0 = v /\ u' 41 = also41 /\ u' 42 = also42 /\ u' 43 = also43 /\ u' 44 = also44 /\ u' 45 = also45 /\ u' 46 = also46 /\ u' 47 = also47 /\ u' 48 = also48 /\ (!i. 19 <= i ==> ~passing i ==> u' i = u i)) m' (u 30)" { assumption }
  have less "settles t (\w. w 0 = v /\ w 41 = also41 /\ w 47 = also47 /\ w 48 = also48) m' (u 30)"
  { apply settles_weaken "t" "\u'. u' 0 = v /\ u' 41 = also41 /\ u' 42 = also42 /\ u' 43 = also43 /\ u' 44 = also44 /\ u' 45 = also45 /\ u' 46 = also46 /\ u' 47 = also47 /\ u' 48 = also48 /\ (!i. 19 <= i ==> ~passing i ==> u' i = u i)" { intro; conjs >> assumption } { assumption } }
  have shape "?x x1 x2 x3 x4. t = Mach x x1 x2 (u 30) m' x3 x4 /\ x 0 = v /\ x 41 = also41 /\ x 47 = also47 /\ x 48 = also48" { apply landed "t" "\w. w 0 = v /\ w 41 = also41 /\ w 47 = also47 /\ w 48 = also48" "m'" "u 30"; assumption }
  cases shape
  have u30 "u 30 = p + 296" { assumption }
  have w0 "x 0 = v" { assumption }
  have w41 "x 41 = also41" { assumption }
  have w47 "x 47 = also47" { assumption }
  have w48 "x 48 = also48" { assumption }
  exists "x"; exists "x1"; exists "x2"; exists "m'"; exists "x3"; exists "x4"
  have tt "t = Mach x x1 x2 (p + 296) m' x3 x4" { have t1 "t = Mach x x1 x2 (u 30) m' x3 x4" { assumption }; unfold_at t1 [u30]; assumption }
  split { assumption }
  rewrite [w0, w41, w47, w48]; split { assumption }
  have ws "well_started room room_size n R W r h" { assumption }
  have apart "!i. i < 4 ==> separate (room i) (room_size i) (r 50) (r 51)"
  { apply rooms_apart "room" "room_size" "n" "R" "W" "r" "h" "6" >> { assumption | arith | { simp [area_at_def, area_size_def, input_at_def, input_size_def] } } }
  have same "text m (r 50) (r 51) = text h (r 50) (r 51)" { apply text_kept; intro; apply area_same "room" "room_size" "4" "r" "h" "u" "m" "r 50" "r 51" >> { assumption | arith } }
  have oi "ordinary (u 50) (u 51) m" { assumption }
  have cl "clean m (u 50) (u 51)" { apply bytes_clean; assumption }
  have shown "v = 0 ==> spec_shown_files m (u 50) (u 51) (load 4 rest (u 2)) also41 = 1" { assumption }
  have fits "v = 0 ==> also41 <= u 51" { assumption }
  have k0 "permits W (u 2) (u 3 * 4)" { assumption }
  have k1 "permits W (u 4) (u 5)" { assumption }
  have k2 "permits W (u 6) (u 7)" { assumption }
  have k3 "permits W (u 8) (u 9 * 4)" { assumption }
  have k4 "permits W (DIFF (u 31) 4096) 4096" { assumption }
  have off "!x. ~byte_in (DIFF (u 31) 4096) 4096 x ==> m' x = rest x" { assumption }
  have fr "framed (\x. byte_in (u 2) (u 3 * 4) x \/ byte_in (u 4) (u 5) x \/ byte_in (u 6) (u 7) x \/ byte_in (u 8) (u 9 * 4) x) m rest" { assumption }
  unfold_at fr [framed_def]
  have fr2 "!x. ~(byte_in (u 2) (u 3 * 4) x \/ byte_in (u 4) (u 5) x \/ byte_in (u 6) (u 7) x \/ byte_in (u 8) (u 9 * 4) x) ==> rest x = m x" { assumption }
  split
  { intro; have v0 "v = 0" { assumption }
    have wish "names_are_arguments r h ==> also48 = 0 /\ also47 = r 55"
    { intro; have here "spec_names_asked (u 1) m (u 54) (u 55) m (u 0) (u 1) = r 55" { apply wish_here "room" "room_size" "n" "p" "R" "W" "r" "h" "u" "m" >> assumption }
      have k55 "u 55 = r 55" { apply far >> arith }; have l55 "u 55 < 9223372036854775808" { assumption }
      have some "~(spec_names_asked (u 1) m (u 54) (u 55) m (u 0) (u 1) = 18446744073709551615)" { rewrite [here]; arith }
      have g48 "v = 0 ==> ~(spec_names_asked (u 1) m (u 54) (u 55) m (u 0) (u 1) = 18446744073709551615) ==> also48 = 0" { assumption }
      have g47 "v = 0 ==> ~(spec_names_asked (u 1) m (u 54) (u 55) m (u 0) (u 1) = 18446744073709551615) ==> also47 = spec_names_asked (u 1) m (u 54) (u 55) m (u 0) (u 1)" { assumption }
      split { apply g48 >> assumption } { have g "also47 = spec_names_asked (u 1) m (u 54) (u 55) m (u 0) (u 1)" { apply g47 >> assumption }; rewrite [g]; assumption } }
    have least "17008 <= also41" { have g "v = 0 ==> 17008 <= also41" { assumption }; apply g; assumption }
    have most "also41 <= u 51" { apply fits; assumption }
    have logic "spec_is_logic m (u 50) 17008 = 1" { have g "v = 0 ==> spec_is_logic m (u 50) 17008 = 1" { assumption }; apply g; assumption }
    split { assumption }
    split { have f1 "also41 <= u 51" { assumption }; unfold_at f1 [u51]; assumption }
    have t0 "input r h = text m (u 50) (u 51)" { rewrite [same_input, u50, u51, same, reflexive] }
    rewrite [t0]; split { apply known_start "m" "u 50" "u 51" "also41" >> assumption }
    split { intro; apply every_line_holds "m" "u 50" "u 51" "load 4 rest (u 2)" "also41" >> { assumption | { apply shown; assumption } } } { assumption } }
  intro; have a "m' x' = rest x'" { apply off; apply not_in "W" >> assumption }
  have b "rest x' = m x'" { apply fr2
    have n0 "~byte_in (u 2) (u 3 * 4) x'" { apply not_in "W" >> assumption }
    have n1 "~byte_in (u 4) (u 5) x'" { apply not_in "W" >> assumption }
    have n2 "~byte_in (u 6) (u 7) x'" { apply not_in "W" >> assumption }
    have n3 "~byte_in (u 8) (u 9 * 4) x'" { apply not_in "W" >> assumption }
    apply none_of >> assumption }
  rewrite [a, b, reflexive]
qed

theorem code_here: !image h p. aligned p ==> loaded (start image) h p ==> installed start_code (within p (p + extent (start image)) (fetch h)) p
proof
  intro; have ex "extent (start image) = 880 + extent image" { apply start_extent }
  have len "size start_code = 384" { simp [start_code_def, size_def] }
  have got "installed start_code (fetch h) p" { have ld "loaded (start image) h p" { assumption }; unfold_at ld [start_def]; apply start_decodes "start_text_bytes image" >> assumption }
  apply installed_within { assumption } { arith } { rewrite [len, ex]; arith }
qed

theorem exits: !image room room_size p R W r h w z c g nf vf. aligned p ==> loaded (start image) g p ==> p + extent (start image) < WORD ==> untouched W p (p + extent (start image)) ==>
  w 0 <= 2 ==> (w 0 = 0 ==> 17008 <= w 41 /\ w 41 <= r 51 /\ sha256 (input r h) 17008 logic_words /\ (!x. 17008 <= x ==> x < w 41 ==> theorem_line (input r h) x ==> line_holds (input r h) 17008 x) /\ (names_are_arguments r h ==> w 48 = 0 /\ w 47 = r 55)) ==>
  obeys 0 calls_allowed (system_answers room room_size) linux_answer R W (Mach w z c (p + 296) g nf vf) (\t. ends_well t r h)
proof
  intro
  have ex "extent (start image) = 880 + extent image" { apply start_extent }
  have code "installed start_code (within p (p + extent (start image)) (fetch g)) p" { apply code_here >> assumption }
  note sf start_facts "within p (p + extent (start image)) (fetch g)" "p"; cases sf
  note sp start_parts "g" "p" "image"; cases sp
  apply acts_obeys "0" "calls_allowed" "system_answers room room_size" "linux_answer" "R" "W" "p" "p + extent (start image)" "g"
  { apply s_movz "p + 300" "8" "94" { assumption } { arith } { arith }
    apply acts_leave; unfold [ends_well_def, call_number_def, result_def, bytes_read_def, input_size_def, names_opened_def, file_open_def, names_size_def]
    have m0 "MOD (w 0) 256 = w 0" { apply arith_mod "w 0" "256" "0" "w 0" >> arith }
    have e0 "UPDATE w 8 94 0 = w 0" { apply up_other; arith }
    have e1 "UPDATE w 8 94 41 = w 41" { apply up_other; arith }
    have e8 "UPDATE w 8 94 8 = 94" { apply up_same }
    have e47 "UPDATE w 8 94 47 = w 47" { apply up_other; arith }
    have e48 "UPDATE w 8 94 48 = w 48" { apply up_other; arith }
    rewrite [e0, e1, e8, e47, e48, m0]; conjs >> { assumption | { rewrite [reflexive] } } } { assumption } { intro; rewrite [memory_def] }
qed

theorem obeys_done: !ring ask rep answer R W s P. P s ==> obeys ring ask rep answer R W s P
proof intro; unfold [obeys_def]; intro; apply h2; assumption qed

theorem process_runs: !image. guaranteed image ==> !room room_size n R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded (start image) h p ==> p + extent (start image) < WORD ==> untouched W p (p + extent (start image)) ==> readable_image R p (start image) ==>
    well_started room room_size n R W r h ==>
    obeys 0 calls_allowed (system_answers room room_size) linux_answer R W (Mach r z c p h nf vf) (\t. ends_well t r h)
proof
  intro
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have ex "extent (start image) = 880 + extent image" { apply start_extent }
  have ld "loaded (start image) h p" { assumption }
  have al "aligned p" { assumption }
  have ws "well_started room room_size n R W r h" { assumption }
  have lim "p + extent (start image) < WORD" { assumption }
  have un "untouched W p (p + extent (start image))" { assumption }
  have rd "permits R p (extent (start image))" { have g "readable_image R p (start image)" { assumption }; unfold_at g [readable_image_def]; assumption }
  have run "obeys 0 calls_allowed (system_answers room room_size) linux_answer R W (Mach r z c p h nf vf) (\t. (?u z c m nf vf. t = Mach u z c (p + 880) m nf vf /\ seated room room_size n p r h u m) \/ ends_well t r h)"
  { apply acts_obeys "0" "calls_allowed" "system_answers room room_size" "linux_answer" "R" "W" "p" "p + extent (start image)" "h"
    { have code "installed start_code (within p (p + extent (start image)) (fetch h)) p" { apply code_here >> assumption }
      note sf start_facts "within p (p + extent (start image)) (fetch h)" "p"; cases sf
      note sp start_parts "h" "p" "image"; cases sp
      have wo "well_started room room_size n R W r h" { assumption }
      unfold_at wo [well_started_def, stack_end_def, bytes_read_def, rooms_made_def, names_opened_def, file_open_def]
      have bufs "!i. i < 9 ==> buffer (area_at room r i) (area_size room_size r n i) h" { assumption }
      have writes "!i. i < 5 ==> permits W (area_at room r i) (area_size room_size r n i)" { assumption }
      have reads "!i. i < 6 ==> permits R (area_at room r i) (area_size room_size r n i)" { assumption }
      have rooms_w "!i. i < 4 ==> permits W (room i) (room_size i)"
      { intro; have i4 "i < 4" { assumption }; have g "permits W (area_at room r i) (area_size room_size r n i)" { apply writes; arith }
        have ai "area_at room r i = room i" { simp [area_at_def, i4] }; have si "area_size room_size r n i = room_size i" { simp [area_size_def, i4] }; unfold_at g [ai, si]; assumption }
      have a5 "area_at room r 5 = r 31" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }
      have s5 "area_size room_size r n 5 = n" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
      have a6 "area_at room r 6 = r 50" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }
      have s6 "area_size room_size r n 6 = r 51" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
      have a7 "area_at room r 7 = r 52" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }
      have s7 "area_size room_size r n 7 = r 53" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
      have b5 "buffer (r 31) n h" { have g "buffer (area_at room r 5) (area_size room_size r n 5) h" { apply bufs; arith }; unfold_at g [a5, s5]; assumption }
      have b6 "buffer (r 50) (r 51) h" { have g "buffer (area_at room r 6) (area_size room_size r n 6) h" { apply bufs; arith }; unfold_at g [a6, s6]; assumption }
      have b7 "buffer (r 52) (r 53) h" { have g "buffer (area_at room r 7) (area_size room_size r n 7) h" { apply bufs; arith }; unfold_at g [a7, s7]; assumption }
      have a8 "area_at room r 8 = r 54" { simp [area_at_def, input_at_def, output_at_def, names_at_def, stack_end_def] }
      have s8 "area_size room_size r n 8 = r 55" { simp [area_size_def, input_size_def, output_size_def, names_size_def] }
      have b8 "buffer (r 54) (r 55) h" { have g "buffer (area_at room r 8) (area_size room_size r n 8) h" { apply bufs; arith }; unfold_at g [a8, s8]; assumption }
      have p5 "permits R (r 31) n" { have g "permits R (area_at room r 5) (area_size room_size r n 5)" { apply reads; arith }; unfold_at g [a5, s5]; assumption }
      have fl "files r h" { unfold [files_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; conjs >> assumption }
      have sep5 "!i. i < 4 ==> separate (room i) (room_size i) (r 31) n" { apply rooms_apart "room" "room_size" "n" "R" "W" "r" "h" "5" >> { assumption | arith } }
      apply begins "p" "p + extent (start image)" "room" "room_size" "n" "r" "h" >> { assumption | arith | { intro; apply permits_at "R" "p" "extent (start image)" >> assumption } | { intro_as "u5"; intro_as "z5"; intro_as "c5"; intro_as "m5"; intro_as "nf5"; intro_as "vf5"; intro; left; exists "u5"; exists "z5"; exists "c5"; exists "m5"; exists "nf5"; exists "vf5"; split { rewrite [reflexive] } { assumption } } |
        { intro_as "u5"; intro_as "z5"; intro_as "c5"; intro_as "m5"; intro_as "nf5"; intro_as "vf5"; intro; right; unfold [ends_well_def, call_number_def, result_def]; conjs { assumption } { assumption } { intro; have u0 "u5 0 = 125" { assumption }; have m5 "MOD (u5 0) 256 = 125" { rewrite [u0]; arith }; have no "F" { arith }; absurd } } | { unfold [places_def]; conjs >> { assumption | arith } } } } { assumption } { intro; rewrite [memory_def] } }
  apply obeys_follow "0" "calls_allowed" "system_answers room room_size" "linux_answer" "R" "W" "Mach r z c p h nf vf" "\t. ends_well t r h" "\t. (?u z c m nf vf. t = Mach u z c (p + 880) m nf vf /\ seated room room_size n p r h u m) \/ ends_well t r h" { assumption }
  intro; have two "(?u z c m nf vf. t = Mach u z c (p + 880) m nf vf /\ seated room room_size n p r h u m) \/ ends_well t r h" { assumption }
  cases two
  { have tt "t = Mach u z' c' (p + 880) m nf' vf'" { assumption }
    have po "seated room room_size n p r h u m" { assumption }
    rewrite [tt]
    note pp seated_opens "room" "room_size" "n" "p" "r" "h" "u" "m"; cases pp
    have st "stage room room_size 4 r h u m" { assumption }
    have u30 "u 30 = p + 296" { assumption }
    have wo "well_started room room_size n R W r h" { assumption }
    unfold_at wo [well_started_def]
    have writes "!i. i < 5 ==> permits W (area_at room r i) (area_size room_size r n i)" { assumption }
    have rooms_w "!i. i < 4 ==> permits W (room i) (room_size i)"
    { intro; have i4 "i < 4" { assumption }; have g "permits W (area_at room r i) (area_size room_size r n i)" { apply writes; arith }
      have ai "area_at room r i = room i" { simp [area_at_def, i4] }; have si "area_size room_size r n i = room_size i" { simp [area_size_def, i4] }; unfold_at g [ai, si]; assumption }
    have lm "loaded (start image) m p" { apply loaded_same "start image" "h" { assumption } { intro; apply image_same "room" "room_size" "4" "r" "h" "u" "m" "W" "p" "p + extent (start image)" >> { assumption | arith } } }
    note sp start_parts "m" "p" "image"; cases sp
    have ad "admitted R W u m" { apply lifted "room" "room_size" "n" "p" "R" "W" "r" "h" >> assumption }
    have gi "guaranteed image" { assumption }
    unfold_at gi [guaranteed_def, request_def, conforms_io_data_def]
    apply obeys_follow "0" "calls_allowed" "system_answers room room_size" "linux_answer" "R" "W" "Mach u z' c' (p + 880) m nf' vf'" "\t. ends_well t r h" "expected u m"
    { apply obeys_change "0" "legal" "reply" "linux_answer" "calls_allowed" "system_answers room room_size" "R" "W" "Mach u z' c' (p + 880) m nf' vf'" "expected u m" "expected u m"
      { intro; assumption }
      { intro; apply read_as "room" "room_size" "R" "W" "r'" "h'" "w" "v" "e" "m'" "d" >> assumption }
      { intro; apply asks_as; assumption }
      apply h42
      { unfold_at al [aligned_def]; unfold [aligned_def]; exists "k + 220"; arith }
      { assumption } { arith } { rewrite [u30]; arith }
      { unfold [untouched_def]; intro; apply untouched_at "W" "p" "p + extent (start image)" "q" >> { assumption | arith } }
      { unfold [readable_image_def, permits_def]; intro; apply permits_at "R" "p" "extent (start image)" >> { assumption | arith } }
      { left; rewrite [u30]; arith }
      { assumption } }
    intro
    have ex2 "expected u m t'" { assumption }
    note cb comes_back "room" "room_size" "n" "p" "R" "W" "r" "h" "u" "m" "t'"; cases cb
    have t2 "t' = Mach w z'' c'' (p + 296) g nf'' vf''" { assumption }
    rewrite [t2]
    have lg "loaded (start image) g p"
    { apply loaded_same "start image" "m" { assumption } { intro; have nw "~W x" { apply untouched_at "W" "p" "p + extent (start image)" "x" >> assumption }
      have kept "!x. ~W x ==> g x = m x" { assumption }; apply kept; assumption } }
    apply exits "image" >> { assumption } }
  apply obeys_done; assumption
qed

define far_rooms = (\i:num. if i = 0 then 17179869184 else if i = 1 then 25769803776 else if i = 2 then 34359738368 else 68719476736);
define first = (\i:num. if i = 31 then 8589934592 else if i = 50 then 4096 else if i = 52 then 4096 else if i = 54 then 4096 else if i = 55 then 2 else 0);
define sample = (\x:num. if x = 8589934592 then 3 else if x = 8589934600 then 32 else if x = 8589934604 then 2 else if x = 8589934608 then 34 else if x = 8589934612 then 2 else if x = 8589934616 then 42 else if x = 8589934620 then 2 else if x = 8589934624 then 112 else if x = 8589934626 then 45 else if x = 8589934627 then 45 else if x = 8589934628 then 108 else if x = 8589934629 then 111 else if x = 8589934630 then 103 else if x = 8589934631 then 105 else if x = 8589934632 then 99 else if x = 8589934634 then 97 else if x = 4096 then 97 else 0);

theorem which_area: !i. i < 9 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8
proof intro; arith qed

theorem areas: !i. i < 9 ==> area_at far_rooms first i = (if i = 0 then 17179869184 else if i = 1 then 25769803776 else if i = 2 then 34359738368 else if i = 3 then 68719476736 else if i = 4 then 8589930496 else if i = 5 then 8589934592 else if i = 6 then 4096 else if i = 7 then 4096 else 4096) /\ area_size sized first 44 i = (if i = 0 then 6425678848 else if i = 1 then 67108864 else if i = 2 then 16777216 else if i = 3 then 23072768 else if i = 4 then 4096 else if i = 5 then 44 else if i = 6 then 0 else if i = 7 then 0 else 2)
proof
  intro; note k which_area "i"
  cases k >> { conjs >> { simp [h2, area_at_def, area_size_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def, stack_end_def, far_rooms_def, sized_def, first_def] >> { diffs; arith } } }
qed

theorem sample_small: !x. sample x < 256
proof
  intro; unfold [sample_def]
  by_cases "x = 8589934592" { have at "x = 8589934592" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934600" { have at "x = 8589934600" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934604" { have at "x = 8589934604" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934608" { have at "x = 8589934608" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934612" { have at "x = 8589934612" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934616" { have at "x = 8589934616" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934620" { have at "x = 8589934620" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934624" { have at "x = 8589934624" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934626" { have at "x = 8589934626" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934627" { have at "x = 8589934627" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934628" { have at "x = 8589934628" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934629" { have at "x = 8589934629" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934630" { have at "x = 8589934630" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934631" { have at "x = 8589934631" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934632" { have at "x = 8589934632" { assumption }; rewrite [at]; simp }
  by_cases "x = 8589934634" { have at "x = 8589934634" { assumption }; rewrite [at]; simp }
  by_cases "x = 4096" { have at "x = 4096" { assumption }; rewrite [at]; simp }
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
qed

theorem sample_words: load 8 sample 8589934592 = 3 /\ load 8 sample 8589934600 = 8589934624 /\ load 8 sample 8589934608 = 8589934626 /\ load 8 sample 8589934616 = 8589934634
proof
  conjs >> { rewrite [spread8]; simp [sample_def] }
qed

theorem sample_right: arguments_right first sample 44
proof
  note w sample_words; cases w
  have f "first stack_end = 8589934592" { simp [first_def, stack_end_def] }
  unfold [arguments_right_def]; rewrite [f, h1]; conjs { arith } { simp [sample_def] }
  intro; have three "i = 0 \/ i = 1 \/ i = 2" { arith }; cases three >> { simp [h6, h2, h3, h4] }
qed

theorem sample_argument: argument first sample 0 = 8589934624 /\ argument first sample 1 = 8589934626 /\ argument first sample 2 = 8589934634
proof
  note w sample_words; cases w
  have f "first stack_end = 8589934592" { simp [first_def, stack_end_def] }
  unfold [argument_def]; rewrite [f]; simp [h2, h3, h4]
qed

theorem sample_word: !x. 8589934626 <= x ==> x < 8589934633 ==> 0 < sample x
proof intro; have d "x = 8589934626 \/ x = 8589934627 \/ x = 8589934628 \/ x = 8589934629 \/ x = 8589934630 \/ x = 8589934631 \/ x = 8589934632" { arith }; cases d >> { simp [h3, sample_def] } qed

theorem sample_ends: !i. i < 3 ==> argument first sample i <= (if i = 0 then 8589934625 else if i = 1 then 8589934633 else 8589934635) /\ sample (if i = 0 then 8589934625 else if i = 1 then 8589934633 else 8589934635) = 0 /\ (!x. argument first sample i <= x ==> x < (if i = 0 then 8589934625 else if i = 1 then 8589934633 else 8589934635) ==> ~(sample x = 0))
proof
  intro; note a sample_argument; cases a; have three "i = 0 \/ i = 1 \/ i = 2" { arith }; cases three
  { have ii "i = 0" { assumption }; rewrite [ii]; simp [h2]; conjs { simp [sample_def] } { intro; have x0 "x = 8589934624" { arith }; have v "sample 8589934624 = 112" { simp [sample_def] }; have g "sample x = 0" { assumption }; unfold_at g [x0, v]; absurd } }
  { have ii "i = 1" { assumption }; rewrite [ii]; simp [h3]; conjs { simp [sample_def] } { intro; have g "0 < sample x" { apply sample_word >> arith }; arith } }
  have ii "i = 2" { assumption }; rewrite [ii]; simp [h4]; conjs { simp [sample_def] } { intro; have x0 "x = 8589934634" { arith }; have v "sample 8589934634 = 97" { simp [sample_def] }; have g "sample x = 0" { assumption }; unfold_at g [x0, v]; absurd }
qed

theorem sample_names: names_are_arguments first sample
proof
  note w sample_words; cases w; note a sample_argument; cases a
  have f "first stack_end = 8589934592" { simp [first_def, stack_end_def] }
  have g "first names_at = 4096" { simp [first_def, names_at_def] }
  have z "first names_size = 2" { simp [first_def, names_size_def] }
  unfold [names_are_arguments_def]; rewrite [f, g, z]
  exists "0"; exists "\i:num. if i = 0 then 8589934625 else if i = 1 then 8589934633 else 8589934635"; conjs
  { rewrite [h1]; arith }
  { rewrite [h6]; simp [logic_word_def, loaded_def, sample_def] }
  { intro; apply sample_ends; arith }
  { intro; have two "i = 0 \/ i = 1" { arith }; cases two >> { simp [h9, h6, h7] } }
  { intro; have i2 "i = 2" { arith }; have ld "loaded hide_word sample (argument first sample i)" { assumption }; unfold_at ld [i2, h7, hide_word_def, loaded_def]; have v "sample 8589934634 = 97" { simp [sample_def] }; have no "F" { arith }; absurd }
  { rewrite [h7]; simp }
  intro; rewrite [h7]; have two "j = 0 \/ j = 1" { arith }; cases two >> { simp [h9, sample_def] }
qed

theorem process_starts: ?room room_size n r h. well_started room room_size n (\i. T) (\i. T) r h /\ names_are_arguments r h
proof
  exists "far_rooms"; exists "sized"; exists "44"; exists "first"; exists "sample"; split { unfold [well_started_def]; conjs
  { intro; note fa areas "i"; cases fa; rewrite [h2, h3]; unfold [buffer_def, ordinary_def, WORD_def]; note k which_area "i"; conjs { cases k >> { simp [h4] } } { intro; apply sample_small } { cases k >> { simp [h4] } } }
  { intro; have ii "i < 9" { arith }; note k which_area "i"; note l which_area "j"; note fa areas "i"; note fb areas "j"; cases fa; cases fb; rewrite [h3, h4, h5, h6]
    cases k >> { { cases l >> { { have no "F" { arith }; absurd } | { simp [separate_def, h7, h8] } } } } }
  { intro; unfold [permits_def]; intro; simp }
  { intro; unfold [permits_def]; intro; simp }
  { simp [first_def, stack_end_def] }
  { simp [first_def, stack_end_def] }
  { apply sample_right }
  { simp [first_def, bytes_read_def] }
  { simp [first_def, rooms_made_def] }
  { simp [first_def, names_opened_def] }
  simp [first_def, file_open_def] }
  apply sample_names
qed

theorem yes_side: !c a b. c ==> a ==> (if c then a else b)
proof intro; simp [h1, h2] qed

theorem process_answers: !room room_size. answerable (a_room_fits room room_size) (system_answers room room_size) linux_answer
proof
  unfold [answerable_def]; intro
  have ask "calls_allowed R W r h" { unfold_at h1 [a_room_fits_def]; assumption }
  by_cases "map_asked r"
  { have ma "map_asked r" { assumption }
    have both "r 1 = room_size (r rooms_made) /\ room (r rooms_made) < 18446744073709547521 /\ permits W (room (r rooms_made)) (r 1)" { unfold_at h1 [a_room_fits_def]; have g "map_asked r ==> r 1 = room_size (r rooms_made) /\ room (r rooms_made) < 18446744073709547521 /\ permits W (room (r rooms_made)) (r 1)" { assumption }; apply g; assumption }
    unfold_at both [rooms_made_def]
    have m8 "r 8 = 222" { have m2 "map_asked r" { assumption }; unfold_at m2 [map_asked_def, call_number_def]; assumption }
    exists "\i. if i = 0 then room (r 49) else if i = 1000 then 0 else if i = 49 then r 49 + 1 else r i"
    exists "room (r 49)"; exists "F"; exists "\x. if byte_in (room (r 49)) (r 1) x then 0 else h x"; conjs
    { unfold [system_answers_def]; conjs
      { intro; have a1 "r 8 = 63" { have m2 "read_asked R W r h" { assumption }; unfold_at m2 [read_asked_def, call_number_def]; assumption }; have no "F" { arith }; absurd }
      { intro; have a1 "r 8 = 64" { have m2 "write_asked R r h" { assumption }; unfold_at m2 [write_asked_def, call_number_def]; assumption }; have no "F" { arith }; absurd }
      { intro; have a1 "r 8 = 56" { have m2 "open_asked R r h" { assumption }; unfold_at m2 [open_asked_def, call_number_def]; assumption }; have no "F" { arith }; absurd }
      { intro; have a1 "r 8 = 57" { have m2 "close_asked r h" { assumption }; unfold_at m2 [close_asked_def, call_number_def]; assumption }; have no "F" { arith }; absurd }
      intro; have own "r 1 = room_size (r 49)" { assumption }
      unfold [map_answer_def, others_kept_def, bytes_read_def, rooms_made_def, failures_def, framed_def]; conjs >> { { simp } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 49)" { assumption }; simp [n0, n1, n4] } | { apply yes_side { arith }; conjs >> { assumption | { rewrite [reflexive] } | { simp } | { intro; have at "byte_in (room (r 49)) (r 1) (room (r 49) + i)" { unfold [byte_in_def]; split >> arith }; apply take_yes { assumption } { rewrite [reflexive] } } | { intro; have at "~byte_in (room (r 49)) (r 1) x" { assumption }; apply take_no { assumption } { rewrite [reflexive] } } } } } }
    { intro; have nw "~byte_in (room (r 49)) (r 1) q" { apply not_in "W" >> assumption }; apply take_no { assumption } { rewrite [reflexive] } }
    unfold [linux_answer_def]; conjs { left; conjs >> { assumption | { simp } } }
    { intro; have g "~ghost i" { assumption }; unfold_at g [ghost_def]
      have n0 "~(i = 0)" { assumption }
      have n1 "~(i = 1000)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { left; assumption }; absurd }; have n4 "~(i = 49)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; simp [n0, n1, n4] }
    simp; assumption }
  have fresh "~map_asked r" { assumption }
  exists "\i. if i = 0 then 0 else if i = 1000 then 0 else if i = 42 /\ r 8 = 63 /\ 0 < r 2 then 1 else if i = 44 /\ r 8 = 64 /\ 0 < r 2 then r 44 + 1 else if i = 46 /\ r 8 = 64 /\ r 0 = r 45 then 1 else if i = 47 /\ r 8 = 56 then r 47 + r 4 else if i = 48 /\ r 8 = 63 then open_after_read r 0 0 else if i = 48 /\ r 8 = 56 then (if opened_next r h (r 1) (r 4) then 1 else lost_track) else if i = 48 /\ r 8 = 57 then (if r 48 = MOD (r 0) 4294967296 + 1 then lost_track else if r 48 = MOD (r 0) 4294967296 + 1 + read_out then 0 else r 48) else r i"
  exists "0"; exists "F"; exists "h"; conjs
  { unfold [system_answers_def]; conjs
    { intro; have a1 "r 8 = 63" { unfold_at h4 [read_asked_def, call_number_def]; assumption }; unfold [read_answer_def, others_kept_def, failures_counted_def, live_def, framed_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, names_opened_def, file_open_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = 1" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = r 45" { simp [a1, h5] } simp [a1, h5] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h5, h6, h7, h8, h9] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } } }
    { intro; have a1 "r 8 = 64" { unfold_at h4 [write_asked_def, call_number_def]; assumption }; unfold [write_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, names_opened_def, file_open_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = 1" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = r 45" { simp [a1, h5] } simp [a1, h5] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h5, h6, h7, h8, h9] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } } }
    { intro; have a1 "r 8 = 56" { unfold_at h4 [open_asked_def, call_number_def]; assumption }; unfold [open_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, names_opened_def, file_open_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = 1" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = r 45" { simp [a1, h5] } simp [a1, h5] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h5, h6, h7, h8, h9] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } } }
    { intro; have a1 "r 8 = 57" { unfold_at h4 [close_asked_def, call_number_def]; assumption }; unfold [close_answer_def, others_kept_def, failures_counted_def, result_def, call_number_def, stack_end_def, bytes_read_def, input_ended_def, bytes_written_def, failures_def, error_channel_def, error_written_def, rooms_made_def, names_opened_def, file_open_def, input_at_def, input_size_def, output_at_def, output_size_def, names_at_def, names_size_def]; conjs >> { { arith } | { simp [a1] } | { simp [a1]; arith } | { simp [a1]; intro; have no "F" { arith }; absurd } | { by_cases "0 < r 2" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = 1" { simp [a1, h5] } simp [a1, h5] } | { by_cases "r 0 = r 45" { simp [a1, h5] } simp [a1, h5] } | { intro; have no "F" { arith }; absurd } | { intro; rewrite [reflexive] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; simp [n0, n1, a1, h5, h6, h7, h8, h9] } | { intro; have n0 "~(i = 0)" { arith }; have n1 "~(i = 1000)" { arith }; have n4 "~(i = 44)" { assumption }; simp [n0, n1, n4, a1] } } }
    { intro; absurd } }
  { simp }
  unfold [linux_answer_def]; conjs
  { left; conjs >> { arith | { simp } } }
  { intro; have n0 "~(i = 0)" { assumption }; have g "~ghost i" { assumption }; unfold_at g [ghost_def]
    have n1 "~(i = 1000)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { left; assumption }; absurd }; have n2 "~(i = 42)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n3 "~(i = 44)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n4 "~(i = 46)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n5 "~(i = 47)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; have n6 "~(i = 48)" { intro; have yes_it "i = 1000 \/ 40 < i /\ i < 50" { right; conjs >> arith }; absurd }; simp [n0, n1, n2, n3, n4, n5, n6] }
  simp; assumption
qed

theorem process_fits: !image. guaranteed image ==> policy image
proof intro; unfold [policy_def, process_def]; conjs { apply process_runs; assumption } { apply process_starts } { apply process_answers } qed
