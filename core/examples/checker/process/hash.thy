theorem spec_sha_schedule_holds: spec_sha_schedule_fit (@g. spec_sha_schedule_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). (if (a5 < a4) then (g a0 a1 a2 a3 a5) else (if (a5 < 16) then (spec_sha_message a0 a1 a2 a3 a5) else (spec_sha_mixed (g a0 a1 a2 a3 (DIFF a5 16)) (g a0 a1 a2 a3 (DIFF a5 15)) (g a0 a1 a2 a3 (DIFF a5 7)) (g a0 a1 a2 a3 (DIFF a5 2)))))"
  have some "spec_sha_schedule_fit g"
  { unfold [spec_sha_schedule_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_sha_schedule_fit g" "g"
  assumption
qed

theorem spec_sha_schedule_open: !g. spec_sha_schedule_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). g 0 a0 a1 a2 a3 a5 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). g (a4 + 1) a0 a1 a2 a3 a5 = (if (a5 < a4) then (g a4 a0 a1 a2 a3 a5) else (if (a5 < 16) then (spec_sha_message a0 a1 a2 a3 a5) else (spec_sha_mixed (g a4 a0 a1 a2 a3 (DIFF a5 16)) (g a4 a0 a1 a2 a3 (DIFF a5 15)) (g a4 a0 a1 a2 a3 (DIFF a5 7)) (g a4 a0 a1 a2 a3 (DIFF a5 2))))))
proof intro; unfold_at h1 [spec_sha_schedule_fit_def]; conjs >> assumption qed

theorem spec_sha_schedule_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). spec_sha_schedule 0 a0 a1 a2 a3 a5 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). spec_sha_schedule (a4 + 1) a0 a1 a2 a3 a5 = (if (a5 < a4) then (spec_sha_schedule a4 a0 a1 a2 a3 a5) else (if (a5 < 16) then (spec_sha_message a0 a1 a2 a3 a5) else (spec_sha_mixed (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 16)) (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 15)) (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 7)) (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 2))))))
proof unfold [spec_sha_schedule_def]; apply spec_sha_schedule_open "@g. spec_sha_schedule_fit g"; apply spec_sha_schedule_holds qed

theorem spec_sha_schedule_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). spec_sha_schedule 0 a0 a1 a2 a3 a5 = 0
proof note u spec_sha_schedule_unfold; cases u; assumption qed

theorem spec_sha_schedule_next: !(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a5:num). spec_sha_schedule (a4 + 1) a0 a1 a2 a3 a5 = (if (a5 < a4) then (spec_sha_schedule a4 a0 a1 a2 a3 a5) else (if (a5 < 16) then (spec_sha_message a0 a1 a2 a3 a5) else (spec_sha_mixed (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 16)) (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 15)) (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 7)) (spec_sha_schedule a4 a0 a1 a2 a3 (DIFF a5 2)))))
proof note u spec_sha_schedule_unfold; cases u; assumption qed

theorem spec_sha_rounds_holds: spec_sha_rounds_fit (@g. spec_sha_rounds_fit g)
proof
  use num_rec "\(a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). (spec_sha_pick a0 a1 a2 a3 a4 a5 a6 a7 a13)" "\(g:num -> num -> num -> num -> num -> num -> num -> num -> (num -> num) -> num -> num -> num -> num -> num) (a12:num) (a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). (if (a13 = 0) then (MOD ((spec_sha_first_sum (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12)) + (spec_sha_second_sum (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2))) 4294967296) else (if (a13 = 4) then (MOD ((g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3) + (spec_sha_first_sum (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12))) 4294967296) else (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (DIFF a13 1))))"
  have some "spec_sha_rounds_fit g"
  { unfold [spec_sha_rounds_fit_def]; split
    { intro; simp }
    { intro; have next "a12 + 1 = SUC a12" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_sha_rounds_fit g" "g"
  assumption
qed

theorem spec_sha_rounds_open: !g. spec_sha_rounds_fit g ==> (!(a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). g 0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 = (spec_sha_pick a0 a1 a2 a3 a4 a5 a6 a7 a13)) /\ (!(a12:num) (a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). g (a12 + 1) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 = (if (a13 = 0) then (MOD ((spec_sha_first_sum (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12)) + (spec_sha_second_sum (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2))) 4294967296) else (if (a13 = 4) then (MOD ((g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3) + (spec_sha_first_sum (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12))) 4294967296) else (g a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (DIFF a13 1)))))
proof intro; unfold_at h1 [spec_sha_rounds_fit_def]; conjs >> assumption qed

theorem spec_sha_rounds_unfold: (!(a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). spec_sha_rounds 0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 = (spec_sha_pick a0 a1 a2 a3 a4 a5 a6 a7 a13)) /\ (!(a12:num) (a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). spec_sha_rounds (a12 + 1) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 = (if (a13 = 0) then (MOD ((spec_sha_first_sum (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12)) + (spec_sha_second_sum (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2))) 4294967296) else (if (a13 = 4) then (MOD ((spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3) + (spec_sha_first_sum (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12))) 4294967296) else (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (DIFF a13 1)))))
proof unfold [spec_sha_rounds_def]; apply spec_sha_rounds_open "@g. spec_sha_rounds_fit g"; apply spec_sha_rounds_holds qed

theorem spec_sha_rounds_0: !(a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). spec_sha_rounds 0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 = (spec_sha_pick a0 a1 a2 a3 a4 a5 a6 a7 a13)
proof note u spec_sha_rounds_unfold; cases u; assumption qed

theorem spec_sha_rounds_next: !(a12:num) (a0:num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num) (a8:num -> num) (a9:num) (a10:num) (a11:num) (a13:num). spec_sha_rounds (a12 + 1) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 = (if (a13 = 0) then (MOD ((spec_sha_first_sum (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12)) + (spec_sha_second_sum (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2))) 4294967296) else (if (a13 = 4) then (MOD ((spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3) + (spec_sha_first_sum (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6) (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7) (spec_SHA_ROUND a12) (spec_sha_entry a8 a9 a10 a11 a12))) 4294967296) else (spec_sha_rounds a12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (DIFF a13 1))))
proof note u spec_sha_rounds_unfold; cases u; assumption qed

theorem spec_sha_chain_holds: spec_sha_chain_fit (@g. spec_sha_chain_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a4:num). (spec_SHA_START a4)" "\(g:(num -> num) -> num -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). (MOD ((g a0 a1 a2 a4) + (spec_sha_rounds 64 (g a0 a1 a2 0) (g a0 a1 a2 1) (g a0 a1 a2 2) (g a0 a1 a2 3) (g a0 a1 a2 4) (g a0 a1 a2 5) (g a0 a1 a2 6) (g a0 a1 a2 7) a0 a1 a2 a3 a4)) 4294967296)"
  have some "spec_sha_chain_fit g"
  { unfold [spec_sha_chain_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_sha_chain_fit g" "g"
  assumption
qed

theorem spec_sha_chain_open: !g. spec_sha_chain_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a4:num). g 0 a0 a1 a2 a4 = (spec_SHA_START a4)) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). g (a3 + 1) a0 a1 a2 a4 = (MOD ((g a3 a0 a1 a2 a4) + (spec_sha_rounds 64 (g a3 a0 a1 a2 0) (g a3 a0 a1 a2 1) (g a3 a0 a1 a2 2) (g a3 a0 a1 a2 3) (g a3 a0 a1 a2 4) (g a3 a0 a1 a2 5) (g a3 a0 a1 a2 6) (g a3 a0 a1 a2 7) a0 a1 a2 a3 a4)) 4294967296))
proof intro; unfold_at h1 [spec_sha_chain_fit_def]; conjs >> assumption qed

theorem spec_sha_chain_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a4:num). spec_sha_chain 0 a0 a1 a2 a4 = (spec_SHA_START a4)) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). spec_sha_chain (a3 + 1) a0 a1 a2 a4 = (MOD ((spec_sha_chain a3 a0 a1 a2 a4) + (spec_sha_rounds 64 (spec_sha_chain a3 a0 a1 a2 0) (spec_sha_chain a3 a0 a1 a2 1) (spec_sha_chain a3 a0 a1 a2 2) (spec_sha_chain a3 a0 a1 a2 3) (spec_sha_chain a3 a0 a1 a2 4) (spec_sha_chain a3 a0 a1 a2 5) (spec_sha_chain a3 a0 a1 a2 6) (spec_sha_chain a3 a0 a1 a2 7) a0 a1 a2 a3 a4)) 4294967296))
proof unfold [spec_sha_chain_def]; apply spec_sha_chain_open "@g. spec_sha_chain_fit g"; apply spec_sha_chain_holds qed

theorem spec_sha_chain_0: !(a0:num -> num) (a1:num) (a2:num) (a4:num). spec_sha_chain 0 a0 a1 a2 a4 = (spec_SHA_START a4)
proof note u spec_sha_chain_unfold; cases u; assumption qed

theorem spec_sha_chain_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). spec_sha_chain (a3 + 1) a0 a1 a2 a4 = (MOD ((spec_sha_chain a3 a0 a1 a2 a4) + (spec_sha_rounds 64 (spec_sha_chain a3 a0 a1 a2 0) (spec_sha_chain a3 a0 a1 a2 1) (spec_sha_chain a3 a0 a1 a2 2) (spec_sha_chain a3 a0 a1 a2 3) (spec_sha_chain a3 a0 a1 a2 4) (spec_sha_chain a3 a0 a1 a2 5) (spec_sha_chain a3 a0 a1 a2 6) (spec_sha_chain a3 a0 a1 a2 7) a0 a1 a2 a3 a4)) 4294967296)
proof note u spec_sha_chain_unfold; cases u; assumption qed

theorem by_2: pow2 2 = 4
proof simp [pow2_num] qed

theorem by_6: pow2 6 = 64
proof simp [pow2_num] qed

theorem by_7: pow2 7 = 128
proof simp [pow2_num] qed

theorem by_10: pow2 10 = 1024
proof simp [pow2_num] qed

theorem by_11: pow2 11 = 2048
proof simp [pow2_num] qed

theorem by_13: pow2 13 = 8192
proof simp [pow2_num] qed

theorem by_14: pow2 14 = 16384
proof simp [pow2_num] qed

theorem by_15: pow2 15 = 32768
proof simp [pow2_num] qed

theorem by_17: pow2 17 = 131072
proof simp [pow2_num] qed

theorem by_18: pow2 18 = 262144
proof simp [pow2_num] qed

theorem by_19: pow2 19 = 524288
proof simp [pow2_num] qed

theorem by_21: pow2 21 = 2097152
proof simp [pow2_num] qed

theorem by_22: pow2 22 = 4194304
proof simp [pow2_num] qed

theorem by_25: pow2 25 = 33554432
proof simp [pow2_num] qed

theorem by_26: pow2 26 = 67108864
proof simp [pow2_num] qed

theorem by_30: pow2 30 = 1073741824
proof simp [pow2_num] qed

theorem first_words_is: !i. i < 8 ==> first_words i = spec_SHA_START i
proof intro; have d "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { arith }; cases d >> { simp [h2, first_words_def, spec_SHA_START_def] } qed

theorem round_words_0: !i. 0 <= i ==> i < 8 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_1: !i. 8 <= i ==> i < 16 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_2: !i. 16 <= i ==> i < 24 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 16 \/ i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_3: !i. 24 <= i ==> i < 32 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30 \/ i = 31" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_4: !i. 32 <= i ==> i < 40 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 32 \/ i = 33 \/ i = 34 \/ i = 35 \/ i = 36 \/ i = 37 \/ i = 38 \/ i = 39" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_5: !i. 40 <= i ==> i < 48 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 40 \/ i = 41 \/ i = 42 \/ i = 43 \/ i = 44 \/ i = 45 \/ i = 46 \/ i = 47" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_6: !i. 48 <= i ==> i < 56 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 48 \/ i = 49 \/ i = 50 \/ i = 51 \/ i = 52 \/ i = 53 \/ i = 54 \/ i = 55" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_7: !i. 56 <= i ==> i < 64 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "i = 56 \/ i = 57 \/ i = 58 \/ i = 59 \/ i = 60 \/ i = 61 \/ i = 62 \/ i = 63" { arith }; cases d >> { simp [h3, round_words_def, spec_SHA_ROUND_def] } qed

theorem round_words_is: !i. i < 64 ==> round_words i = spec_SHA_ROUND i
proof intro; have d "0 <= i /\ i < 8 \/ 8 <= i /\ i < 16 \/ 16 <= i /\ i < 24 \/ 24 <= i /\ i < 32 \/ 32 <= i /\ i < 40 \/ 40 <= i /\ i < 48 \/ 48 <= i /\ i < 56 \/ 56 <= i /\ i < 64" { arith }; cases d >> { { apply round_words_0 >> assumption } | { apply round_words_1 >> assumption } | { apply round_words_2 >> assumption } | { apply round_words_3 >> assumption } | { apply round_words_4 >> assumption } | { apply round_words_5 >> assumption } | { apply round_words_6 >> assumption } | { apply round_words_7 >> assumption } } qed

theorem large_a_is: !x. large_a x = spec_sha_large_a x
proof intro; unfold [large_a_def, spec_sha_large_a_def, turned_by_def, low_def, WORD_def]; simp [by_2, by_30, by_13, by_19, by_22, by_10] qed

theorem large_e_is: !x. large_e x = spec_sha_large_e x
proof intro; unfold [large_e_def, spec_sha_large_e_def, turned_by_def, low_def, WORD_def]; simp [by_6, by_26, by_11, by_21, by_25, by_7] qed

theorem small_far_is: !x. small_far x = spec_sha_small_far x
proof intro; unfold [small_far_def, spec_sha_small_far_def, turned_by_def, low_def, WORD_def]; simp [by_7, by_25, by_18, by_14] qed

theorem small_near_is: !x. small_near x = spec_sha_small_near x
proof intro; unfold [small_near_def, spec_sha_small_near_def, turned_by_def, low_def, WORD_def]; simp [by_17, by_15, by_19, by_13] qed

theorem padded_is: !f h p n i. (!k. k < n ==> f k = h (p + k)) ==> padded f n i = spec_sha_padded h p n i
proof
  intro; unfold [padded_def, spec_sha_padded_def, blocks_def, spec_sha_count_def, spec_sha_byte_before_def]
  by_cases "i < n"
  { have a "1 <= i + 1" { arith }; have b "i + 1 <= n" { arith }; have c "DIFF (i + 1) 1 = i" { arith }; have e "f i = h (p + i)" { apply h1; assumption }; simp [h2, a, b, c, e] }
  simp [h2]
qed

theorem message_is: !f h p n b i. (!k. k < n ==> f k = h (p + k)) ==> word_of (padded f n) (b * 64 + i * 4) = spec_sha_message h p n b i
proof
  intro; unfold [word_of_def, spec_sha_message_def]
  have pa "!j. padded f n j = spec_sha_padded h p n j" { intro; apply padded_is; assumption }
  rewrite [pa]
qed

theorem schedule_stays: !m h p u b i. i < m ==> spec_sha_schedule m h p u b i = spec_sha_entry h p u b i
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have next "SUC n = n + 1" { arith }; by_cases "i = n" { have at "i = n" { assumption }; rewrite [at, next]; unfold [spec_sha_entry_def]; rewrite [reflexive] }
  have less "i < n" { arith }; rewrite [next, spec_sha_schedule_next]; simp [less]; apply h1; assumption
qed

theorem sha256_is: !f h p n hash. (!k. k < n ==> f k = h (p + k)) ==> (!j. j < 8 ==> hash j = spec_sha_word h p n j) ==> sha256 f n hash
proof
  intro; unfold [sha256_def]
  exists "\b i. spec_sha_entry h p n b i"
  exists "\b t j. spec_sha_rounds t (spec_sha_chain b h p n 0) (spec_sha_chain b h p n 1) (spec_sha_chain b h p n 2) (spec_sha_chain b h p n 3) (spec_sha_chain b h p n 4) (spec_sha_chain b h p n 5) (spec_sha_chain b h p n 6) (spec_sha_chain b h p n 7) h p n b j"
  exists "\b j. spec_sha_chain b h p n j"
  conjs
  { intro; have m "word_of (padded f n) (b * 64 + i * 4) = spec_sha_message h p n b i" { apply message_is; assumption }; rewrite [m]; unfold [spec_sha_entry_def]; rewrite [spec_sha_schedule_next]; have no "~(i < i)" { arith }; simp [no, h3] }
  { intro; have e0 "spec_sha_entry h p n b i = spec_sha_mixed (spec_sha_schedule i h p n b (DIFF i 16)) (spec_sha_schedule i h p n b (DIFF i 15)) (spec_sha_schedule i h p n b (DIFF i 7)) (spec_sha_schedule i h p n b (DIFF i 2))"
    { unfold [spec_sha_entry_def]; rewrite [spec_sha_schedule_next]; have no "~(i < i)" { arith }; have na "~(i < 16)" { arith }; simp [no, na] }
    have b16 "spec_sha_schedule i h p n b (DIFF i 16) = spec_sha_entry h p n b (DIFF i 16)" { apply schedule_stays; diffs; arith }
    have b15 "spec_sha_schedule i h p n b (DIFF i 15) = spec_sha_entry h p n b (DIFF i 15)" { apply schedule_stays; diffs; arith }
    have b7 "spec_sha_schedule i h p n b (DIFF i 7) = spec_sha_entry h p n b (DIFF i 7)" { apply schedule_stays; diffs; arith }
    have b2 "spec_sha_schedule i h p n b (DIFF i 2) = spec_sha_entry h p n b (DIFF i 2)" { apply schedule_stays; diffs; arith }
    rewrite [e0, b16, b15, b7, b2]; unfold [spec_sha_mixed_def, low_def]; rewrite [small_far_is, small_near_is] }
  { intro; have s "first_words j = spec_SHA_START j" { apply first_words_is; assumption }; rewrite [s, spec_sha_chain_0] }
  { intro; rewrite [spec_sha_rounds_0]; unfold [spec_sha_pick_def]; have d "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { arith }; cases d >> { simp [h4] } }
  { intro; have k "round_words t = spec_SHA_ROUND t" { apply round_words_is; assumption }; rewrite [spec_sha_rounds_next, k]; unfold [first_sum_def, second_sum_def, spec_sha_first_sum_def, spec_sha_second_sum_def, choice_def, majority_def, spec_sha_choice_def, spec_sha_majority_def, low_def]; rewrite [large_a_is, large_e_is] }
  { intro; rewrite [spec_sha_chain_next]; unfold [low_def]; rewrite [reflexive] }
  intro; have e "hash j = spec_sha_word h p n j" { apply h2; assumption }; rewrite [e]; unfold [spec_sha_word_def, spec_sha_count_def, blocks_def]; rewrite [reflexive]
qed

theorem if_one: !c x. (if c then x else 0) = 1 ==> c /\ x = 1
proof intro; by_cases "c" { have yes_c "c" { assumption }; simp_at h1 [yes_c]; split >> assumption } have not_c "~c" { assumption }; simp_at h1 [not_c]; absurd qed

theorem logic_is: !h p n. spec_is_logic h p n = 1 ==> (!j. j < 8 ==> logic_words j = spec_sha_word h p n j)
proof
  intro; have g0 "spec_is_logic h p n = 1" { assumption }; unfold_at g0 [spec_is_logic_def]
  have b0 "spec_sha_word h p n 0 = 1756624474 /\ (if spec_sha_word h p n 1 = 2222065586 then (if spec_sha_word h p n 2 = 3015526114 then (if spec_sha_word h p n 3 = 225943155 then (if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) else 0) else 0) else 0) = 1" { apply if_one; assumption }
  have w0 "spec_sha_word h p n 0 = 1756624474" { cases b0; assumption }
  have g1 "(if spec_sha_word h p n 1 = 2222065586 then (if spec_sha_word h p n 2 = 3015526114 then (if spec_sha_word h p n 3 = 225943155 then (if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) else 0) else 0) else 0) = 1" { cases b0; assumption }
  have b1 "spec_sha_word h p n 1 = 2222065586 /\ (if spec_sha_word h p n 2 = 3015526114 then (if spec_sha_word h p n 3 = 225943155 then (if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) else 0) else 0) = 1" { apply if_one; assumption }
  have w1 "spec_sha_word h p n 1 = 2222065586" { cases b1; assumption }
  have g2 "(if spec_sha_word h p n 2 = 3015526114 then (if spec_sha_word h p n 3 = 225943155 then (if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) else 0) else 0) = 1" { cases b1; assumption }
  have b2 "spec_sha_word h p n 2 = 3015526114 /\ (if spec_sha_word h p n 3 = 225943155 then (if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) else 0) = 1" { apply if_one; assumption }
  have w2 "spec_sha_word h p n 2 = 3015526114" { cases b2; assumption }
  have g3 "(if spec_sha_word h p n 3 = 225943155 then (if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) else 0) = 1" { cases b2; assumption }
  have b3 "spec_sha_word h p n 3 = 225943155 /\ (if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) = 1" { apply if_one; assumption }
  have w3 "spec_sha_word h p n 3 = 225943155" { cases b3; assumption }
  have g4 "(if spec_sha_word h p n 4 = 1417538146 then (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) else 0) = 1" { cases b3; assumption }
  have b4 "spec_sha_word h p n 4 = 1417538146 /\ (if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) = 1" { apply if_one; assumption }
  have w4 "spec_sha_word h p n 4 = 1417538146" { cases b4; assumption }
  have g5 "(if spec_sha_word h p n 5 = 1146845708 then (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) else 0) = 1" { cases b4; assumption }
  have b5 "spec_sha_word h p n 5 = 1146845708 /\ (if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) = 1" { apply if_one; assumption }
  have w5 "spec_sha_word h p n 5 = 1146845708" { cases b5; assumption }
  have g6 "(if spec_sha_word h p n 6 = 3551697563 then (if spec_sha_word h p n 7 = 394730507 then 1 else 0) else 0) = 1" { cases b5; assumption }
  have b6 "spec_sha_word h p n 6 = 3551697563 /\ (if spec_sha_word h p n 7 = 394730507 then 1 else 0) = 1" { apply if_one; assumption }
  have w6 "spec_sha_word h p n 6 = 3551697563" { cases b6; assumption }
  have g7 "(if spec_sha_word h p n 7 = 394730507 then 1 else 0) = 1" { cases b6; assumption }
  have b7 "spec_sha_word h p n 7 = 394730507 /\ 1 = 1" { apply if_one; assumption }
  have w7 "spec_sha_word h p n 7 = 394730507" { cases b7; assumption }
  have g8 "1 = 1" { cases b7; assumption }
  have d "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { arith }
  cases d >> { have at "j < 8" { assumption }; simp [logic_words_def, h3, w0, w1, w2, w3, w4, w5, w6, w7] }
qed

theorem known_start: !h p s m. spec_is_logic h p 17008 = 1 ==> 17008 <= m ==> m <= s ==> sha256 (text h p s) 17008 logic_words
proof
  intro; apply sha256_is "text h p s" "h" "p" "17008" "logic_words"
  { intro; unfold [text_def]; have in "k < s" { arith }; simp [in] }
  apply logic_is; assumption
qed
