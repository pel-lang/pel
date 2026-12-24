define grown a i = MOD (a + i) 256;

theorem grown_next: !a i. result (grown a i) = grown a (i + 1) /\ grown a i < 256 /\ MOD (grown a i) 256 = grown a i
proof intro; unfold [result_def, grown_def]; conjs >> arith qed

define loop_stop a n (u:mach) (out:num -> bool) (gave:num -> bool) =
  ((?i x y m. u = regs (rg a n (i + 1) x y) 4104 m /\ i < n /\ m 8192 = grown a i /\ (!k. ~out k) /\ (!k. gave k ==> k <= i)) \/
   (?i x y m. u = regs (rg a n (i + 1) x y) 4108 m /\ i < n /\ m 8192 = grown a i /\ (!k. out k <=> k = i + 1) /\ (!k. gave k ==> k <= i + 1)) \/
   (?j x m. u = regs (rg a n j x (grown a n)) 65536 m /\ m 8192 = grown a n /\ (!k. ~out k)));

theorem rounds_free: !n out q. (!j. ~out j) ==> (may_see (rounds n) out q <=> q = 8192 \/ q = 8193) /\ (may_set (rounds n) out q <=> q = 8192 \/ q = 8193)
proof
  intro; unfold [may_see_def, may_set_def]; note s rounds_sets "n" "1" "q"; cases s
  have r "all_reads (rounds n) q <=> q = 8192 \/ q = 8193" { assumption }; have w "all_writes (rounds n) q <=> q = 8192 \/ q = 8193" { assumption }
  rewrite [r, w]; split >> split >> { { intro; assumption } | { intro; split { assumption } { intro; have no "~out j" { apply h1 }; absurd } } }
qed

theorem loop_taken: !a n i x y m r p. i < WORD ==> taken_back (rounds n) i (regs (rg a n i x y) 4108 m) (regs r p (worked m)) 4 = regs (rg a n i i y) 4112 (worked m)
proof
  intro; unfold [taken_back_def]; note d rounds_is "n" "i"; cases d; have d3 "number (rounds n) i = i" { assumption }; note h loop_hops; cases h; have w "WADD 4108 4 = 4112" { assumption }
  note k regs_parts "rg a n i x y" "4108" "m"; cases k; have mm "memory (regs (rg a n i x y) 4108 m) = m" { assumption }
  note k2 regs_parts "r" "p" "worked m"; cases k2; have mw "memory (regs r p (worked m)) = worked m" { assumption }
  have g "(\q. if part_writes (rounds n) i q then worked m q else m q) = worked m"
  { ext; note s rounds_sets "n" "i" "x'"; cases s; have wq "part_writes (rounds n) i x' <=> x' = 8193" { assumption }; rewrite [wq]; unfold [worked_def, UPDATE_def]; by_cases "x' = 8193" { have e "x' = 8193" { assumption }; simp [e] } { have e "~(x' = 8193)" { assumption }; simp [e] } }
  have gg "gain (regs (rg a n i x y) 4108 (worked m)) 4 i = regs (UPDATE (rg a n i x y) 4 i) (WADD 4108 4) (worked m)" { apply regs_gain; assumption }
  rewrite [d3, mm, mw, g, regs_on, gg, rg_x, w]
qed

theorem next_number: !i n. i < n ==> n < WORD ==> WADD i 1 = i + 1 /\ i + 1 < WORD /\ i < WORD
proof intro; unfold_at h2 [WORD_def]; unfold [WADD_def, WORD_def]; conjs >> arith qed

theorem loop_tail: !a n i x y m R W. i < n ==> n < WORD ==> m 8193 = grown a (i + 1) ==> R 8193 ==> W 8192 ==>
  reaches loop_code R W (regs (rg a n (i + 1) x y) 4120 m) (if n = i + 1 then regs (rg a n (i + 1) 0 (grown a (i + 1))) 65536 (UPDATE m 8192 (grown a (i + 1))) else regs (rg a n (i + 2) (WSUB n (i + 1)) (grown a (i + 1))) 4104 (UPDATE m 8192 (grown a (i + 1))))
proof
  intro; note h loop_hops; cases h; have nw "n < WORD" { assumption }
  have nn "WADD i 1 = i + 1 /\ i + 1 < WORD /\ i < WORD" { apply next_number "i" "n" >> assumption }; cases nn; have iw "i + 1 < WORD" { assumption }
  have w0 "WADD 8192 0 = 8192" { assumption }; have w1 "WADD 8192 1 = 8193" { assumption }; have mv "m 8193 = grown a (i + 1)" { assumption }
  note gn grown_next "a" "i + 1"; cases gn; have gm "MOD (grown a (i + 1)) 256 = grown a (i + 1)" { assumption }
  apply go_next "loop_code" "R" "W" "regs (rg a n (i + 1) x y) 4120 m" "regs (rg a n (i + 1) x (grown a (i + 1))) 4124 m"
  { note k rg_at "a" "n" "i + 1" "x" "y"; cases k; have r9 "rg a n (i + 1) x y 9 = 8192" { assumption }; have r7 "rg a n (i + 1) x y 7 = 1" { assumption }
    have s "step (regs (rg a n (i + 1) x y) 4120 m) loop_code R W = regs (UPDATE (rg a n (i + 1) x y) 0 (m 8193)) 4124 m" { apply run_ldrb "loop_code" "rg a n (i + 1) x y" "4120" "4124" "0" "9" "7" "8193" { simp [loop_code_def] } { assumption } { rewrite [r9, r7, w1] } { assumption } }
    rewrite [s, rg_y, mv] }
  apply go_next "loop_code" "R" "W" "regs (rg a n (i + 1) x (grown a (i + 1))) 4124 m" "regs (rg a n (i + 1) x (grown a (i + 1))) 4128 (UPDATE m 8192 (grown a (i + 1)))"
  { note k rg_at "a" "n" "i + 1" "x" "grown a (i + 1)"; cases k; have r9 "rg a n (i + 1) x (grown a (i + 1)) 9 = 8192" { assumption }; have r5 "rg a n (i + 1) x (grown a (i + 1)) 5 = 0" { assumption }; have r0 "rg a n (i + 1) x (grown a (i + 1)) 0 = grown a (i + 1)" { assumption }
    have s "step (regs (rg a n (i + 1) x (grown a (i + 1))) 4124 m) loop_code R W = regs (rg a n (i + 1) x (grown a (i + 1))) 4128 (UPDATE m 8192 (MOD (rg a n (i + 1) x (grown a (i + 1)) 0) 256))" { apply run_strb "loop_code" "rg a n (i + 1) x (grown a (i + 1))" "4124" "4128" "0" "9" "5" "8192" { simp [loop_code_def] } { assumption } { rewrite [r9, r5, w0] } { assumption } }
    rewrite [s, r0, gm] }
  apply go_next "loop_code" "R" "W" "regs (rg a n (i + 1) x (grown a (i + 1))) 4128 (UPDATE m 8192 (grown a (i + 1)))" "regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4132 (UPDATE m 8192 (grown a (i + 1)))"
  { note k rg_at "a" "n" "i + 1" "x" "grown a (i + 1)"; cases k; have r2 "rg a n (i + 1) x (grown a (i + 1)) 2 = i + 1" { assumption }; have r10 "rg a n (i + 1) x (grown a (i + 1)) 10 = n" { assumption }
    have s "step (regs (rg a n (i + 1) x (grown a (i + 1))) 4128 (UPDATE m 8192 (grown a (i + 1)))) loop_code R W = regs (UPDATE (rg a n (i + 1) x (grown a (i + 1))) 4 (WSUB (rg a n (i + 1) x (grown a (i + 1)) 10) (rg a n (i + 1) x (grown a (i + 1)) 2))) 4132 (UPDATE m 8192 (grown a (i + 1)))" { apply run_sub { simp [loop_code_def] } { assumption } }
    rewrite [s, r2, r10, rg_x] }
  have l2 "(WSUB n (i + 1) = 0 <=> n = i + 1) /\ WSUB n (i + 1) < WORD" { apply gone >> assumption }; cases l2; have z "WSUB n (i + 1) = 0 <=> n = i + 1" { assumption }
  have br "step (regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4132 (UPDATE m 8192 (grown a (i + 1)))) loop_code R W = regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) (if WSUB n (i + 1) = 0 then 4136 else 4100) (UPDATE m 8192 (grown a (i + 1)))"
  { note k rg_at "a" "n" "i + 1" "WSUB n (i + 1)" "grown a (i + 1)"; cases k; apply run_cbr "loop_code" "rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))" "4132" "4136" "4100" "18446744073709551584" "WSUB n (i + 1)" { simp [loop_code_def] } { assumption } { assumption } { assumption } { assumption } }
  have br2 "step (regs (rg a n (i + 1) 0 (grown a (i + 1))) 4132 (UPDATE m 8192 (grown a (i + 1)))) loop_code R W = regs (rg a n (i + 1) 0 (grown a (i + 1))) 4136 (UPDATE m 8192 (grown a (i + 1)))" { note k rg_at "a" "n" "i + 1" "0" "grown a (i + 1)"; cases k; have zw "0 < WORD" { unfold [WORD_def]; arith }
      have br3 "step (regs (rg a n (i + 1) 0 (grown a (i + 1))) 4132 (UPDATE m 8192 (grown a (i + 1)))) loop_code R W = regs (rg a n (i + 1) 0 (grown a (i + 1))) (if 0 = 0 then 4136 else 4100) (UPDATE m 8192 (grown a (i + 1)))"
      { apply run_cbr "loop_code" "rg a n (i + 1) 0 (grown a (i + 1))" "4132" "4136" "4100" "18446744073709551584" "0" { simp [loop_code_def] } { assumption } { assumption } { assumption } { assumption } }
      simp_at br3 []; assumption }
  by_cases "n = i + 1"
  { have e "n = i + 1" { assumption }; have zz "WSUB n (i + 1) = 0" { rewrite [z]; assumption }
    have yes "n = i + 1 <=> T" { split { intro; simp } { intro; assumption } }
    rewrite [yes, cond_true]
    rewrite [zz]
    apply go_next "loop_code" "R" "W" "regs (rg a n (i + 1) 0 (grown a (i + 1))) 4132 (UPDATE m 8192 (grown a (i + 1)))" "regs (rg a n (i + 1) 0 (grown a (i + 1))) 4136 (UPDATE m 8192 (grown a (i + 1)))" { assumption }
    apply go_next "loop_code" "R" "W" "regs (rg a n (i + 1) 0 (grown a (i + 1))) 4136 (UPDATE m 8192 (grown a (i + 1)))" "regs (rg a n (i + 1) 0 (grown a (i + 1))) 65536 (UPDATE m 8192 (grown a (i + 1)))"
    { apply run_ret { simp [loop_code_def] } { note k rg_at "a" "n" "i + 1" "0" "grown a (i + 1)"; cases k; assumption } }
    apply reaches_rule1 }
  { have e "~(n = i + 1)" { assumption }; have zz "~(WSUB n (i + 1) = 0)" { rewrite [z]; assumption }
    have br2 "step (regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4132 (UPDATE m 8192 (grown a (i + 1)))) loop_code R W = regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4100 (UPDATE m 8192 (grown a (i + 1)))" { simp_at br [zz]; assumption }
    simp [e]
    apply go_next "loop_code" "R" "W" "regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4132 (UPDATE m 8192 (grown a (i + 1)))" "regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4100 (UPDATE m 8192 (grown a (i + 1)))" { assumption }
    apply go_next "loop_code" "R" "W" "regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4100 (UPDATE m 8192 (grown a (i + 1)))" "regs (rg a n (i + 2) (WSUB n (i + 1)) (grown a (i + 1))) 4104 (UPDATE m 8192 (grown a (i + 1)))"
    { note k rg_at "a" "n" "i + 1" "WSUB n (i + 1)" "grown a (i + 1)"; cases k; have r2 "rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1)) 2 = i + 1" { assumption }
      have s "step (regs (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 4100 (UPDATE m 8192 (grown a (i + 1)))) loop_code R W = regs (UPDATE (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1))) 2 (WADD (rg a n (i + 1) (WSUB n (i + 1)) (grown a (i + 1)) 2) 1)) 4104 (UPDATE m 8192 (grown a (i + 1)))" { apply run_addi { simp [loop_code_def] } { assumption } }
      have w "WADD (i + 1) 1 = i + 2" { have lt "i + 1 < n" { arith }; have q "WADD (i + 1) 1 = i + 1 + 1 /\ i + 1 + 1 < WORD /\ i + 1 < WORD" { apply next_number "i + 1" "n" >> assumption }; cases q; have q2 "WADD (i + 1) 1 = i + 1 + 1" { assumption }; rewrite [q2]; arith }
      rewrite [s, r2, w, rg_j] }
    apply reaches_rule1 }
qed
