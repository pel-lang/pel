theorem round_way: !a h n t p m i x y. i + t + 1 = n ==> n < WORD ==> p 0 = regs (rg a n i x y) 4100 zero ==> (!k. i < k ==> k <= n ==> p k = regs (rg 0 0 k 0 0) 4140 zero) ==>
  (!p m x y. 0 < t ==> p 0 = regs (rg a n (i + 1) x y) 4100 zero ==> (!k. i + 1 < k ==> k <= n ==> p k = regs (rg 0 0 k 0 0) 4140 zero) ==> way loop_code loop_act h (n + 1) p m) ==>
  way loop_code loop_act h (n + 1) p m
proof
  intro; note h0 loop_hops; cases h0; have nw "n < WORD" { assumption }; have lt "i < n" { arith }; have p0 "0 < n + 1" { arith }; have p1 "i + 1 < n + 1" { arith }; have ne "~(i + 1 = 0)" { arith }; have ne2 "~(0 = i + 1)" { arith }
  have nn "WADD i 1 = i + 1 /\ i + 1 < WORD /\ i < WORD" { apply next_number "i" "n" >> assumption }; cases nn; have iw "i + 1 < WORD" { assumption }; have inc "WADD i 1 = i + 1" { assumption }
  have c8 "cell_ok 8 8200" { unfold [cell_ok_def, WORD_def]; simp }; have c9 "cell_ok 8 8208" { unfold [cell_ok_def, WORD_def]; simp }
  have w0 "WADD 8192 0 = 8192" { assumption }; have w1 "WADD 8192 1 = 8193" { assumption }
  have wt "!k. i < k ==> k <= n ==> p k = regs (rg 0 0 k 0 0) 4140 zero" { assumption }
  have pk "p (i + 1) = regs (rg 0 0 (i + 1) 0 0) 4140 zero" { apply wt >> arith }
  apply ways_quiet "loop_code" "loop_act" "h" "n + 1" "p" "m" "0" "rg a n i x y" "4100" "rg a n (i + 1) x y" "4104" { assumption } { assumption } { simp [loop_act_def] }
  { intro; note k rg_at "a" "n" "i" "x" "y"; cases k; have r2 "rg a n i x y 2 = i" { assumption }
    have s "step (regs (rg a n i x y) 4100 g) loop_code R W = regs (UPDATE (rg a n i x y) 2 (WADD (rg a n i x y 2) 1)) 4104 g" { apply run_addi { simp [loop_code_def] } { assumption } }; rewrite [s, r2, inc, rg_j] }
  note kb rg_at "a" "n" "i + 1" "x" "y"; cases kb
  apply ways_tell "loop_code" "loop_act" "h" "n + 1" "UPDATE p 0 (regs (rg a n (i + 1) x y) 4104 zero)" "m" "0" "rg a n (i + 1) x y" "4104" "4108" "3" "8200" "i + 1" { assumption } { rewrite [update_at] } { simp [loop_act_def] } { assumption } { assumption } { assumption } { assumption } { assumption }
  rewrite [over_mach]
  obtain "?m1. load 8 m1 8200 = i + 1 /\ m1 = (\q. if cell 8 8200 q then store 8 (\x. 0) 8200 (i + 1) q else m q)" { exists "\q. if cell 8 8200 q then store 8 (\x. 0) 8200 (i + 1) q else m q"; split { apply ld_stored; assumption } { simp } }
  have e1 "m1 = (\q. if cell 8 8200 q then store 8 (\x. 0) 8200 (i + 1) q else m q)" { assumption }; have b1 "(\q. if cell 8 8200 q then store 8 (\x. 0) 8200 (i + 1) q else m q) = m1" { rewrite [e1] }
  rewrite [b1]; clear b1
  obtain "?p2. p2 (i + 1) = regs (rg 0 0 (i + 1) 0 0) 4140 zero /\ p2 = UPDATE p 0 (regs (rg a n (i + 1) x y) 4108 zero)" { exists "UPDATE p 0 (regs (rg a n (i + 1) x y) 4108 zero)"; split { have o "UPDATE p 0 (regs (rg a n (i + 1) x y) 4108 zero) (i + 1) = p (i + 1)" { apply update_off; assumption }; rewrite [o, pk] } { simp } }
  have e2 "p2 = UPDATE p 0 (regs (rg a n (i + 1) x y) 4108 zero)" { assumption }; have b2 "UPDATE p 0 (regs (rg a n (i + 1) x y) 4108 zero) = p2" { rewrite [e2] }
  rewrite [b2]; clear b2
  note kc rg_at "0" "0" "i + 1" "0" "0"; cases kc
  apply ways_ask "loop_code" "loop_act" "h" "n + 1" "p2" "m1" "i + 1" "rg 0 0 (i + 1) 0 0" "4140" "4144" "4148" "4152" "3" "8200" "i + 1" { assumption } { assumption } { simp [loop_act_def] } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { simp [loop_act_def] } { simp [loop_code_def] } { assumption } { simp [loop_act_def] } { simp [loop_code_def] } { assumption }
  rewrite [rg_x]
  have r9 "rg 0 0 (i + 1) 0 0 9 = 8192" { assumption }; have r5 "rg 0 0 (i + 1) 0 0 5 = 0" { assumption }
  apply ways_load "loop_code" "loop_act" "h" "n + 1" "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 0) 4152 zero)" "m1" "i + 1" "rg 0 0 (i + 1) 0 0" "4152" "4156" "0" "9" "5" "8192" "m1 8192" { assumption } { rewrite [update_at] } { simp [loop_act_def] } { simp [loop_code_def] } { assumption } { rewrite [r9, r5, w0] } { simp }
  rewrite [over_mach, rg_y]
  apply ways_quiet "loop_code" "loop_act" "h" "n + 1" "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (m1 8192)) 4156 zero)" "m1" "i + 1" "rg 0 0 (i + 1) 0 (m1 8192)" "4156" "rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)" "4160" { assumption } { rewrite [update_at] } { simp [loop_act_def] }
  { intro; note k rg_at "0" "0" "i + 1" "0" "m1 8192"; cases k; have r0 "rg 0 0 (i + 1) 0 (m1 8192) 0 = m1 8192" { assumption }
    have s "step (regs (rg 0 0 (i + 1) 0 (m1 8192)) 4156 g) loop_code R W = regs (UPDATE (rg 0 0 (i + 1) 0 (m1 8192)) 0 (WADD (rg 0 0 (i + 1) 0 (m1 8192) 0) 1)) 4160 g" { apply run_addi { simp [loop_code_def] } { assumption } }; rewrite [s, r0, rg_y] }
  rewrite [over_mach]
  note kd rg_at "0" "0" "i + 1" "0" "WADD (m1 8192) 1"; cases kd
  have s9 "rg 0 0 (i + 1) 0 (WADD (m1 8192) 1) 9 = 8192" { assumption }; have s7 "rg 0 0 (i + 1) 0 (WADD (m1 8192) 1) 7 = 1" { assumption }; have s0 "rg 0 0 (i + 1) 0 (WADD (m1 8192) 1) 0 = WADD (m1 8192) 1" { assumption }
  apply ways_store "loop_code" "loop_act" "h" "n + 1" "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4160 zero)" "m1" "i + 1" "rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)" "4160" "4164" "0" "9" "7" "8193" "MOD (WADD (m1 8192) 1) 256" { assumption } { rewrite [update_at] } { simp [loop_act_def] } { simp [loop_code_def] } { assumption } { arith } { rewrite [s9, s7, w1] } { rewrite [s0] }
  rewrite [over_mach]
  apply ways_tell "loop_code" "loop_act" "h" "n + 1" "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4164 zero)" "UPDATE m1 8193 (MOD (WADD (m1 8192) 1) 256)" "i + 1" "rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)" "4164" "4168" "6" "8208" "i + 1" { assumption } { rewrite [update_at] } { simp [loop_act_def] } { assumption } { assumption } { assumption } { assumption } { assumption }
  rewrite [over_mach]
  obtain "?m2. load 8 m2 8208 = i + 1 /\ m2 = (\q. if cell 8 8208 q then store 8 (\x. 0) 8208 (i + 1) q else UPDATE m1 8193 (MOD (WADD (m1 8192) 1) 256) q)" { exists "\q. if cell 8 8208 q then store 8 (\x. 0) 8208 (i + 1) q else UPDATE m1 8193 (MOD (WADD (m1 8192) 1) 256) q"; split { apply ld_stored; assumption } { simp } }
  have e3 "m2 = (\q. if cell 8 8208 q then store 8 (\x. 0) 8208 (i + 1) q else UPDATE m1 8193 (MOD (WADD (m1 8192) 1) 256) q)" { assumption }; have b3 "(\q. if cell 8 8208 q then store 8 (\x. 0) 8208 (i + 1) q else UPDATE m1 8193 (MOD (WADD (m1 8192) 1) 256) q) = m2" { rewrite [e3] }
  rewrite [b3]; clear b3
  have off "!k. ~(k = 0) ==> p2 k = p k" { intro; rewrite [e2]; apply update_off; assumption }
  have z0 "p2 0 = regs (rg a n (i + 1) x y) 4108 zero" { rewrite [e2, update_at] }
  obtain "?p3. p3 0 = regs (rg a n (i + 1) x y) 4108 zero /\ (!k. i + 1 < k ==> p3 k = p k) /\ p3 = UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4168 zero)"
  { exists "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4168 zero)"; conjs { have o "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4168 zero) 0 = p2 0" { apply update_off; assumption }; rewrite [o, z0] }
    { intro; have o "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4168 zero) k = p2 k" { apply update_off; arith }; rewrite [o]; apply off; arith } { simp } }
  have e4 "p3 = UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4168 zero)" { assumption }; have b4 "UPDATE p2 (i + 1) (regs (rg 0 0 (i + 1) 0 (WADD (m1 8192) 1)) 4168 zero) = p3" { rewrite [e4] }
  rewrite [b4]; clear b4
  have later "!k. i + 1 < k ==> p3 k = p k" { assumption }
  apply ways_ask "loop_code" "loop_act" "h" "n + 1" "p3" "m2" "0" "rg a n (i + 1) x y" "4108" "4112" "4116" "4120" "6" "8208" "i + 1" { assumption } { assumption } { simp [loop_act_def] } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { simp [loop_act_def] } { simp [loop_code_def] } { assumption } { simp [loop_act_def] } { simp [loop_code_def] } { assumption }
  rewrite [rg_x]
  note ke rg_at "a" "n" "i + 1" "0" "y"; cases ke; have t9 "rg a n (i + 1) 0 y 9 = 8192" { assumption }; have t7 "rg a n (i + 1) 0 y 7 = 1" { assumption }
  apply ways_load "loop_code" "loop_act" "h" "n + 1" "UPDATE p3 0 (regs (rg a n (i + 1) 0 y) 4120 zero)" "m2" "0" "rg a n (i + 1) 0 y" "4120" "4124" "0" "9" "7" "8193" "m2 8193" { assumption } { rewrite [update_at] } { simp [loop_act_def] } { simp [loop_code_def] } { assumption } { rewrite [t9, t7, w1] } { simp }
  rewrite [over_mach, rg_y]
  note kf rg_at "a" "n" "i + 1" "0" "m2 8193"; cases kf; have v9 "rg a n (i + 1) 0 (m2 8193) 9 = 8192" { assumption }; have v5 "rg a n (i + 1) 0 (m2 8193) 5 = 0" { assumption }; have v0 "rg a n (i + 1) 0 (m2 8193) 0 = m2 8193" { assumption }; have v2 "rg a n (i + 1) 0 (m2 8193) 2 = i + 1" { assumption }; have v10 "rg a n (i + 1) 0 (m2 8193) 10 = n" { assumption }
  apply ways_store "loop_code" "loop_act" "h" "n + 1" "UPDATE p3 0 (regs (rg a n (i + 1) 0 (m2 8193)) 4124 zero)" "m2" "0" "rg a n (i + 1) 0 (m2 8193)" "4124" "4128" "0" "9" "5" "8192" "MOD (m2 8193) 256" { assumption } { rewrite [update_at] } { simp [loop_act_def] } { simp [loop_code_def] } { assumption } { arith } { rewrite [v9, v5, w0] } { rewrite [v0] }
  rewrite [over_mach]
  apply ways_quiet "loop_code" "loop_act" "h" "n + 1" "UPDATE p3 0 (regs (rg a n (i + 1) 0 (m2 8193)) 4128 zero)" "UPDATE m2 8192 (MOD (m2 8193) 256)" "0" "rg a n (i + 1) 0 (m2 8193)" "4128" "rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)" "4132" { assumption } { rewrite [update_at] } { simp [loop_act_def] }
  { intro; have s "step (regs (rg a n (i + 1) 0 (m2 8193)) 4128 g) loop_code R W = regs (UPDATE (rg a n (i + 1) 0 (m2 8193)) 4 (WSUB (rg a n (i + 1) 0 (m2 8193) 10) (rg a n (i + 1) 0 (m2 8193) 2))) 4132 g" { apply run_sub { simp [loop_code_def] } { assumption } }; rewrite [s, v2, v10, rg_x] }
  rewrite [over_mach]
  have l2 "(WSUB n (i + 1) = 0 <=> n = i + 1) /\ WSUB n (i + 1) < WORD" { apply gone >> assumption }; cases l2; have z "WSUB n (i + 1) = 0 <=> n = i + 1" { assumption }
  note kg rg_at "a" "n" "i + 1" "WSUB n (i + 1)" "m2 8193"; cases kg
  have br "!g R W. step (regs (rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)) 4132 g) loop_code R W = regs (rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)) (if WSUB n (i + 1) = 0 then 4136 else 4100) g"
  { intro; apply run_cbr "loop_code" "rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)" "4132" "4136" "4100" "18446744073709551584" "WSUB n (i + 1)" { simp [loop_code_def] } { assumption } { assumption } { assumption } { assumption } }
  apply ways_quiet "loop_code" "loop_act" "h" "n + 1" "UPDATE p3 0 (regs (rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)) 4132 zero)" "UPDATE m2 8192 (MOD (m2 8193) 256)" "0" "rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)" "4132" "rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)" "if WSUB n (i + 1) = 0 then 4136 else 4100" { assumption } { rewrite [update_at] } { simp [loop_act_def] } { assumption }
  rewrite [over_mach]
  by_cases "WSUB n (i + 1) = 0"
  { have yt "WSUB n (i + 1) = 0 <=> T" { split { intro; simp } { intro; assumption } }; rewrite [yt, cond_true]
    apply ways_quiet "loop_code" "loop_act" "h" "n + 1" "UPDATE p3 0 (regs (rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)) 4136 zero)" "UPDATE m2 8192 (MOD (m2 8193) 256)" "0" "rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)" "4136" "rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)" "65536" { assumption } { rewrite [update_at] } { simp [loop_act_def] }
    { intro; apply run_ret { simp [loop_code_def] } { assumption } }
    rewrite [over_mach]; note k regs_parts "rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)" "65536" "zero"; cases k; have cn "counter (regs (rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)) 65536 zero) = 65536" { assumption }
    apply way_rest { assumption } { rewrite [update_at, cn]; simp [loop_act_def] } }
  { have nz "~(WSUB n (i + 1) = 0)" { assumption }; have nt "WSUB n (i + 1) = 0 <=> F" { split { intro; absurd } { intro; absurd } }; rewrite [nt, cond_false]
    have nm "~(n = i + 1)" { unfold_at nz [z]; assumption }
    have ih "!p m x y. 0 < t ==> p 0 = regs (rg a n (i + 1) x y) 4100 zero ==> (!k. i + 1 < k ==> k <= n ==> p k = regs (rg 0 0 k 0 0) 4140 zero) ==> way loop_code loop_act h (n + 1) p m" { assumption }
    apply ih "UPDATE p3 0 (regs (rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)) 4100 zero)" "UPDATE m2 8192 (MOD (m2 8193) 256)" "WSUB n (i + 1)" "m2 8193" { arith } { rewrite [update_at] }
    { intro; have o "UPDATE p3 0 (regs (rg a n (i + 1) (WSUB n (i + 1)) (m2 8193)) 4100 zero) k = p3 k" { apply update_off; arith }; have o2 "p3 k = p k" { apply later; assumption }; rewrite [o, o2]; apply wt { arith } { assumption } } }
qed
