define pair_code p =
  if p = 4096 then Strb 1 9 5 else if p = 4108 then Sub 4 4 2 else if p = 4112 then Ext (Cbr 1 1 4 18446744073709551608)
  else if p = 4116 then Ldrb 0 9 7 else if p = 4120 then Ret else if p = 4128 then Sub 4 4 2 else if p = 4132 then Ext (Cbr 1 1 4 18446744073709551608)
  else if p = 4136 then Ldrb 0 9 5 else if p = 4140 then Addi 0 0 1 else if p = 4144 then Strb 0 9 7 else if p = 4152 then Ret else Undefined;

define pair_act p =
  if p = 4100 then Last 8 T 2 3 else if p = 4104 then First 8 1 4 6 
  else if p = 4124 then First 8 1 4 3 else if p = 4148 then Last 8 T 2 6 else if p = 65536 then Rest else Quiet;

define homes a x y = \d:num. if d = 0 then y else if d = 1 then a else if d = 2 then 7 else if d = 3 then 8200 else if d = 4 then x
  else if d = 6 then 8208 else if d = 7 then 1 else if d = 9 then 8192 else if d = 30 then 65536 else 0;

define at_place a x y p m = Mach (homes a x y) F F p m F F;

define zero = \q:num. 0;

define both = \q:num. (q = 8192 \/ q = 8193);

define duo = Pool 2 (\j. 8200) (\j. 8208) (\j. 7) (\j q. q = 8192) (\j q. q = 8193) (\j. at_place 0 7 0 4128 zero) both both;

theorem pair_decent: decent pair_code pair_act
proof
  unfold [decent_def]; intro; unfold [pair_act_def, pair_code_def]
  by_cases "p = 4100" { right; simp [h1] }
  by_cases "p = 4104" { right; simp [h2] }
  by_cases "p = 4124" { right; simp [h3] }
  by_cases "p = 4148" { right; simp [h4] }
  by_cases "p = 65536" { right; simp [h5] }
  left; simp [h1, h2, h3, h4, h5]
qed

theorem homes_x: !a x y v. UPDATE (homes a x y) 4 v = homes a v y
proof intro; ext; unfold [UPDATE_def, homes_def]; by_cases "x' = 4" { simp [h1] } { simp [h1] } qed

theorem homes_y: !a x y v. UPDATE (homes a x y) 0 v = homes a x v
proof intro; ext; unfold [UPDATE_def, homes_def]; by_cases "x' = 0" { simp [h1] } { simp [h1] } qed

theorem hop: WADD 4096 4 = 4100 /\ WADD 4108 4 = 4112 /\ WADD 4112 4 = 4116 /\ WADD 4112 18446744073709551608 = 4104 /\ WADD 4116 4 = 4120 /\
  WADD 4100 4 = 4104 /\ WADD 4104 4 = 4108 /\ WADD 4124 4 = 4128 /\ WADD 4128 4 = 4132 /\ WADD 4132 4 = 4136 /\ WADD 4132 18446744073709551608 = 4124 /\
  WADD 4136 4 = 4140 /\ WADD 4140 4 = 4144 /\ WADD 4144 4 = 4148 /\ WADD 4148 4 = 4152 /\ WADD 8192 0 = 8192 /\ WADD 8192 1 = 8193
proof unfold [WADD_def, WORD_def]; conjs >> arith qed

theorem go_next: !f R W s t u. step s f R W = t ==> reaches f R W t u ==> reaches f R W s u
proof intro; apply reaches_rule2; rewrite [h1]; assumption qed

theorem lost: !x. x < WORD ==> (WSUB x 7 = 0 <=> x = 7) /\ WSUB x 7 < WORD
proof
  intro; unfold_at h1 [WORD_def]; unfold [WSUB_def, WORD_def]; diffs; split
  { split { intro; arith } { intro; arith } } { arith }
qed

theorem at_4096: !a x y m R W. W 8192 ==> step (at_place a x y 4096 m) pair_code R W = at_place a x y 4100 (UPDATE m 8192 (MOD a 256))
proof
  intro; note h hop; cases h; unfold [at_place_def]; rewrite [step_def]
  have c "pair_code 4096 = Strb 1 9 5" { simp [pair_code_def] }
  have r9 "homes a x y 9 = 8192" { simp [homes_def] }; have r5 "homes a x y 5 = 0" { simp [homes_def] }; have r1 "homes a x y 1 = a" { simp [homes_def] }
  rewrite [c, go_def, r9, r5, r1]; simp [h1, h2, h17]
qed

theorem at_sub: !a x y m R W p q. pair_code p = Sub 4 4 2 ==> WADD p 4 = q ==> step (at_place a x y p m) pair_code R W = at_place a (WSUB x 7) y q m
proof
  intro; unfold [at_place_def]; rewrite [step_def]
  have r4 "homes a x y 4 = x" { simp [homes_def] }; have r2 "homes a x y 2 = 7" { simp [homes_def] }
  rewrite [h1, go_def, r4, r2, homes_x, h2]
qed

theorem at_back: !a x y m R W p q r. pair_code p = Ext (Cbr 1 1 4 18446744073709551608) ==> WADD p 4 = q ==> WADD p 18446744073709551608 = r ==> x < WORD ==>
  step (at_place a x y p m) pair_code R W = at_place a x y (if x = 0 then q else r) m
proof
  intro; unfold [at_place_def]; rewrite [step_def]
  have r4 "aget 1 (homes a x y) 4 = x" { unfold [aget_def, alim_def, homes_def]; simp; apply word_same; assumption }
  rewrite [h1, go_def, ago_def, r4, h2, h3]; by_cases "x = 0" { simp [h5] } { simp [h5] }
qed

theorem at_4116: !a x y m R W. R 8193 ==> step (at_place a x y 4116 m) pair_code R W = at_place a x (m 8193) 4120 m
proof
  intro; note h hop; cases h; unfold [at_place_def]; rewrite [step_def]
  have c "pair_code 4116 = Ldrb 0 9 7" { simp [pair_code_def] }
  have r9 "homes a x y 9 = 8192" { simp [homes_def] }; have r7 "homes a x y 7 = 1" { simp [homes_def] }
  have w "WADD 8192 1 = 8193" { assumption }; have w4 "WADD 4116 4 = 4120" { assumption }
  rewrite [c, go_def, r9, r7, w, w4, homes_y]; simp [h1]
qed

theorem at_4136: !a x y m R W. R 8192 ==> step (at_place a x y 4136 m) pair_code R W = at_place a x (m 8192) 4140 m
proof
  intro; note h hop; cases h; unfold [at_place_def]; rewrite [step_def]
  have c "pair_code 4136 = Ldrb 0 9 5" { simp [pair_code_def] }
  have r9 "homes a x y 9 = 8192" { simp [homes_def] }; have r5 "homes a x y 5 = 0" { simp [homes_def] }
  have w "WADD 8192 0 = 8192" { assumption }; have w4 "WADD 4136 4 = 4140" { assumption }
  rewrite [c, go_def, r9, r5, w, w4, homes_y]; simp [h1]
qed

theorem at_4140: !a x y m R W. step (at_place a x y 4140 m) pair_code R W = at_place a x (WADD y 1) 4144 m
proof
  intro; note h hop; cases h; unfold [at_place_def]; rewrite [step_def]
  have c "pair_code 4140 = Addi 0 0 1" { simp [pair_code_def] }
  have r0 "homes a x y 0 = y" { simp [homes_def] }
  have w4 "WADD 4140 4 = 4144" { assumption }
  rewrite [c, go_def, r0, w4, homes_y]
qed

theorem at_4144: !a x y m R W. W 8193 ==> step (at_place a x y 4144 m) pair_code R W = at_place a x y 4148 (UPDATE m 8193 (MOD y 256))
proof
  intro; note h hop; cases h; unfold [at_place_def]; rewrite [step_def]
  have c "pair_code 4144 = Strb 0 9 7" { simp [pair_code_def] }
  have r9 "homes a x y 9 = 8192" { simp [homes_def] }; have r7 "homes a x y 7 = 1" { simp [homes_def] }; have r0 "homes a x y 0 = y" { simp [homes_def] }
  have w "WADD 8192 1 = 8193" { assumption }; have w4 "WADD 4144 4 = 4148" { assumption }
  rewrite [c, go_def, r9, r7, r0, w, w4]; simp [h1]
qed

theorem at_ret: !a x y m R W p. pair_code p = Ret ==> step (at_place a x y p m) pair_code R W = at_place a x y 65536 m
proof
  intro; unfold [at_place_def]; rewrite [step_def]
  have r30 "homes a x y 30 = 65536" { simp [homes_def] }
  rewrite [h1, go_def, r30]
qed

theorem place_gain: !a x y p m v. v < WORD ==> gain (at_place a x y p m) 4 v = at_place a v y (WADD p 4) m
proof
  intro; unfold [at_place_def]; rewrite [gain_def]; have e "MOD v WORD = v" { apply word_same; assumption }
  unfold [aput_def, alim_def]; simp [e, homes_x]
qed

theorem place_pass: !a x y p m. pass (at_place a x y p m) = at_place a x y (WADD p 4) m
proof intro; unfold [at_place_def]; rewrite [pass_def] qed

theorem place_shed: !a x y p m. shed (at_place a x y p m) = at_place a x y p zero
proof intro; unfold [at_place_def, zero_def]; rewrite [shed_def] qed

theorem place_on: !a x y p m g. placed_on (at_place a x y p m) g = at_place a x y p g
proof intro; unfold [at_place_def]; rewrite [placed_on_def] qed

theorem place_parts: !a x y p m. counter (at_place a x y p m) = p /\ memory (at_place a x y p m) = m /\ bank (at_place a x y p m) = homes a x y
proof intro; unfold [at_place_def]; simp [counter_def, memory_def, bank_def] qed

theorem poll_back: !a y m p q r t R W. pair_code p = Sub 4 4 2 ==> WADD p 4 = q ==> pair_code q = Ext (Cbr 1 1 4 18446744073709551608) ==>
  WADD q 4 = t ==> WADD q 18446744073709551608 = r ==> !v. v < WORD ==>
  reaches pair_code R W (at_place a v y p m) (at_place a (WSUB v 7) y (if v = 7 then t else r) m)
proof
  intro; note l lost "v"; have l2 "(WSUB v 7 = 0 <=> v = 7) /\ WSUB v 7 < WORD" { apply l; assumption }; cases l2
  have z "WSUB v 7 = 0 <=> v = 7" { assumption }
  apply go_next "pair_code" "R" "W" "at_place a v y p m" "at_place a (WSUB v 7) y q m" { apply at_sub >> assumption }
  apply go_next "pair_code" "R" "W" "at_place a (WSUB v 7) y q m" "at_place a (WSUB v 7) y (if v = 7 then t else r) m"
  { have s "step (at_place a (WSUB v 7) y q m) pair_code R W = at_place a (WSUB v 7) y (if WSUB v 7 = 0 then t else r) m" { apply at_back >> assumption }
    rewrite [s, z] }
  apply reaches_rule1
qed
