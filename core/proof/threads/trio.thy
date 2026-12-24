define trio_code p =
  if p = 4096 then Strb 1 9 5 else if p = 4100 then Strb 8 10 5
  else if p = 4116 then Sub 4 4 2 else if p = 4120 then Ext (Cbr 1 1 4 18446744073709551608)
  else if p = 4128 then Sub 4 4 2 else if p = 4132 then Ext (Cbr 1 1 4 18446744073709551608)
  else if p = 4136 then Ldrb 0 9 7 else if p = 4140 then Ldrb 1 10 7
  else if p = 4152 then Sub 4 4 2 else if p = 4156 then Ext (Cbr 1 1 4 18446744073709551608)
  else if p = 4160 then Ldrb 0 9 5 else if p = 4164 then Addi 0 0 1 else if p = 4168 then Strb 0 9 7 else Undefined;

define trio_act p =
  if p = 4104 then Last 8 T 2 3 else if p = 4108 then Last 8 T 2 11 else if p = 4112 then First 8 1 4 6 else if p = 4124 then First 8 1 4 12
  else if p = 4144 then Rest else if p = 4148 then First 8 1 4 3 else if p = 4172 then Last 8 T 2 6 else if p = 4176 then Rest else Quiet;

theorem trio_decent: decent trio_code trio_act
proof
  unfold [decent_def]; intro; unfold [trio_act_def, trio_code_def]
  by_cases "p = 4104" { right; simp [h1] }
  by_cases "p = 4108" { right; simp [h2] }
  by_cases "p = 4112" { right; simp [h3] }
  by_cases "p = 4124" { right; simp [h4] }
  by_cases "p = 4144" { right; simp [h5] }
  by_cases "p = 4148" { right; simp [h6] }
  by_cases "p = 4172" { right; simp [h7] }
  by_cases "p = 4176" { right; simp [h8] }
  left; simp [h1, h2, h3, h4, h5, h6, h7, h8]
qed

define regs (r:num -> num) p m = Mach r F F p m F F;

theorem regs_parts: !r p m. counter (regs r p m) = p /\ memory (regs r p m) = m /\ bank (regs r p m) = r
proof intro; unfold [regs_def]; simp [counter_def, memory_def, bank_def] qed

theorem regs_gain: !r p m v. v < WORD ==> gain (regs r p m) 4 v = regs (UPDATE r 4 v) (WADD p 4) m
proof
  intro; unfold [regs_def]; rewrite [gain_def]; have e "MOD v WORD = v" { apply word_same; assumption }
  unfold [aput_def, alim_def]; simp [e]
qed

theorem regs_pass: !r p m. pass (regs r p m) = regs r (WADD p 4) m
proof intro; unfold [regs_def]; rewrite [pass_def] qed

theorem regs_shed: !r p m. shed (regs r p m) = regs r p zero
proof intro; unfold [regs_def, zero_def]; rewrite [shed_def] qed

theorem regs_on: !r p m g. placed_on (regs r p m) g = regs r p g
proof intro; unfold [regs_def]; rewrite [placed_on_def] qed

theorem run_strb: !f r p q t n k P m R W. f p = Strb t n k ==> WADD p 4 = q ==> WADD (r n) (r k) = P ==> W P ==>
  step (regs r p m) f R W = regs r q (UPDATE m P (MOD (r t) 256))
proof intro; unfold [regs_def]; rewrite [step_def, h1, go_def, h2, h3]; simp [h4] qed

theorem run_ldrb: !f r p q t n k P m R W. f p = Ldrb t n k ==> WADD p 4 = q ==> WADD (r n) (r k) = P ==> R P ==>
  step (regs r p m) f R W = regs (UPDATE r t (m P)) q m
proof intro; unfold [regs_def]; rewrite [step_def, h1, go_def, h2, h3]; simp [h4] qed

theorem run_addi: !f r p q d n k m R W. f p = Addi d n k ==> WADD p 4 = q ==> step (regs r p m) f R W = regs (UPDATE r d (WADD (r n) k)) q m
proof intro; unfold [regs_def]; rewrite [step_def, h1, go_def, h2] qed

theorem run_back: !f r p d q s x m R W. f p = Sub 4 4 2 ==> WADD p 4 = d ==> f d = Ext (Cbr 1 1 4 18446744073709551608) ==> WADD d 4 = q ==> WADD d 18446744073709551608 = s ==>
  r 2 = 7 ==> r 4 = x ==> x < WORD ==> reaches f R W (regs r p m) (regs (UPDATE r 4 (WSUB x 7)) (if x = 7 then q else s) m)
proof
  intro; note l lost "x"; have l2 "(WSUB x 7 = 0 <=> x = 7) /\ WSUB x 7 < WORD" { apply l; assumption }; cases l2
  have z "WSUB x 7 = 0 <=> x = 7" { assumption }; have lt "WSUB x 7 < WORD" { assumption }
  have s1 "step (regs r p m) f R W = regs (UPDATE r 4 (WSUB x 7)) d m" { unfold [regs_def]; rewrite [step_def, h1, go_def, h2, h6, h7] }
  have s2 "step (regs (UPDATE r 4 (WSUB x 7)) d m) f R W = regs (UPDATE r 4 (WSUB x 7)) (if x = 7 then q else s) m"
  { unfold [regs_def]; have r4 "aget 1 (UPDATE r 4 (WSUB x 7)) 4 = WSUB x 7" { unfold [aget_def, alim_def]; simp [update_at]; apply word_same; assumption }
    rewrite [step_def, h3, go_def, ago_def, r4, h4, h5, z]; by_cases "x = 7" { simp [h11] } { simp [h11] } }
  apply go_next "f" "R" "W" "regs r p m" "regs (UPDATE r 4 (WSUB x 7)) d m" { assumption }
  apply go_next "f" "R" "W" "regs (UPDATE r 4 (WSUB x 7)) d m" "regs (UPDATE r 4 (WSUB x 7)) (if x = 7 then q else s) m" { assumption }
  apply reaches_rule1
qed
