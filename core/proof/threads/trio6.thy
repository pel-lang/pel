theorem four_words: a_word 8200 /\ a_word 8208 /\ a_word 8216 /\ a_word 8224 /\ cell_ok 8 8200 /\ cell_ok 8 8208 /\ cell_ok 8 8216 /\ cell_ok 8 8224 /\ 7 < WORD
proof conjs >> { { unfold [a_word_def]; simp } | { unfold [cell_ok_def, WORD_def]; simp } } qed

theorem lead_last: !h p m a b. p 0 = regs (lead_regs a b) 4112 zero ==> load 8 m 8208 = 7 ==> load 8 m 8224 = 7 ==> way trio_code trio_act h 3 p m
proof
  intro; note h0 hops; cases h0; note fw four_words; cases fw
  have z4 "UPDATE (lead_regs a b) 4 0 = lead_regs a b" { ext; unfold [UPDATE_def]; by_cases "x = 4" { have x4 "x = 4" { assumption }; simp [x4, lead_regs_def] } { have x4 "~(x = 4)" { assumption }; simp [x4] } }
  apply ways_ask "trio_code" "trio_act" "h" "3" "p" "m" "0" "lead_regs a b" "4112" "4116" "4120" "4124" "6" "8208" "7" { arith } { assumption } { simp [trio_act_def] } { simp [lead_regs_def] } { simp [lead_regs_def] } { assumption } { assumption } { assumption } { assumption } { simp [trio_act_def] } { simp [trio_code_def] } { assumption } { simp [trio_act_def] } { simp [trio_code_def] } { assumption }
  rewrite [z4]
  apply ways_ask "trio_code" "trio_act" "h" "3" "UPDATE p 0 (regs (lead_regs a b) 4124 zero)" "m" "0" "lead_regs a b" "4124" "4128" "4132" "4136" "12" "8224" "7" { arith } { rewrite [update_at] } { simp [trio_act_def] } { simp [lead_regs_def] } { simp [lead_regs_def] } { assumption } { assumption } { assumption } { assumption } { simp [trio_act_def] } { simp [trio_code_def] } { assumption } { simp [trio_act_def] } { simp [trio_code_def] } { assumption }
  rewrite [z4]
  rewrite [over_mach]
  apply ways_load "trio_code" "trio_act" "h" "3" "UPDATE p 0 (regs (lead_regs a b) 4136 zero)" "m" "0" "lead_regs a b" "4136" "4140" "0" "9" "7" "8193" "m 8193" { arith } { rewrite [update_at] } { simp [trio_act_def] } { simp [trio_code_def] } { assumption } { have e9 "lead_regs a b 9 = 8192" { simp [lead_regs_def] }; have e7 "lead_regs a b 7 = 1" { simp [lead_regs_def] }; have w "WADD 8192 1 = 8193" { assumption }; rewrite [e9, e7, w] } { simp }
  rewrite [over_mach]
  apply ways_load "trio_code" "trio_act" "h" "3" "UPDATE p 0 (regs (UPDATE (lead_regs a b) 0 (m 8193)) 4140 zero)" "m" "0" "UPDATE (lead_regs a b) 0 (m 8193)" "4140" "4144" "1" "10" "7" "8195" "m 8195" { arith } { rewrite [update_at] } { simp [trio_act_def] } { simp [trio_code_def] } { assumption }
  { have e9 "UPDATE (lead_regs a b) 0 (m 8193) 10 = 8194" { unfold [UPDATE_def]; simp [lead_regs_def] }; have e7 "UPDATE (lead_regs a b) 0 (m 8193) 7 = 1" { unfold [UPDATE_def]; simp [lead_regs_def] }; have w "WADD 8194 1 = 8195" { assumption }; rewrite [e9, e7, w] } { simp }
  rewrite [over_mach]
  note k regs_parts "UPDATE (UPDATE (lead_regs a b) 0 (m 8193)) 1 (m 8195)" "4144" "zero"; cases k
  have cn "counter (regs (UPDATE (UPDATE (lead_regs a b) 0 (m 8193)) 1 (m 8195)) 4144 zero) = 4144" { assumption }
  apply way_rest { arith } { rewrite [update_at, cn]; simp [trio_act_def] }
qed

theorem kids_way: !h p m a b. p 0 = regs (lead_regs a b) 4112 zero ==> p 1 = regs (UPDATE (kid_regs 1) 4 0) 4148 zero ==> p 2 = regs (UPDATE (kid_regs 2) 4 0) 4148 zero ==>
  load 8 m 8200 = 7 ==> load 8 m 8216 = 7 ==> way trio_code trio_act h 3 p m
proof
  intro; note pl places; cases pl; note fw four_words; cases fw
  have b1 "base 1 = 8192" { assumption }; have b2 "base 2 = 8194" { assumption }; have s1 "start_word 1 = 8200" { assumption }; have s2 "start_word 2 = 8216" { assumption }; have d1 "done_word 1 = 8208" { assumption }; have d2 "done_word 2 = 8224" { assumption }
  apply child_way "h" "3" "p" "m" "1" "1" { arith } { assumption } { rewrite [s1]; assumption } { rewrite [s1]; assumption } { rewrite [d1]; assumption } { rewrite [b1]; arith }
  intro; have k1 "keeps_words m g (done_word 1)" { assumption }; unfold_at k1 [keeps_words_def, d1]
  have g1 "load 8 g (done_word 1) = 7" { assumption }; unfold_at g1 [d1]
  have kp "!w. a_word w ==> ~(w = 8208) ==> load 8 g w = load 8 m w" { assumption }
  have g2 "load 8 g 8216 = 7" { have e "load 8 g 8216 = load 8 m 8216" { apply kp { assumption } { arith } }; rewrite [e]; assumption }
  have o0 "UPDATE p 1 (regs r 4176 zero) 0 = p 0" { apply update_off; arith }; have o2 "UPDATE p 1 (regs r 4176 zero) 2 = p 2" { apply update_off; arith }
  apply child_way "h" "3" "UPDATE p 1 (regs r 4176 zero)" "g" "2" "2" { arith } { rewrite [o2]; assumption } { rewrite [s2]; assumption } { rewrite [s2]; assumption } { rewrite [d2]; assumption } { rewrite [b2]; arith }
  intro; have k2 "keeps_words g g' (done_word 2)" { assumption }; unfold_at k2 [keeps_words_def, d2]
  have g3 "load 8 g' (done_word 2) = 7" { assumption }; unfold_at g3 [d2]
  have kp2 "!w. a_word w ==> ~(w = 8224) ==> load 8 g' w = load 8 g w" { assumption }
  have g4 "load 8 g' 8208 = 7" { have e "load 8 g' 8208 = load 8 g 8208" { apply kp2 { assumption } { arith } }; rewrite [e]; assumption }
  have o3 "UPDATE (UPDATE p 1 (regs r 4176 zero)) 2 (regs r' 4176 zero) 0 = UPDATE p 1 (regs r 4176 zero) 0" { apply update_off; arith }
  apply lead_last "h" "UPDATE (UPDATE p 1 (regs r 4176 zero)) 2 (regs r' 4176 zero)" "g'" "a" "b" { rewrite [o3, o0]; assumption } { assumption } { assumption }
qed

theorem trio_way: !h p a b. p 0 = regs (lead_regs a b) 4096 zero ==> p 1 = regs (UPDATE (kid_regs 1) 4 0) 4148 zero ==> p 2 = regs (UPDATE (kid_regs 2) 4 0) 4148 zero ==> way trio_code trio_act h 3 p h
proof
  intro; note h0 hops; cases h0; note fw four_words; cases fw
  apply ways_store "trio_code" "trio_act" "h" "3" "p" "h" "0" "lead_regs a b" "4096" "4100" "1" "9" "5" "8192" "MOD (lead_regs a b 1) 256" { arith } { assumption } { simp [trio_act_def] } { simp [trio_code_def] } { assumption } { arith } { have e9 "lead_regs a b 9 = 8192" { simp [lead_regs_def] }; have e5 "lead_regs a b 5 = 0" { simp [lead_regs_def] }; have w "WADD 8192 0 = 8192" { assumption }; rewrite [e9, e5, w] } { simp }
  apply ways_store "trio_code" "trio_act" "h" "3" "UPDATE p 0 (regs (lead_regs a b) 4100 zero)" "UPDATE h 8192 (MOD (lead_regs a b 1) 256)" "0" "lead_regs a b" "4100" "4104" "8" "10" "5" "8194" "MOD (lead_regs a b 8) 256" { arith } { rewrite [update_at] } { simp [trio_act_def] } { simp [trio_code_def] } { assumption } { arith } { have e9 "lead_regs a b 10 = 8194" { simp [lead_regs_def] }; have e5 "lead_regs a b 5 = 0" { simp [lead_regs_def] }; have w "WADD 8194 0 = 8194" { assumption }; rewrite [e9, e5, w] } { simp }
  rewrite [over_mach]
  obtain "?m. m = UPDATE (UPDATE h 8192 (MOD (lead_regs a b 1) 256)) 8194 (MOD (lead_regs a b 8) 256)" { exists "UPDATE (UPDATE h 8192 (MOD (lead_regs a b 1) 256)) 8194 (MOD (lead_regs a b 8) 256)"; simp }
  have me "m = UPDATE (UPDATE h 8192 (MOD (lead_regs a b 1) 256)) 8194 (MOD (lead_regs a b 8) 256)" { assumption }; have mb "UPDATE (UPDATE h 8192 (MOD (lead_regs a b 1) 256)) 8194 (MOD (lead_regs a b 8) 256) = m" { rewrite [me] }
  rewrite [mb]; clear mb
  apply ways_tell "trio_code" "trio_act" "h" "3" "UPDATE p 0 (regs (lead_regs a b) 4104 zero)" "m" "0" "lead_regs a b" "4104" "4108" "3" "8200" "7" { arith } { rewrite [update_at] } { simp [trio_act_def] } { simp [lead_regs_def] } { simp [lead_regs_def] } { assumption } { assumption } { assumption }
  rewrite [over_mach]
  apply ways_tell "trio_code" "trio_act" "h" "3" "UPDATE p 0 (regs (lead_regs a b) 4108 zero)" "\q. if cell 8 8200 q then store 8 (\x. 0) 8200 7 q else m q" "0" "lead_regs a b" "4108" "4112" "11" "8216" "7" { arith } { rewrite [update_at] } { simp [trio_act_def] } { simp [lead_regs_def] } { simp [lead_regs_def] } { assumption } { assumption } { assumption }
  rewrite [over_mach]
  have o1 "UPDATE p 0 (regs (lead_regs a b) 4112 zero) 1 = p 1" { apply update_off; arith }; have o2 "UPDATE p 0 (regs (lead_regs a b) 4112 zero) 2 = p 2" { apply update_off; arith }
  apply kids_way "h" "UPDATE p 0 (regs (lead_regs a b) 4112 zero)" "\q. if cell 8 8216 q then store 8 (\x. 0) 8216 7 q else (\q. if cell 8 8200 q then store 8 (\x. 0) 8200 7 q else m q) q" "a" "b" { rewrite [update_at] } { rewrite [o1]; assumption } { rewrite [o2]; assumption }
  { have e "load 8 (\q. if cell 8 8216 q then store 8 (\x. 0) 8216 7 q else (\q. if cell 8 8200 q then store 8 (\x. 0) 8200 7 q else m q) q) 8200 = load 8 (\q. if cell 8 8200 q then store 8 (\x. 0) 8200 7 q else m q) 8200" { apply word_put; right; arith }
    have e2 "load 8 (\q. if cell 8 8200 q then store 8 (\x. 0) 8200 7 q else m q) 8200 = 7" { apply ld_stored; assumption }; rewrite [e]; apply e2 }
  { apply ld_stored; assumption }
qed

theorem trio_ends: !a b h. ?Y N k. late trio_code trio_act h 3 (trio_start a b) no_notes 0 Y N k /\ trio_act (counter (core (Y 0))) = Rest
proof
  intro; obtain "?p. p = (\i. core (trio_start a b i))" { exists "\i. core (trio_start a b i)"; simp }
  have pe "p = (\i. core (trio_start a b i))" { assumption }
  have pa "!i. p i = (if i = 0 then regs (lead_regs a b) 4096 zero else regs (UPDATE (kid_regs i) 4 0) 4148 zero)" { intro; note s trio_free "a" "b" "i"; cases s; rewrite [pe]; assumption }
  have w "way trio_code trio_act h 3 p h" { apply trio_way "h" "p" "a" "b" { rewrite [pa]; simp } { rewrite [pa]; simp } { rewrite [pa]; simp } }
  unfold_at w [way_def]
  have g "good (trio_start a b) no_notes 0 h 3 p h"
  { unfold [good_def]; split
    { intro; split
      { unfold [calm_at_def, trio_start_def]; rewrite [owed_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { simp | { intro; arith } | arith } }
      { rewrite [pe] } }
    { ext; have l "last no_notes 0 x 0" { unfold [last_def]; split { left; simp } { intro; arith } }
      have n "newest no_notes h 0 x = (if 0 = 0 then h x else carries (no_notes 0) x)" { apply newest_is; assumption }; rewrite [n]; simp } }
  have ar "arrives trio_code trio_act h 3 (trio_start a b) no_notes 0" { have z "!X M n. good X M n h 3 p h ==> arrives trio_code trio_act h 3 X M n" { assumption }; apply z; assumption }
  unfold_at ar [arrives_def]; exists "Y"; exists "N"; exists "k"; split >> assumption
qed
