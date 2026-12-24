theorem duo_child: !j. child duo j <=> j = 1
proof intro; unfold [child_def, duo_def]; rewrite [parts_def]; split { intro; arith } { intro; arith } qed

theorem duo_is: !j. start_at duo j = 8200 /\ done_at duo j = 8208 /\ number duo j = 7 /\ part_entry duo j = at_place 0 7 0 4128 zero
proof intro; unfold [duo_def]; simp [start_at_def, done_at_def, number_def, part_entry_def] qed

theorem duo_sets: !j q. (part_reads duo j q <=> q = 8192) /\ (part_writes duo j q <=> q = 8193) /\ (all_reads duo q <=> q = 8192 \/ q = 8193) /\ (all_writes duo q <=> q = 8192 \/ q = 8193)
proof intro; unfold [duo_def, both_def]; simp [part_reads_def, part_writes_def, all_reads_def, all_writes_def] qed

theorem duo_words: word_ok duo
proof
  unfold [word_ok_def]; conjs
  { intro; note d duo_is "j"; cases d; rewrite [h2, h3, h4]; unfold [cell_ok_def, WORD_def]; conjs >> { { right; simp } | arith | simp } }
  { intro; note a duo_child "i"; note b duo_child "j"; unfold_at h1 [a]; unfold_at h2 [b]; note d duo_is "i"; note e duo_is "j"; cases d; cases e; conjs { intro; arith } { intro; arith } { arith } }
  { intro; unfold_at h1 [word_byte_def]; note d duo_is "j"; cases d; note s duo_sets "j" "q"; cases s
    have o "cell 8 (start_at duo j) q \/ cell 8 (done_at duo j) q" { assumption }
    have big "8200 <= q" { cases o { have c "cell 8 (start_at duo j) q" { assumption }; unfold_at c [cell_def]; arith } { have c "cell 8 (done_at duo j) q" { assumption }; unfold_at c [cell_def]; arith } }
    have r "all_reads duo q <=> q = 8192 \/ q = 8193" { assumption }; have w "all_writes duo q <=> q = 8192 \/ q = 8193" { assumption }
    rewrite [r, w]; split { intro; cases h11 >> arith } { intro; cases h11 >> arith } }
qed

theorem act_at: pair_act 4100 = Last 8 T 2 3 /\ pair_act 4104 = First 8 1 4 6 /\ pair_act 65536 = Rest /\ pair_act 4124 = First 8 1 4 3 /\ pair_act 4148 = Last 8 T 2 6
proof conjs >> simp [pair_act_def] qed

theorem code_at: pair_code 4108 = Sub 4 4 2 /\ pair_code 4112 = Ext (Cbr 1 1 4 18446744073709551608) /\ pair_code 4128 = Sub 4 4 2 /\ pair_code 4132 = Ext (Cbr 1 1 4 18446744073709551608) /\ pair_code 4120 = Ret /\ pair_code 4152 = Ret
proof conjs >> simp [pair_code_def] qed

theorem asks_at: !a x y p m s. pair_act p = First 8 1 4 s ==> asks_word pair_act (at_place a x y p m) s 4
proof intro; unfold [asks_word_def]; note k place_parts "a" "x" "y" "p" "m"; cases k; exists "1"; rewrite [h2]; split { assumption } { simp } qed

theorem tells_at: !a x y p m s b. pair_act p = Last 8 T 2 s ==> homes a x y s = b ==> tells_word pair_act (at_place a x y p m) b 7
proof
  intro; unfold [tells_word_def]; note k place_parts "a" "x" "y" "p" "m"; cases k; exists "2"; exists "s"; rewrite [h3, h5]; conjs { assumption } { assumption }
  { unfold [aget_def, alim_def, homes_def]; simp; unfold [WORD_def]; arith }
qed

define duo_poll (u:mach) = ?x. u = at_place 0 x 0 4124 zero;

define duo_left (u:mach) = ?x y. u = at_place 0 x y 65536 zero;

theorem duo_waits: child_code pair_code pair_act duo 1 duo_poll duo_left
proof
  note c code_at; note a act_at; note h hop; cases c; cases a; cases h
  unfold [child_code_def]; split
  { unfold [poll_stop_def]; intro; unfold_at h29 [duo_poll_def]; have e "u = at_place 0 x 0 4124 zero" { assumption }
    right; exists "4"; exists "3"; note d duo_is "1"; cases d; note k place_parts "0" "x" "0" "4124" "zero"; cases k
    have w28 "WADD 4124 4 = 4128" { assumption }
    have d1 "start_at duo 1 = 8200" { assumption }; have d3 "number duo 1 = 7" { assumption }; have d4 "part_entry duo 1 = at_place 0 7 0 4128 zero" { assumption }
    have bk "bank (at_place 0 x 0 4124 zero) = homes 0 x 0" { assumption }
    conjs
    { rewrite [e]; apply asks_at; assumption }
    { rewrite [e, bk, d1]; simp [homes_def] }
    { rewrite [e, d3, d4]; have g "gain (at_place 0 x 0 4124 zero) 4 7 = at_place 0 7 0 (WADD 4124 4) zero" { apply place_gain; unfold [WORD_def]; arith }; rewrite [g, w28] }
    { intro; have g "gain (at_place 0 x 0 4124 zero) 4 v = at_place 0 v 0 (WADD 4124 4) zero" { apply place_gain; assumption }
      have n7 "~(v = 7)" { have z "~(v = number duo 1)" { assumption }; unfold_at z [d3]; assumption }
      rewrite [e, g, w28]; unfold [heads_def]; exists "at_place 0 (WSUB v 7) 0 4124 zero"; split
      { have r "reaches pair_code nothing nothing (at_place 0 v 0 4128 zero) (at_place 0 (WSUB v 7) 0 (if v = 7 then 4136 else 4124) zero)" { apply poll_back "0" "0" "zero" "4128" "4132" "4124" "4136" >> assumption }
        simp_at r [n7]; assumption }
      { unfold [duo_poll_def]; exists "WSUB v 7"; simp } } }
  { unfold [alone_stop_def]; intro; unfold_at h29 [duo_left_def]; have e "u = at_place 0 x y 65536 zero" { assumption }
    left; note k place_parts "0" "x" "y" "65536" "zero"; cases k; have cn "counter (at_place 0 x y 65536 zero) = 65536" { assumption }; rewrite [e, cn]; assumption }
qed
