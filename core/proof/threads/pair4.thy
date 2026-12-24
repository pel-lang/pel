define rested = at_place 0 0 0 0 zero;

define duet p q = \i:num. if i = 0 then p else if i = 1 then q else rested;

theorem duet_at: !p q. duet p q 0 = p /\ duet p q 1 = q
proof intro; unfold [duet_def]; simp qed

theorem duet_first: !p q u. UPDATE (duet p q) 0 u = duet u q
proof intro; ext; unfold [UPDATE_def, duet_def]; by_cases "x = 0" { simp [h1] } { simp [h1] } qed

theorem duet_second: !p q u. UPDATE (duet p q) 1 u = duet p u
proof intro; ext; unfold [UPDATE_def, duet_def]; by_cases "x = 1" { simp [h1] } { simp [h1] } qed

theorem place_step: !a x y p m b z v q g. step (at_place a x y p g) pair_code anywhere anywhere = at_place b z v q g ==>
  shed (step (placed_on (at_place a x y p m) g) pair_code anywhere anywhere) = at_place b z v q zero
proof intro; rewrite [place_on, h1, place_shed] qed

theorem never_asks: !f s u. (!R W. step s f R W = u) ==> !q. ~asks_write f s q
proof intro; unfold_at h2 [asks_write_def]; have e1 "step s f anywhere (spare q) = u" { apply h1 }; have e2 "step s f anywhere anywhere = u" { apply h1 }; have e "step s f anywhere (spare q) = step s f anywhere anywhere" { rewrite [e1, e2] }; absurd qed

theorem apart_places: !a x y m g p q. ~(p = q) ==> ~(at_place a x y p m = at_place a x y q g)
proof
  intro; have z "counter (at_place a x y p m) = counter (at_place a x y q g)" { rewrite [h2] }
  note k1 place_parts "a" "x" "y" "p" "m"; note k2 place_parts "a" "x" "y" "q" "g"; cases k1; cases k2
  have c1 "counter (at_place a x y p m) = p" { assumption }; have c2 "counter (at_place a x y q g) = q" { assumption }; unfold_at z [c1, c2]; absurd
qed

theorem asks_first: !a x y q. asks_write pair_code (at_place a x y 4096 zero) q <=> q = 8192
proof
  intro; unfold [asks_write_def]
  have on "step (at_place a x y 4096 zero) pair_code anywhere anywhere = at_place a x y 4100 (UPDATE zero 8192 (MOD a 256))" { apply at_4096; rewrite [anywhere_all] }
  by_cases "q = 8192"
  { have e "q = 8192" { assumption }
    have off "step (at_place a x y 4096 zero) pair_code anywhere (spare q) = at_place a x y 4096 zero"
    { note h hop; cases h; unfold [at_place_def]; rewrite [step_def]
      have c "pair_code 4096 = Strb 1 9 5" { simp [pair_code_def] }
      have r9 "homes a x y 9 = 8192" { simp [homes_def] }; have r5 "homes a x y 5 = 0" { simp [homes_def] }; have w "WADD 8192 0 = 8192" { assumption }
      have s "spare 8192 8192 <=> F" { unfold [spare_def]; simp }
      rewrite [e, c, go_def, r9, r5, w]; simp [s] }
    have ne "~(at_place a x y 4096 zero = at_place a x y 4100 (UPDATE zero 8192 (MOD a 256)))" { apply apart_places; arith }
    rewrite [on, off]; split { intro; assumption } { intro; absurd } }
  { have e "~(q = 8192)" { assumption }
    have off "step (at_place a x y 4096 zero) pair_code anywhere (spare q) = at_place a x y 4100 (UPDATE zero 8192 (MOD a 256))" { apply at_4096; unfold [spare_def]; intro; have e2 "q = 8192" { arith }; absurd }
    rewrite [on, off]; simp [e] }
qed

theorem asks_second: !a x y q. asks_write pair_code (at_place a x y 4144 zero) q <=> q = 8193
proof
  intro; unfold [asks_write_def]
  have on "step (at_place a x y 4144 zero) pair_code anywhere anywhere = at_place a x y 4148 (UPDATE zero 8193 (MOD y 256))" { apply at_4144; rewrite [anywhere_all] }
  by_cases "q = 8193"
  { have e "q = 8193" { assumption }
    have off "step (at_place a x y 4144 zero) pair_code anywhere (spare q) = at_place a x y 4144 zero"
    { note h hop; cases h; unfold [at_place_def]; rewrite [step_def]
      have c "pair_code 4144 = Strb 0 9 7" { simp [pair_code_def] }
      have r9 "homes a x y 9 = 8192" { simp [homes_def] }; have r7 "homes a x y 7 = 1" { simp [homes_def] }; have w "WADD 8192 1 = 8193" { assumption }
      have s "spare 8193 8193 <=> F" { unfold [spare_def]; simp }
      rewrite [e, c, go_def, r9, r7, w]; simp [s] }
    have ne "~(at_place a x y 4144 zero = at_place a x y 4148 (UPDATE zero 8193 (MOD y 256)))" { apply apart_places; arith }
    rewrite [on, off]; split { intro; assumption } { intro; absurd } }
  { have e "~(q = 8193)" { assumption }
    have off "step (at_place a x y 4144 zero) pair_code anywhere (spare q) = at_place a x y 4148 (UPDATE zero 8193 (MOD y 256))" { apply at_4144; unfold [spare_def]; intro; have e2 "q = 8193" { arith }; absurd }
    rewrite [on, off]; simp [e] }
qed

theorem way_parent: !h a x y p m b z v q s. pair_act p = Quiet ==> (!q. ~asks_write pair_code (at_place a x y p zero) q) ==>
  step (at_place a x y p m) pair_code anywhere anywhere = at_place b z v q m ==>
  way pair_code pair_act h 2 (duet (at_place b z v q zero) s) m ==> way pair_code pair_act h 2 (duet (at_place a x y p zero) s) m
proof
  intro; note d duet_at "at_place a x y p zero" "s"; cases d; note k place_parts "a" "x" "y" "p" "zero"; cases k
  have d0 "duet (at_place a x y p zero) s 0 = at_place a x y p zero" { assumption }; have cn "counter (at_place a x y p zero) = p" { assumption }
  apply way_quiet "pair_code" "pair_act" "h" "2" "duet (at_place a x y p zero) s" "m" "0" "at_place b z v q zero" { arith } { rewrite [d0, cn]; assumption } { rewrite [d0]; assumption }
  { rewrite [d0]; apply place_step; assumption } { rewrite [duet_first]; assumption }
qed

theorem way_child: !h a x y p m b z v q s. pair_act p = Quiet ==> (!q. ~asks_write pair_code (at_place a x y p zero) q) ==>
  step (at_place a x y p m) pair_code anywhere anywhere = at_place b z v q m ==>
  way pair_code pair_act h 2 (duet s (at_place b z v q zero)) m ==> way pair_code pair_act h 2 (duet s (at_place a x y p zero)) m
proof
  intro; note d duet_at "s" "at_place a x y p zero"; cases d; note k place_parts "a" "x" "y" "p" "zero"; cases k
  have d0 "duet s (at_place a x y p zero) 1 = at_place a x y p zero" { assumption }; have cn "counter (at_place a x y p zero) = p" { assumption }
  apply way_quiet "pair_code" "pair_act" "h" "2" "duet s (at_place a x y p zero)" "m" "1" "at_place b z v q zero" { arith } { rewrite [d0, cn]; assumption } { rewrite [d0]; assumption }
  { rewrite [d0]; apply place_step; assumption } { rewrite [duet_second]; assumption }
qed

theorem ld_stored: !m P v. v < WORD ==> load 8 (\q. if cell 8 P q then store 8 (\x. 0) P v q else m q) P = v
proof intro; apply word_kept "P" "v" { unfold [puts_def]; intro; simp [h2] } { assumption } qed

theorem load_asks: !a x y q. ~asks_write pair_code (at_place a x y 4136 zero) q
proof
  intro; unfold_at h1 [asks_write_def]
  have e1 "step (at_place a x y 4136 zero) pair_code anywhere (spare q) = at_place a x (zero 8192) 4140 zero" { apply at_4136; rewrite [anywhere_all] }
  have e2 "step (at_place a x y 4136 zero) pair_code anywhere anywhere = at_place a x (zero 8192) 4140 zero" { apply at_4136; rewrite [anywhere_all] }
  have e "step (at_place a x y 4136 zero) pair_code anywhere (spare q) = step (at_place a x y 4136 zero) pair_code anywhere anywhere" { rewrite [e1, e2] }; absurd
qed

theorem load_asks2: !a x y q. ~asks_write pair_code (at_place a x y 4116 zero) q
proof
  intro; unfold_at h1 [asks_write_def]
  have e1 "step (at_place a x y 4116 zero) pair_code anywhere (spare q) = at_place a x (zero 8193) 4120 zero" { apply at_4116; rewrite [anywhere_all] }
  have e2 "step (at_place a x y 4116 zero) pair_code anywhere anywhere = at_place a x (zero 8193) 4120 zero" { apply at_4116; rewrite [anywhere_all] }
  have e "step (at_place a x y 4116 zero) pair_code anywhere (spare q) = step (at_place a x y 4116 zero) pair_code anywhere anywhere" { rewrite [e1, e2] }; absurd
qed

theorem two_sevens: !a x y. aget 1 (homes a x y) 2 = 7
proof intro; unfold [aget_def, alim_def, homes_def]; simp; unfold [WORD_def]; arith qed

theorem way_tell: !h p i a x y c q m s P. i < 2 ==> p i = at_place a x y c zero ==> pair_act c = Last 8 T 2 s ==> homes a x y s = P ==> cell_ok 8 P ==> WADD c 4 = q ==>
  way pair_code pair_act h 2 (UPDATE p i (at_place a x y q zero)) (\q. if cell 8 P q then store 8 (\x. 0) P 7 q else m q) ==> way pair_code pair_act h 2 p m
proof
  intro; note k place_parts "a" "x" "y" "c" "zero"; cases k
  have pe "p i = at_place a x y c zero" { assumption }; have ce "counter (at_place a x y c zero) = c" { assumption }; have be "bank (at_place a x y c zero) = homes a x y" { assumption }; have qe "WADD c 4 = q" { assumption }
  apply way_last "pair_code" "pair_act" "h" "2" "p" "m" "i" "2" "s" "P" "7" { assumption } { rewrite [pe, ce]; assumption } { rewrite [pe, be]; assumption } { assumption } { rewrite [pe, be]; apply two_sevens }
  rewrite [pe, place_pass, qe]; assumption
qed

theorem way_ask: !h p i a x y c q m s P. i < 2 ==> p i = at_place a x y c zero ==> pair_act c = First 8 1 4 s ==> homes a x y s = P ==> cell_ok 8 P ==> WADD c 4 = q ==>
  load 8 m P = 7 ==> way pair_code pair_act h 2 (UPDATE p i (at_place a 7 y q zero)) m ==> way pair_code pair_act h 2 p m
proof
  intro; note k place_parts "a" "x" "y" "c" "zero"; cases k
  have pe "p i = at_place a x y c zero" { assumption }; have ce "counter (at_place a x y c zero) = c" { assumption }; have be "bank (at_place a x y c zero) = homes a x y" { assumption }; have qe "WADD c 4 = q" { assumption }; have hs "homes a x y s = P" { assumption }
  have g "gain (at_place a x y c zero) 4 7 = at_place a 7 y (WADD c 4) zero" { apply place_gain; unfold [WORD_def]; arith }
  apply way_first "pair_code" "pair_act" "h" "2" "p" "m" "i" "4" "s" "7" { assumption } { rewrite [pe, ce]; assumption } { rewrite [pe, be, hs]; assumption } { rewrite [pe, be, hs]; assumption }
  rewrite [pe, g, qe]; assumption
qed

theorem way_back: !h p i a y c d r m. i < 2 ==> p i = at_place a 7 y c zero ==> pair_act c = Quiet ==> pair_act d = Quiet ==> pair_code c = Sub 4 4 2 ==> WADD c 4 = d ==>
  pair_code d = Ext (Cbr 1 1 4 18446744073709551608) ==> WADD d 4 = r ==>
  way pair_code pair_act h 2 (UPDATE p i (at_place a 0 y r zero)) m ==> way pair_code pair_act h 2 p m
proof
  intro; note k place_parts "a" "7" "y" "c" "zero"; cases k; note k2 place_parts "a" "0" "y" "d" "zero"; cases k2
  have pe "p i = at_place a 7 y c zero" { assumption }; have ce "counter (at_place a 7 y c zero) = c" { assumption }; have de "counter (at_place a 0 y d zero) = d" { assumption }; have re "WADD d 4 = r" { assumption }
  have w7 "WSUB 7 7 = 0" { note l lost "7"; have l2 "(WSUB 7 7 = 0 <=> 7 = 7) /\ WSUB 7 7 < WORD" { apply l; unfold [WORD_def]; arith }; cases l2; have z "WSUB 7 7 = 0 <=> 7 = 7" { assumption }; rewrite [z] }
  have s1 "!g R W. step (at_place a 7 y c g) pair_code R W = at_place a 0 y d g" { intro; have z "step (at_place a 7 y c g) pair_code R W = at_place a (WSUB 7 7) y d g" { apply at_sub >> assumption }; rewrite [z, w7] }
  have s2 "!g R W. step (at_place a 0 y d g) pair_code R W = at_place a 0 y r g" { intro; have z "step (at_place a 0 y d g) pair_code R W = at_place a 0 y (if 0 = 0 then r else WADD d 18446744073709551608) g" { apply at_back { assumption } { assumption } { simp } { unfold [WORD_def]; arith } }; rewrite [z]; simp }
  apply way_quiet "pair_code" "pair_act" "h" "2" "p" "m" "i" "at_place a 0 y d zero" { assumption } { rewrite [pe, ce]; assumption } { rewrite [pe]; apply never_asks "pair_code" "at_place a 7 y c zero" "at_place a 0 y d zero"; intro; apply s1 }
  { rewrite [pe, place_on, s1, place_shed] }
  apply way_quiet "pair_code" "pair_act" "h" "2" "UPDATE p i (at_place a 0 y d zero)" "m" "i" "at_place a 0 y r zero" { assumption } { rewrite [update_at, de]; assumption } { rewrite [update_at]; apply never_asks "pair_code" "at_place a 0 y d zero" "at_place a 0 y r zero"; intro; apply s2 }
  { rewrite [update_at, place_on, s2, place_shed] }
  have tw "UPDATE (UPDATE p i (at_place a 0 y d zero)) i (at_place a 0 y r zero) = UPDATE p i (at_place a 0 y r zero)" { ext; unfold [UPDATE_def]; by_cases "x = i" { simp [h16] } { simp [h16] } }
  rewrite [tw]; assumption
qed

theorem way_third: !a h m. a < 256 ==> m 8193 = result a ==> load 8 m 8208 = 7 ==> way pair_code pair_act h 2 (duet (at_place a 0 0 4104 zero) (at_place 0 0 (WADD a 1) 4152 zero)) m
proof
  intro; note hp hop; cases hp; note ac act_at; cases ac; note co code_at; cases co
  have sm "MOD (WADD a 1) 256 = result a /\ MOD a 256 = a" { apply small_sum; assumption }; cases sm; have ma "MOD a 256 = a" { assumption }
  have any "!q. anywhere q" { intro; rewrite [anywhere_all] }
  have seven "7 < WORD" { unfold [WORD_def]; arith }
  have low "WSUB 7 7 = 0 /\ WSUB 7 7 < WORD" { note l lost "7"; have l2 "(WSUB 7 7 = 0 <=> 7 = 7) /\ WSUB 7 7 < WORD" { apply l; assumption }; cases l2; have z "WSUB 7 7 = 0 <=> 7 = 7" { assumption }; split { rewrite [z] } { assumption } }
  cases low; have w7 "WSUB 7 7 = 0" { assumption }
  have k8 "cell_ok 8 8200" { note k duo_words; unfold_at k [word_ok_def]; note d duo_is "1"; cases d; have d1 "start_at duo 1 = 8200" { assumption }; have g "!j. child duo j ==> cell_ok 8 (start_at duo j) /\ cell_ok 8 (done_at duo j) /\ number duo j < WORD" { assumption }
    have r "cell_ok 8 (start_at duo 1) /\ cell_ok 8 (done_at duo 1) /\ number duo 1 < WORD" { apply g; rewrite [duo_child] }; cases r; have z "cell_ok 8 (start_at duo 1)" { assumption }; unfold_at z [d1]; assumption }
  have k9 "cell_ok 8 8208" { note k duo_words; unfold_at k [word_ok_def]; note d duo_is "1"; cases d; have d1 "done_at duo 1 = 8208" { assumption }; have g "!j. child duo j ==> cell_ok 8 (start_at duo j) /\ cell_ok 8 (done_at duo j) /\ number duo j < WORD" { assumption }
    have r "cell_ok 8 (start_at duo 1) /\ cell_ok 8 (done_at duo 1) /\ number duo 1 < WORD" { apply g; rewrite [duo_child] }; cases r; have z "cell_ok 8 (done_at duo 1)" { assumption }; unfold_at z [d1]; assumption }
  have mr "m 8193 = result a" { assumption }
  note d7 duet_at "at_place a 0 0 4104 zero" "at_place 0 0 (WADD a 1) 4152 zero"; cases d7
  apply way_ask "h" "duet (at_place a 0 0 4104 zero) (at_place 0 0 (WADD a 1) 4152 zero)" "0" "a" "0" "0" "4104" "4108" "m" "6" "8208" { arith } { assumption } { assumption } { simp [homes_def] } { assumption } { assumption } { assumption }
  rewrite [duet_first]
  note d8 duet_at "at_place a 7 0 4108 zero" "at_place 0 0 (WADD a 1) 4152 zero"; cases d8
  apply way_back "h" "duet (at_place a 7 0 4108 zero) (at_place 0 0 (WADD a 1) 4152 zero)" "0" "a" "0" "4108" "4112" "4116" "m" { arith } { assumption } { simp [pair_act_def] } { simp [pair_act_def] } { assumption } { assumption } { assumption } { assumption }
  rewrite [duet_first]
  apply way_parent "h" "a" "0" "0" "4116" "m" "a" "0" "result a" "4120" "at_place 0 0 (WADD a 1) 4152 zero" { simp [pair_act_def] } { apply load_asks2 }
  { have s "step (at_place a 0 0 4116 m) pair_code anywhere anywhere = at_place a 0 (m 8193) 4120 m" { apply at_4116; apply any }; rewrite [s]; rewrite [mr] }
  apply way_parent "h" "a" "0" "result a" "4120" "m" "a" "0" "result a" "65536" "at_place 0 0 (WADD a 1) 4152 zero" { simp [pair_act_def] } { apply never_asks "pair_code" "at_place a 0 (result a) 4120 zero" "at_place a 0 (result a) 65536 zero"; intro; apply at_ret; simp [pair_code_def] }
  { apply at_ret; simp [pair_code_def] }
  note d9 duet_at "at_place a 0 (result a) 65536 zero" "at_place 0 0 (WADD a 1) 4152 zero"; cases d9
  have e9 "duet (at_place a 0 (result a) 65536 zero) (at_place 0 0 (WADD a 1) 4152 zero) 0 = at_place a 0 (result a) 65536 zero" { assumption }
  note p9 place_parts "a" "0" "result a" "65536" "zero"; cases p9; have c9 "counter (at_place a 0 (result a) 65536 zero) = 65536" { assumption }
  apply way_rest { arith } { rewrite [e9, c9]; simp [pair_act_def] }
qed

theorem way_second: !a h m. a < 256 ==> m 8192 = a ==> load 8 m 8200 = 7 ==> way pair_code pair_act h 2 (duet (at_place a 0 0 4104 zero) (at_place 0 0 0 4124 zero)) m
proof
  intro; note hp hop; cases hp; note ac act_at; cases ac; note co code_at; cases co
  have sm "MOD (WADD a 1) 256 = result a /\ MOD a 256 = a" { apply small_sum; assumption }; cases sm; have ma "MOD a 256 = a" { assumption }
  have any "!q. anywhere q" { intro; rewrite [anywhere_all] }
  have seven "7 < WORD" { unfold [WORD_def]; arith }
  have low "WSUB 7 7 = 0 /\ WSUB 7 7 < WORD" { note l lost "7"; have l2 "(WSUB 7 7 = 0 <=> 7 = 7) /\ WSUB 7 7 < WORD" { apply l; assumption }; cases l2; have z "WSUB 7 7 = 0 <=> 7 = 7" { assumption }; split { rewrite [z] } { assumption } }
  cases low; have w7 "WSUB 7 7 = 0" { assumption }
  have k8 "cell_ok 8 8200" { note k duo_words; unfold_at k [word_ok_def]; note d duo_is "1"; cases d; have d1 "start_at duo 1 = 8200" { assumption }; have g "!j. child duo j ==> cell_ok 8 (start_at duo j) /\ cell_ok 8 (done_at duo j) /\ number duo j < WORD" { assumption }
    have r "cell_ok 8 (start_at duo 1) /\ cell_ok 8 (done_at duo 1) /\ number duo 1 < WORD" { apply g; rewrite [duo_child] }; cases r; have z "cell_ok 8 (start_at duo 1)" { assumption }; unfold_at z [d1]; assumption }
  have k9 "cell_ok 8 8208" { note k duo_words; unfold_at k [word_ok_def]; note d duo_is "1"; cases d; have d1 "done_at duo 1 = 8208" { assumption }; have g "!j. child duo j ==> cell_ok 8 (start_at duo j) /\ cell_ok 8 (done_at duo j) /\ number duo j < WORD" { assumption }
    have r "cell_ok 8 (start_at duo 1) /\ cell_ok 8 (done_at duo 1) /\ number duo 1 < WORD" { apply g; rewrite [duo_child] }; cases r; have z "cell_ok 8 (done_at duo 1)" { assumption }; unfold_at z [d1]; assumption }
  have mr "m 8192 = a" { assumption }
  note d3 duet_at "at_place a 0 0 4104 zero" "at_place 0 0 0 4124 zero"; cases d3
  apply way_ask "h" "duet (at_place a 0 0 4104 zero) (at_place 0 0 0 4124 zero)" "1" "0" "0" "0" "4124" "4128" "m" "3" "8200" { arith } { assumption } { assumption } { simp [homes_def] } { assumption } { assumption } { assumption }
  rewrite [duet_second]
  note d4 duet_at "at_place a 0 0 4104 zero" "at_place 0 7 0 4128 zero"; cases d4
  apply way_back "h" "duet (at_place a 0 0 4104 zero) (at_place 0 7 0 4128 zero)" "1" "0" "0" "4128" "4132" "4136" "m" { arith } { assumption } { simp [pair_act_def] } { simp [pair_act_def] } { assumption } { assumption } { assumption } { assumption }
  rewrite [duet_second]
  apply way_child "h" "0" "0" "0" "4136" "m" "0" "0" "a" "4140" "at_place a 0 0 4104 zero" { simp [pair_act_def] } { apply load_asks }
  { have s "step (at_place 0 0 0 4136 m) pair_code anywhere anywhere = at_place 0 0 (m 8192) 4140 m" { apply at_4136; apply any }; rewrite [s]; rewrite [mr] }
  apply way_child "h" "0" "0" "a" "4140" "m" "0" "0" "WADD a 1" "4144" "at_place a 0 0 4104 zero" { simp [pair_act_def] } { apply never_asks "pair_code" "at_place 0 0 a 4140 zero" "at_place 0 0 (WADD a 1) 4144 zero"; intro; apply at_4140 } { apply at_4140 }
  note d5 duet_at "at_place a 0 0 4104 zero" "at_place 0 0 (WADD a 1) 4144 zero"; cases d5
  have e5 "duet (at_place a 0 0 4104 zero) (at_place 0 0 (WADD a 1) 4144 zero) 1 = at_place 0 0 (WADD a 1) 4144 zero" { assumption }
  note p5 place_parts "0" "0" "WADD a 1" "4144" "zero"; cases p5; have c5 "counter (at_place 0 0 (WADD a 1) 4144 zero) = 4144" { assumption }
  have rs "MOD (WADD a 1) 256 = result a" { assumption }
  apply way_store "pair_code" "pair_act" "h" "2" "duet (at_place a 0 0 4104 zero) (at_place 0 0 (WADD a 1) 4144 zero)" "m" "1" "8193" "result a" "at_place 0 0 (WADD a 1) 4148 zero"
  { arith } { rewrite [e5, c5]; simp [pair_act_def] } { intro; rewrite [e5]; apply asks_second }
  { intro; rewrite [e5, place_on]; have s "step (at_place 0 0 (WADD a 1) 4144 g) pair_code anywhere anywhere = at_place 0 0 (WADD a 1) 4148 (UPDATE g 8193 (MOD (WADD a 1) 256))" { apply at_4144; apply any }
    note k place_parts "0" "0" "WADD a 1" "4148" "UPDATE g 8193 (MOD (WADD a 1) 256)"; cases k; have mm "memory (at_place 0 0 (WADD a 1) 4148 (UPDATE g 8193 (MOD (WADD a 1) 256))) = UPDATE g 8193 (MOD (WADD a 1) 256)" { assumption }; rewrite [s]; rewrite [mm]; rewrite [update_at]; assumption }
  { intro; rewrite [e5, place_on]; have s "step (at_place 0 0 (WADD a 1) 4144 g) pair_code anywhere anywhere = at_place 0 0 (WADD a 1) 4148 (UPDATE g 8193 (MOD (WADD a 1) 256))" { apply at_4144; apply any }; rewrite [s, place_shed] }
  rewrite [duet_second]
  note d6 duet_at "at_place a 0 0 4104 zero" "at_place 0 0 (WADD a 1) 4148 zero"; cases d6
  apply way_tell "h" "duet (at_place a 0 0 4104 zero) (at_place 0 0 (WADD a 1) 4148 zero)" "1" "0" "0" "WADD a 1" "4148" "4152" "UPDATE m 8193 (result a)" "6" "8208" { arith } { assumption } { assumption } { simp [homes_def] } { assumption } { assumption }
  rewrite [duet_second]
  apply way_third { assumption } { unfold [cell_def, UPDATE_def]; simp } { apply ld_stored; assumption }
qed

theorem pair_way: !a h. a < 256 ==> way pair_code pair_act h 2 (duet (at_place a 0 0 4096 zero) (at_place 0 0 0 4124 zero)) h
proof
  intro; note hp hop; cases hp; note ac act_at; cases ac; note co code_at; cases co
  have sm "MOD (WADD a 1) 256 = result a /\ MOD a 256 = a" { apply small_sum; assumption }; cases sm; have ma "MOD a 256 = a" { assumption }
  have any "!q. anywhere q" { intro; rewrite [anywhere_all] }
  have seven "7 < WORD" { unfold [WORD_def]; arith }
  have low "WSUB 7 7 = 0 /\ WSUB 7 7 < WORD" { note l lost "7"; have l2 "(WSUB 7 7 = 0 <=> 7 = 7) /\ WSUB 7 7 < WORD" { apply l; assumption }; cases l2; have z "WSUB 7 7 = 0 <=> 7 = 7" { assumption }; split { rewrite [z] } { assumption } }
  cases low; have w7 "WSUB 7 7 = 0" { assumption }
  have k8 "cell_ok 8 8200" { note k duo_words; unfold_at k [word_ok_def]; note d duo_is "1"; cases d; have d1 "start_at duo 1 = 8200" { assumption }; have g "!j. child duo j ==> cell_ok 8 (start_at duo j) /\ cell_ok 8 (done_at duo j) /\ number duo j < WORD" { assumption }
    have r "cell_ok 8 (start_at duo 1) /\ cell_ok 8 (done_at duo 1) /\ number duo 1 < WORD" { apply g; rewrite [duo_child] }; cases r; have z "cell_ok 8 (start_at duo 1)" { assumption }; unfold_at z [d1]; assumption }
  have k9 "cell_ok 8 8208" { note k duo_words; unfold_at k [word_ok_def]; note d duo_is "1"; cases d; have d1 "done_at duo 1 = 8208" { assumption }; have g "!j. child duo j ==> cell_ok 8 (start_at duo j) /\ cell_ok 8 (done_at duo j) /\ number duo j < WORD" { assumption }
    have r "cell_ok 8 (start_at duo 1) /\ cell_ok 8 (done_at duo 1) /\ number duo 1 < WORD" { apply g; rewrite [duo_child] }; cases r; have z "cell_ok 8 (done_at duo 1)" { assumption }; unfold_at z [d1]; assumption }
  note d1 duet_at "at_place a 0 0 4096 zero" "at_place 0 0 0 4124 zero"; cases d1
  have e1 "duet (at_place a 0 0 4096 zero) (at_place 0 0 0 4124 zero) 0 = at_place a 0 0 4096 zero" { assumption }
  note p1 place_parts "a" "0" "0" "4096" "zero"; cases p1; have c1 "counter (at_place a 0 0 4096 zero) = 4096" { assumption }
  apply way_store "pair_code" "pair_act" "h" "2" "duet (at_place a 0 0 4096 zero) (at_place 0 0 0 4124 zero)" "h" "0" "8192" "a" "at_place a 0 0 4100 zero"
  { arith } { rewrite [e1, c1]; simp [pair_act_def] } { intro; rewrite [e1]; apply asks_first }
  { intro; rewrite [e1, place_on]; have s "step (at_place a 0 0 4096 g) pair_code anywhere anywhere = at_place a 0 0 4100 (UPDATE g 8192 (MOD a 256))" { apply at_4096; apply any }
    note k place_parts "a" "0" "0" "4100" "UPDATE g 8192 (MOD a 256)"; cases k; have mm "memory (at_place a 0 0 4100 (UPDATE g 8192 (MOD a 256))) = UPDATE g 8192 (MOD a 256)" { assumption }; rewrite [s]; rewrite [mm]; rewrite [update_at]; assumption }
  { intro; rewrite [e1, place_on]; have s "step (at_place a 0 0 4096 g) pair_code anywhere anywhere = at_place a 0 0 4100 (UPDATE g 8192 (MOD a 256))" { apply at_4096; apply any }; rewrite [s, place_shed] }
  rewrite [duet_first]
  note d2 duet_at "at_place a 0 0 4100 zero" "at_place 0 0 0 4124 zero"; cases d2
  apply way_tell "h" "duet (at_place a 0 0 4100 zero) (at_place 0 0 0 4124 zero)" "0" "a" "0" "0" "4100" "4104" "UPDATE h 8192 a" "3" "8200" { arith } { assumption } { assumption } { simp [homes_def] } { assumption } { assumption }
  rewrite [duet_first]
  apply way_second { assumption } { unfold [cell_def, UPDATE_def]; simp } { apply ld_stored; assumption }
qed

theorem pair_ends: !a h. a < 256 ==> ?Y N k. late pair_code pair_act h 2 (pair_start a) no_notes 0 Y N k /\ pair_act (counter (core (Y 0))) = Rest
proof
  intro; have w "way pair_code pair_act h 2 (duet (at_place a 0 0 4096 zero) (at_place 0 0 0 4124 zero)) h" { apply pair_way; assumption }
  unfold_at w [way_def]
  have g "good (pair_start a) no_notes 0 h 2 (duet (at_place a 0 0 4096 zero) (at_place 0 0 0 4124 zero)) h"
  { unfold [good_def]; split
    { intro; split
      { unfold [calm_at_def, pair_start_def]; rewrite [owed_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { simp | { intro; arith } | arith } }
      { note s start_is_free "a" "i"; cases s; have c0 "core (pair_start a i) = (if i = 0 then at_place a 0 0 4096 zero else at_place 0 0 0 4124 zero)" { assumption }
        rewrite [c0]; unfold [duet_def]; by_cases "i = 0" { simp [h7] } { have one "i = 1" { arith }; simp [one] } } }
    { ext; have l "last no_notes 0 x 0" { unfold [last_def]; split { left; simp } { intro; arith } }
      have n "newest no_notes h 0 x = (if 0 = 0 then h x else carries (no_notes 0) x)" { apply newest_is; assumption }; rewrite [n]; simp } }
  have ar "arrives pair_code pair_act h 2 (pair_start a) no_notes 0" { have z "!X M n. good X M n h 2 (duet (at_place a 0 0 4096 zero) (at_place 0 0 0 4124 zero)) h ==> arrives pair_code pair_act h 2 X M n" { assumption }; apply z; assumption }
  unfold_at ar [arrives_def]; exists "Y"; exists "N"; exists "k"; split >> assumption
qed
