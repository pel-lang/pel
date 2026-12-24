theorem word_put: !m P v w. P + 8 <= w \/ w + 8 <= P ==> load 8 (\q. if cell 8 P q then store 8 (\x. 0) P v q else m q) w = load 8 m w
proof
  intro; apply load_same; intro; have no "~cell 8 P j" { unfold [cell_def]; intro; cases h1 >> arith }; simp [no]
qed

theorem byte_put: !m P v w. P < w ==> load 8 (UPDATE m P v) w = load 8 m w
proof intro; apply load_same; intro; apply update_off; arith qed

define a_word w = (w = 8200 \/ w = 8208 \/ w = 8216 \/ w = 8224);

define keeps_words m g d = !w. a_word w ==> ~(w = d) ==> load 8 g w = load 8 m w;

theorem word_fits: !w. a_word w ==> cell_ok 8 w /\ 8193 < w /\ 8195 < w
proof intro; unfold_at h1 [a_word_def]; cases h1 >> { rewrite [h1]; unfold [cell_ok_def, WORD_def]; simp } qed

theorem word_apart: !w d. a_word w ==> a_word d ==> ~(w = d) ==> d + 8 <= w \/ w + 8 <= d
proof
  intro; unfold_at h1 [a_word_def]; unfold_at h2 [a_word_def]
  have a "w = 8200 \/ w = 8208 \/ w = 8216 \/ w = 8224" { assumption }; have b "d = 8200 \/ d = 8208 \/ d = 8216 \/ d = 8224" { assumption }
  cases a >> cases b >> { { left; arith } | { right; arith } | { have e "w = d" { arith }; absurd } }
qed

theorem child_way: !h c p m i j. i < c ==> p i = regs (UPDATE (kid_regs j) 4 0) 4148 zero ==> load 8 m (start_word j) = 7 ==>
  a_word (start_word j) ==> a_word (done_word j) ==> base j + 1 < 8200 ==>
  (!r g. load 8 g (done_word j) = 7 ==> keeps_words m g (done_word j) ==> way trio_code trio_act h c (UPDATE p i (regs r 4176 zero)) g) ==>
  way trio_code trio_act h c p m
proof
  intro; note h0 hops; cases h0; note k0 kid_parts "j" "0"; cases k0; note bh base_hops "j"; cases bh
  have i1 "i < c" { assumption }; have seven "7 < WORD" { unfold [WORD_def]; arith }
  have ws "cell_ok 8 (start_word j) /\ 8193 < start_word j /\ 8195 < start_word j" { apply word_fits; assumption }; cases ws
  have wd "cell_ok 8 (done_word j) /\ 8193 < done_word j /\ 8195 < done_word j" { apply word_fits; assumption }; cases wd
  have z4 "UPDATE (UPDATE (kid_regs j) 4 0) 4 0 = UPDATE (kid_regs j) 4 0" { rewrite [over_again] }
  apply ways_ask "trio_code" "trio_act" "h" "c" "p" "m" "i" "UPDATE (kid_regs j) 4 0" "4148" "4152" "4156" "4160" "3" "start_word j" "7" { assumption } { assumption } { simp [trio_act_def] } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { simp [trio_act_def] } { simp [trio_code_def] } { assumption } { simp [trio_act_def] } { simp [trio_code_def] } { assumption }
  rewrite [z4]
  apply ways_load "trio_code" "trio_act" "h" "c" "UPDATE p i (regs (UPDATE (kid_regs j) 4 0) 4160 zero)" "m" "i" "UPDATE (kid_regs j) 4 0" "4160" "4164" "0" "9" "5" "base j" "m (base j)" { assumption } { rewrite [update_at] } { simp [trio_act_def] } { simp [trio_code_def] } { assumption }
  { have e9 "UPDATE (kid_regs j) 4 0 9 = base j" { assumption }; have e5 "UPDATE (kid_regs j) 4 0 5 = 0" { assumption }; have w "WADD (base j) 0 = base j" { assumption }; rewrite [e9, e5, w] } { simp }
  rewrite [over_mach]
  obtain "?r1. r1 = UPDATE (UPDATE (kid_regs j) 4 0) 0 (m (base j))" { exists "UPDATE (UPDATE (kid_regs j) 4 0) 0 (m (base j))"; simp }
  have re "r1 = UPDATE (UPDATE (kid_regs j) 4 0) 0 (m (base j))" { assumption }; have rb "UPDATE (UPDATE (kid_regs j) 4 0) 0 (m (base j)) = r1" { rewrite [re] }
  rewrite [rb]; clear rb
  obtain "?r2. r2 = UPDATE r1 0 (WADD (r1 0) 1)" { exists "UPDATE r1 0 (WADD (r1 0) 1)"; simp }
  have se "r2 = UPDATE r1 0 (WADD (r1 0) 1)" { assumption }
  have q2 "r2 2 = 7 /\ r2 6 = done_word j /\ r2 7 = 1 /\ r2 9 = base j" { rewrite [se, re]; unfold [UPDATE_def, kid_regs_def]; simp }; cases q2
  apply ways_quiet "trio_code" "trio_act" "h" "c" "UPDATE p i (regs r1 4164 zero)" "m" "i" "r1" "4164" "r2" "4168" { assumption } { rewrite [update_at] } { simp [trio_act_def] }
  { intro; rewrite [se]; apply run_addi { simp [trio_code_def] } { assumption } }
  rewrite [over_mach]
  apply ways_store "trio_code" "trio_act" "h" "c" "UPDATE p i (regs r2 4168 zero)" "m" "i" "r2" "4168" "4172" "0" "9" "7" "base j + 1" "MOD (r2 0) 256" { assumption } { rewrite [update_at] } { simp [trio_act_def] } { simp [trio_code_def] } { assumption } { simp }
  { have e9 "r2 9 = base j" { assumption }; have e7 "r2 7 = 1" { assumption }; have w "WADD (base j) 1 = base j + 1" { assumption }; rewrite [e9, e7, w] } { simp }
  rewrite [over_mach]
  apply ways_tell "trio_code" "trio_act" "h" "c" "UPDATE p i (regs r2 4172 zero)" "UPDATE m (base j + 1) (MOD (r2 0) 256)" "i" "r2" "4172" "4176" "6" "done_word j" "7" { assumption } { rewrite [update_at] } { simp [trio_act_def] } { assumption } { assumption } { assumption } { assumption } { assumption }
  rewrite [over_mach]
  have next "!r g. load 8 g (done_word j) = 7 ==> keeps_words m g (done_word j) ==> way trio_code trio_act h c (UPDATE p i (regs r 4176 zero)) g" { assumption }
  apply next { apply ld_stored; assumption }
  { unfold [keeps_words_def]; intro
    have ap "done_word j + 8 <= w \/ w + 8 <= done_word j" { apply word_apart >> assumption }
    have e1 "load 8 (\q. if cell 8 (done_word j) q then store 8 (\x. 0) (done_word j) 7 q else UPDATE m (base j + 1) (MOD (r2 0) 256) q) w = load 8 (UPDATE m (base j + 1) (MOD (r2 0) 256)) w" { apply word_put; assumption }
    have aw "a_word w" { assumption }; have big "8200 <= w" { unfold_at aw [a_word_def]; have o "w = 8200 \/ w = 8208 \/ w = 8216 \/ w = 8224" { assumption }; cases o >> arith }
    have e2 "load 8 (UPDATE m (base j + 1) (MOD (r2 0) 256)) w = load 8 m w" { apply byte_put; arith }
    rewrite [e1, e2] }
qed
