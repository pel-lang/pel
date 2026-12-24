theorem round_all: !t a h n p m i x y. i + t + 1 = n ==> n < WORD ==> p 0 = regs (rg a n i x y) 4100 zero ==> (!k. i < k ==> k <= n ==> p k = regs (rg 0 0 k 0 0) 4140 zero) ==> way loop_code loop_act h (n + 1) p m
proof
  apply num_induct
  { intro; apply round_way "a" "h" "n" "0" "p" "m" "i" "x" "y" { assumption } { assumption } { assumption } { assumption } { intro; arith } }
  { intro; have ih "!a h n' p m i x y. i + n + 1 = n' ==> n' < WORD ==> p 0 = regs (rg a n' i x y) 4100 zero ==> (!k. i < k ==> k <= n' ==> p k = regs (rg 0 0 k 0 0) 4140 zero) ==> way loop_code loop_act h (n' + 1) p m" { assumption }
    apply round_way "a" "h" "n'" "SUC n" "p" "m" "i" "x" "y" { assumption } { assumption } { assumption } { assumption }
    { intro; apply ih "a" "h" "n'" "p'" "m" "i + 1" "x'" "y'" { arith } { assumption } { assumption } { assumption } } }
qed

theorem loop_way: !a h n p. 0 < n ==> n < WORD ==> p 0 = regs (rg a n 0 0 0) 4096 zero ==> (!k. 0 < k ==> k <= n ==> p k = regs (rg 0 0 k 0 0) 4140 zero) ==> way loop_code loop_act h (n + 1) p h
proof
  intro; note h0 loop_hops; cases h0; have w0 "WADD 8192 0 = 8192" { assumption }; note k rg_at "a" "n" "0" "0" "0"; cases k; have r9 "rg a n 0 0 0 9 = 8192" { assumption }; have r5 "rg a n 0 0 0 5 = 0" { assumption }
  have wt "!k. 0 < k ==> k <= n ==> p k = regs (rg 0 0 k 0 0) 4140 zero" { assumption }
  apply ways_store "loop_code" "loop_act" "h" "n + 1" "p" "h" "0" "rg a n 0 0 0" "4096" "4100" "1" "9" "5" "8192" "MOD (rg a n 0 0 0 1) 256" { arith } { assumption } { simp [loop_act_def] } { simp [loop_code_def] } { assumption } { arith } { rewrite [r9, r5, w0] } { simp }
  obtain "?t. 0 + t + 1 = n" { exists "DIFF n 1"; note dd diff_spec "n" "1"; have de "n = 1 + DIFF n 1" { apply dd; arith }; arith }
  apply round_all "t" "a" "h" "n" "UPDATE p 0 (regs (rg a n 0 0 0) 4100 zero)" "UPDATE h 8192 (MOD (rg a n 0 0 0 1) 256)" "0" "0" "0" { assumption } { assumption } { rewrite [update_at] }
  { intro; have o "UPDATE p 0 (regs (rg a n 0 0 0) 4100 zero) k = p k" { apply update_off; arith }; rewrite [o]; apply wt >> assumption }
qed

theorem loop_rest: !p. loop_act p = Rest ==> p = 65536
proof
  intro; unfold_at h1 [loop_act_def]
  by_cases "p = 4104" { simp_at h1 [h2]; absurd }
  by_cases "p = 4108" { simp_at h1 [h3]; absurd }
  by_cases "p = 4140" { simp_at h1 [h4]; absurd }
  by_cases "p = 4164" { simp_at h1 [h5]; absurd }
  by_cases "p = 65536" { assumption }
  simp_at h1 [h2, h3, h4, h5, h6]; absurd
qed

theorem loop_ends: !a n h. 0 < n ==> n < WORD ==> ?Y N k. late loop_code loop_act h (n + 1) (loop_start a n) no_notes 0 Y N k /\ counter (core (Y 0)) = 65536
proof
  intro; obtain "?p. p = (\i. core (loop_start a n i))" { exists "\i. core (loop_start a n i)"; simp }
  have pe "p = (\i. core (loop_start a n i))" { assumption }
  have pa "!i. p i = (if i = 0 then regs (rg a n 0 0 0) 4096 zero else regs (rg 0 0 i 0 0) 4140 zero)" { intro; note s loop_free "a" "n" "i"; cases s; rewrite [pe]; assumption }
  have w "way loop_code loop_act h (n + 1) p h" { apply loop_way "a" "h" "n" "p" { assumption } { assumption } { rewrite [pa]; simp } { intro; have nz "~(k = 0)" { arith }; rewrite [pa]; simp [nz] } }
  unfold_at w [way_def]
  have g "good (loop_start a n) no_notes 0 h (n + 1) p h"
  { unfold [good_def]; split
    { intro; split
      { unfold [calm_at_def, loop_start_def]; rewrite [owed_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { simp | { intro; arith } | arith } }
      { rewrite [pe] } }
    { ext; have l "last no_notes 0 x 0" { unfold [last_def]; split { left; simp } { intro; arith } }
      have nn "newest no_notes h 0 x = (if 0 = 0 then h x else carries (no_notes 0) x)" { apply newest_is; assumption }; rewrite [nn]; simp } }
  have ar "arrives loop_code loop_act h (n + 1) (loop_start a n) no_notes 0" { have z "!X M n'. good X M n' h (n + 1) p h ==> arrives loop_code loop_act h (n + 1) X M n'" { assumption }; apply z; assumption }
  unfold_at ar [arrives_def]; exists "Y"; exists "N"; exists "k"; split { assumption } { apply loop_rest; assumption }
qed
