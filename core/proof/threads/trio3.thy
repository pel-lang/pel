define lead_at a b x p m = regs (UPDATE (lead_regs a b) 4 x) p m;

theorem lead_parts2: !a b x p m. counter (lead_at a b x p m) = p /\ memory (lead_at a b x p m) = m /\ bank (lead_at a b x p m) = UPDATE (lead_regs a b) 4 x
proof intro; unfold [lead_at_def]; apply regs_parts qed

theorem lead_bank: !a b x. UPDATE (lead_regs a b) 4 x 1 = a /\ UPDATE (lead_regs a b) 4 x 2 = 7 /\ UPDATE (lead_regs a b) 4 x 3 = 8200 /\ UPDATE (lead_regs a b) 4 x 4 = x /\ UPDATE (lead_regs a b) 4 x 5 = 0 /\
  UPDATE (lead_regs a b) 4 x 6 = 8208 /\ UPDATE (lead_regs a b) 4 x 7 = 1 /\ UPDATE (lead_regs a b) 4 x 8 = b /\ UPDATE (lead_regs a b) 4 x 9 = 8192 /\ UPDATE (lead_regs a b) 4 x 10 = 8194 /\ UPDATE (lead_regs a b) 4 x 11 = 8216 /\ UPDATE (lead_regs a b) 4 x 12 = 8224
proof intro; unfold [UPDATE_def, lead_regs_def]; simp qed

theorem lead_gain: !a b x p m v. v < WORD ==> gain (lead_at a b x p m) 4 v = lead_at a b v (WADD p 4) m
proof intro; unfold [lead_at_def]; have g "gain (regs (UPDATE (lead_regs a b) 4 x) p m) 4 v = regs (UPDATE (UPDATE (lead_regs a b) 4 x) 4 v) (WADD p 4) m" { apply regs_gain; assumption }; rewrite [g, over_again] qed

theorem lead_pass: !a b x p m. pass (lead_at a b x p m) = lead_at a b x (WADD p 4) m
proof intro; unfold [lead_at_def]; apply regs_pass qed

theorem lead_on: !a b x p m g. placed_on (lead_at a b x p m) g = lead_at a b x p g
proof intro; unfold [lead_at_def]; apply regs_on qed

theorem lead_shed2: !a b x p m. shed (lead_at a b x p m) = lead_at a b x p zero
proof intro; unfold [lead_at_def]; apply regs_shed qed

theorem lead_loop: !a b p d q s x m R W. trio_code p = Sub 4 4 2 ==> WADD p 4 = d ==> trio_code d = Ext (Cbr 1 1 4 18446744073709551608) ==> WADD d 4 = q ==> WADD d 18446744073709551608 = s ==>
  x < WORD ==> reaches trio_code R W (lead_at a b x p m) (lead_at a b (WSUB x 7) (if x = 7 then q else s) m)
proof
  intro; note k lead_bank "a" "b" "x"; cases k; unfold [lead_at_def]
  have r "reaches trio_code R W (regs (UPDATE (lead_regs a b) 4 x) p m) (regs (UPDATE (UPDATE (lead_regs a b) 4 x) 4 (WSUB x 7)) (if x = 7 then q else s) m)" { apply run_back "trio_code" "UPDATE (lead_regs a b) 4 x" "p" "d" "q" "s" "x" >> assumption }
  unfold_at r [over_again]; assumption
qed

define trio_stop a b (u:mach) (out:num -> bool) (gave:num -> bool) =
  ((?x m. u = lead_at a b x 4104 m /\ m 8192 = a /\ m 8194 = b /\ (!j. ~out j) /\ (!j. ~gave j)) \/
   (?x m. u = lead_at a b x 4108 m /\ m 8192 = a /\ m 8194 = b /\ (!j. out j <=> j = 1) /\ (!j. gave j <=> j = 1)) \/
   (?x m. u = lead_at a b x 4112 m /\ m 8192 = a /\ m 8194 = b /\ (!j. out j <=> j = 1 \/ j = 2)) \/
   (?x m. u = lead_at a b x 4124 m /\ m 8193 = result a /\ m 8194 = b /\ (!j. out j <=> j = 2)) \/
   (?r m. u = regs r 4144 m /\ r 0 = result a /\ r 1 = result b /\ (!j. ~out j)));

theorem open_sets: !out q. 8192 <= q ==> q < 8196 ==> (!j. out j ==> ~(q = base j) /\ ~(q = base j + 1)) ==> may_see trio out q /\ may_set trio out q
proof
  intro; note s trio_sets "1" "q"; cases s; have r "all_reads trio q <=> 8192 <= q /\ q < 8196" { assumption }; have w "all_writes trio q <=> 8192 <= q /\ q < 8196" { assumption }
  unfold [may_see_def, may_set_def, part_owns_def, own_def]; rewrite [r, w]; split
  { split { split >> assumption } { intro; note t trio_sets "j" "q"; cases t; have pw "part_writes trio j q" { assumption }; have e "part_writes trio j q <=> q = base j + 1" { assumption }; unfold_at pw [e]
      have k "~(q = base j) /\ ~(q = base j + 1)" { apply h3; assumption }; cases k; absurd } }
  { split { split >> assumption } { intro; note t trio_sets "j" "q"; cases t; have o "part_reads trio j q \/ part_writes trio j q" { assumption }; have e0 "part_reads trio j q <=> q = base j" { assumption }; have e "part_writes trio j q <=> q = base j + 1" { assumption }; unfold_at o [e0, e]
      have k "~(q = base j) /\ ~(q = base j + 1)" { apply h3; assumption }; cases k; have o2 "q = base j \/ q = base j + 1" { assumption }; cases o2 { absurd } { absurd } } }
qed

theorem open_part: !out j. child trio j ==> (!i. out i ==> child trio i /\ ~(i = j)) ==> covers (may_see trio out) (part_reads trio j) /\ covers (may_set trio out) (part_writes trio j)
proof
  intro; have cj "child trio j" { assumption }; unfold_at cj [trio_child]
  have far "!i. out i ==> ~(base j = base i) /\ ~(base j = base i + 1) /\ ~(base j + 1 = base i) /\ ~(base j + 1 = base i + 1)"
  { intro; have r "child trio i /\ ~(i = j)" { apply h2; assumption }; cases r; have ci "child trio i" { assumption }; unfold_at ci [trio_child]
    have ci2 "i = 1 \/ i = 2" { assumption }; have cj2 "j = 1 \/ j = 2" { assumption }; have ne "~(i = j)" { assumption }; note pl places; cases pl
    cases ci2 { cases cj2 { have x1 "i = j" { arith }; absurd } { have i1 "i = 1" { assumption }; have j1 "j = 2" { assumption }; unfold [base_def]; simp [i1, j1] } }
    { cases cj2 { have i1 "i = 2" { assumption }; have j1 "j = 1" { assumption }; unfold [base_def]; simp [i1, j1] } { have x1 "i = j" { arith }; absurd } } }
  have rng "8192 <= base j /\ base j + 1 < 8196" { unfold [base_def]; by_cases "j = 1" { simp [h3] } { simp [h3] } }
  cases rng; unfold [covers_def]; split
  { intro; note t trio_sets "j" "q"; cases t; have p "part_reads trio j q" { assumption }; have e "part_reads trio j q <=> q = base j" { assumption }; unfold_at p [e]; have qe "q = base j" { assumption }
    have o "may_see trio out (base j) /\ may_set trio out (base j)" { apply open_sets { assumption } { arith } { intro; have f "~(base j = base j') /\ ~(base j = base j' + 1) /\ ~(base j + 1 = base j') /\ ~(base j + 1 = base j' + 1)" { apply far; assumption }; cases f; split >> assumption } }
    cases o; rewrite [qe]; assumption }
  { intro; note t trio_sets "j" "q"; cases t; have p "part_writes trio j q" { assumption }; have e "part_writes trio j q <=> q = base j + 1" { assumption }; unfold_at p [e]; have qe "q = base j + 1" { assumption }
    have o "may_see trio out (base j + 1) /\ may_set trio out (base j + 1)" { apply open_sets { arith } { assumption } { intro; have f "~(base j = base j') /\ ~(base j = base j' + 1) /\ ~(base j + 1 = base j') /\ ~(base j + 1 = base j' + 1)" { apply far; assumption }; cases f; split >> assumption } }
    cases o; rewrite [qe]; assumption }
qed

theorem trio_taken: !j a b x m p r t. taken_back trio j (lead_at a b x p m) (regs r t (finished j m)) 4 = lead_at a b 7 (WADD p 4) (finished j m)
proof
  intro; unfold [taken_back_def]; note d trio_is "j"; cases d; have d3 "number trio j = 7" { assumption }
  note k lead_parts2 "a" "b" "x" "p" "m"; cases k; have mm "memory (lead_at a b x p m) = m" { assumption }
  note k2 regs_parts "r" "t" "finished j m"; cases k2; have mw "memory (regs r t (finished j m)) = finished j m" { assumption }
  have g "(\q. if part_writes trio j q then finished j m q else m q) = finished j m"
  { ext; note s trio_sets "j" "x'"; cases s; have wq "part_writes trio j x' <=> x' = base j + 1" { assumption }; rewrite [wq]; unfold [finished_def, UPDATE_def]; by_cases "x' = base j + 1" { simp [h15] } { simp [h15] } }
  rewrite [d3, mm, mw, g, lead_on]; apply lead_gain; unfold [WORD_def]; arith
qed

theorem trio_result: !j m a e. m (base j) = a ==> a < 256 ==> part_run trio_code trio_act trio j m e ==> e = regs (last_regs j a) 4172 (finished j m)
proof intro; apply part_end "trio_code" "trio_act" "trio" "j" "m" { apply trio_decent } { apply trio_goes >> assumption } { apply trio_tells } { assumption } qed

theorem trio_apart: !i j. child trio i ==> done_at trio i = done_at trio j ==> child trio j ==> i = j
proof
  intro; unfold_at h1 [trio_child]; unfold_at h3 [trio_child]; note d trio_is "i"; cases d; note e trio_is "j"; cases e
  have a1 "done_at trio i = done_word i" { assumption }; have b1 "done_at trio j = done_word j" { assumption }; have q "done_at trio i = done_at trio j" { assumption }; unfold_at q [a1, b1, done_word_def]
  have q2 "(if i = 1 then 8208 else 8224) = (if j = 1 then 8208 else 8224)" { assumption }
  have ci "i = 1 \/ i = 2" { assumption }; have cj "j = 1 \/ j = 2" { assumption }
  cases ci
  { have i1 "i = 1" { assumption }; cases cj { arith } { have j1 "j = 2" { assumption }; have no "~((if i = 1 then 8208 else 8224) = (if j = 1 then 8208 else 8224))" { simp [i1, j1] }; absurd } }
  { have i1 "i = 2" { assumption }; cases cj { have j1 "j = 1" { assumption }; have no "~((if i = 1 then 8208 else 8224) = (if j = 1 then 8208 else 8224))" { simp [i1, j1] }; absurd } { arith } }
qed
