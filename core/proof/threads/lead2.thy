theorem plain_low: !f h i M n a b. plain f h i M n a b ==> (!q. seen a q <= n) ==> (!t. owed a t ==> t <= n) ==> !q. seen b q <= n
proof
  intro; unfold_at h1 [plain_def]; note s h2 "q"
  by_cases "asks_write f (core a) q"
  { note w h5 "q"; have o "owed a (to q)" { cases w; assumption }; have e "seen b q = to q" { cases w; assumption }; rewrite [e]; apply h3; assumption }
  { by_cases "asks_read f (core a) q"
    { note w h4 "q"; have o "seen b q = seen a q \/ seen b q = at q" { cases w; assumption }; have m "may_read M n (rfloor a) (seen a) at q" { cases w; assumption }
      unfold_at m [may_read_def]; have low "at q <= n" { have z "at q = 0 \/ at q <= n /\ spans (M (at q)) q" { assumption }; cases z >> arith }; cases o >> arith }
    { have e "seen b q = seen a q" { apply h6 >> assumption }; rewrite [e]; assumption } }
qed

theorem first_low: !w d t x h i M n a b. load_first w d t x h i M n a b ==> (!q. seen a q <= n) ==> !q. seen b q <= n
proof
  intro; unfold_at h1 [load_first_def]; note s h2 "q"
  have se "sees w (bank (core a) x) a b at" { assumption }; unfold_at se [sees_def]
  by_cases "cell w (bank (core a) x) q"
  { have r "at q = 0 \/ at q <= n /\ spans (M (at q)) q" { apply looks_at "w" "d = 2" "T" "h" "i" "M" "n" "a" "b" "bank (core a) x" "at" >> assumption }
    have g "!q. (cell w (bank (core a) x) q ==> seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)) /\ (~cell w (bank (core a) x) q ==> seen b q = seen a q)" { assumption }
    note k g "q"; cases k
    have k2 "seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)" { have z "cell w (bank (core a) x) q ==> seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)" { assumption }; apply z; assumption }
    cases k2; have o "seen b q = seen a q \/ seen b q = at q" { assumption }; have low "at q <= n" { cases r >> arith }; cases o >> arith }
  { have g "!q. (cell w (bank (core a) x) q ==> seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)) /\ (~cell w (bank (core a) x) q ==> seen b q = seen a q)" { assumption }
    note k g "q"; cases k; have e "seen b q = seen a q" { have z "~cell w (bank (core a) x) q ==> seen b q = seen a q" { assumption }; apply z; assumption }; rewrite [e]; assumption }
qed

theorem lead_low: !f act B M e n h a v out gave. lead f act B M e n h a v out gave ==> (!t. owed a t ==> t <= n) /\ (!q. seen a q <= n)
proof
  intro; have p "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 a /\ (!t. owed a t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen a q <= n)" { apply lead_parts "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  cases p; split { intro; have g "!t. owed a t ==> t <= n /\ writer (M t) = 0" { assumption }; have k "t <= n /\ writer (M t) = 0" { apply g; assumption }; cases k; assumption } { assumption }
qed

theorem lead_quiet: !f act B M e n h a v out gave b L l o. lead f act B M e n h a v out gave ==>
  moves o f act h 0 M n a b L l ==> (!t q. owed b t ==> spans (L t) q ==> seen b q < t) ==>
  act (counter v) = Quiet ==> ~(step v f (may_see B out) (may_set B out) = v) ==>
  L = M /\ l = n /\ lead f act B M e n h b (step v f (may_see B out) (may_set B out)) out gave /\
  turn f act B v out gave (step v f (may_see B out) (may_set B out)) out gave /\
  (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q)
proof
  intro; have low "(!t. owed a t ==> t <= n) /\ (!q. seen a q <= n)" { apply lead_low "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }; cases low
  have sv "shed v = shed (core a)" { apply lead_shed "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have aq "act (counter (core a)) = Quiet" { unfold_at h4 [pc]; assumption }
  have m1 "plain f h 0 M n a b /\ L = M /\ l = n" { apply moves_quiet "o" "f" "act" >> assumption }; cases m1
  have lm "L = M" { assumption }
  have K "!t q. owed b t ==> spans (M t) q ==> seen b q < t" { unfold_at h3 [lm]; assumption }
  have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have hh "held (own (may_see B out) (may_set B out)) z 0 M n h a v" { have x "held (reach_set B out) z 0 M n h a v" { assumption }; unfold_at x [reach_set_def]; assumption }
  have both "held (own (may_see B out) (may_set B out)) z 0 M n h b (step v f (may_see B out) (may_set B out)) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q)" { apply held_plain >> assumption }
  cases both; conjs { assumption } { assumption }
  { apply lead_same "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "step v f (may_see B out) (may_set B out)" "z" { assumption } { unfold [reach_set_def]; assumption }
    { apply plain_low "f" "h" "0" "M" "n" "a" "b" >> assumption }
    { intro; apply reaches_outside "f" "may_see B out" "may_set B out" { apply reaches_rule2; apply reaches_rule1 } { assumption } }
    { intro; apply plain_owed "f" "h" "0" "M" "n" "a" "b" >> assumption }
    { assumption } }
  { unfold [turn_def]; left; conjs { assumption } { simp } { simp } { simp } }
  { assumption }
qed

theorem placed_bank: !s m. bank (placed_on s m) = bank s
proof apply mach_induct; intro; simp [placed_on_def, bank_def] qed

theorem placed_count: !s m. counter (placed_on s m) = counter s
proof apply mach_induct; intro; simp [placed_on_def, counter_def] qed

theorem held_call: !O keeps back w z i M n h a b v. held O z i M n h a v ==> call keeps back w M a b ==>
  held O z i M n h b (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)) /\
  called keeps back w v (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)) /\
  (!t. owed b t ==> owed a t) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> below w (bank (core a) 31) q) /\
  (!q. seen b q <= seen a q \/ owed a (seen b q))
proof
  intro; unfold_at h2 [call_def, rises_def]
  have sv "shed v = shed (core a)" { have x "held O z i M n h a v" { assumption }; unfold_at x [held_def]; assumption }
  have bk "bank v = bank (core a)" { have x "bank (shed v) = bank (shed (core a))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have ct "counter v = counter (core a)" { apply shed_counter; assumption }
  have each "!q. seen b q = seen a q \/ below w (bank (core a) 31) q /\ owed a (to q) /\ spans (M (to q)) = (\x. x = q) /\ carries (M (to q)) q < 256 /\ wfloor a < to q /\ seen a q < to q /\ to q <= wpast b /\ seen b q = to q" { assumption }
  have oo "owed b = (\t. owed a t /\ ~(?q. ~(seen b q = seen a q) /\ to q = t))" { assumption }
  have done "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> below w (bank (core a) 31) q /\ seen b q = t"
  { intro; by_cases "?p. ~(seen b p = seen a p) /\ to p = t"
    { have hp "to p = t" { assumption }; note k each "p"; cases k { absurd }
      have sp "spans (M (to p)) = (\x. x = p)" { assumption }; have sq "spans (M t) q" { assumption }; unfold_at sp [hp]; unfold_at sq [h25]
      have qp "q = p" { assumption }; rewrite [qp]; split { assumption } { have sb "seen b p = to p" { assumption }; rewrite [sb, hp] } }
    { have yes "owed b t" { rewrite [oo]; split >> assumption }; absurd } }
  have oa "!t. owed b t ==> owed a t" { intro; have z "owed b t" { assumption }; unfold_at z [oo]; assumption }
  conjs
  { unfold [held_def]; conjs
    { rewrite [placed_shed] }
    { intro; have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      have sn "seen a q <= n" { apply held_seen "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "O" "z" "i" "M" "n" >> assumption }
      cases fl; rewrite [placed_memory]; by_cases "seen b q = seen a q"
      { have e "seen b q = seen a q" { assumption }; simp [e, mm]; conjs >> { assumption | arith } }
      { have ne "~(seen b q = seen a q)" { assumption }; note k each "q"; cases k { absurd }
        have sb "seen b q = to q" { assumption }; have sp "spans (M (to q)) = (\x. x = q)" { assumption }; have wf "wfloor a < to q" { assumption }
        have ow "owed a (to q)" { assumption }
        have tn "to q <= n /\ writer (M (to q)) = i" { apply held_owed "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
        have lu "later (z q) (to q) = to q" { apply later_up; arith }
        have la "last M (to q) q (to q)" { unfold [last_def]; split { right; split { arith } { simp [sp] } } { intro; arith } }
        have nw "newest M h (to q) q = (if to q = 0 then h q else carries (M (to q)) q)" { apply newest_is; assumption }
        have nz "~(to q = 0)" { arith }
        have n2 "~(to q = seen a q)" { arith }; cases tn; rewrite [sb, lu, nw]; simp [nz, n2]; conjs >> { assumption | arith } } }
    { intro; apply held_owed "O" "z" "i" "M" "n" "h" "a" "v" { assumption } { apply oa; assumption } }
    { intro; have k "writer (M t) = i /\ (owed a t \/ t <= seen a q)" { apply held_notes "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      cases k; split { assumption } { by_cases "owed b t" { left; assumption }
        { right; have o "owed a t \/ t <= seen a q" { assumption }; cases o
          { have d "below w (bank (core a) 31) q /\ seen b q = t" { apply done >> assumption }; cases d; arith }
          { note k2 each "q"; cases k2 >> arith } } } } }
  { unfold [called_def]; rewrite [placed_memory, placed_bank, placed_count, bk, ct]; conjs { assumption } { assumption }
    { intro; note k each "q"; cases k { have e "seen b q = seen a q" { assumption }; simp [e] } { absurd } }
    { intro; by_cases "seen b q = seen a q" { left; have e "seen b q = seen a q" { assumption }; simp [e] } { have ne "~(seen b q = seen a q)" { assumption }; note k each "q"; cases k { absurd } { right; have sb "seen b q = to q" { assumption }; have cy "carries (M (to q)) q < 256" { assumption }; have nz "~(to q = seen a q)" { arith }; rewrite [sb]; simp [nz, cy] } } } }
  { assumption }
  { intro; have d "below w (bank (core a) 31) q /\ seen b q = t" { apply done >> assumption }; cases d; assumption }
  { intro; note k each "q"; cases k { left; arith } { right; have sb "seen b q = to q" { assumption }; rewrite [sb]; assumption } }
qed

theorem lead_call: !f act B M e n h a v out gave b L l o keeps back w. lead f act B M e n h a v out gave ==>
  moves o f act h 0 M n a b L l ==> act (counter v) = Call keeps back w ==> (!q. below w (bank v 31) q ==> may_set B out q) ==>
  L = M /\ l = n /\ (?u. lead f act B M e n h b u out gave /\ turn f act B v out gave u out gave /\ (!q. ~may_set B out q ==> memory u q = memory v q)) /\
  (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q)
proof
  intro; have low "(!t. owed a t ==> t <= n) /\ (!q. seen a q <= n)" { apply lead_low "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }; cases low
  have sv "shed v = shed (core a)" { apply lead_shed "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have bk "bank v = bank (core a)" { have x "bank (shed v) = bank (shed (core a))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have aq "act (counter (core a)) = Call keeps back w" { have z "act (counter v) = Call keeps back w" { assumption }; unfold_at z [pc]; assumption }
  have m1 "call keeps back w M a b /\ L = M /\ l = n" { apply moves_call "o" "f" "act" "h" "0" >> assumption }; cases m1
  have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have hc "held (reach_set B out) z 0 M n h b (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)) /\ called keeps back w v (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)) /\ (!t. owed b t ==> owed a t) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> below w (bank (core a) 31) q) /\ (!q. seen b q <= seen a q \/ owed a (seen b q))" { apply held_call >> assumption }
  cases hc
  have cd "called keeps back w v (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q))" { assumption }
  have bl "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> below w (bank (core a) 31) q" { assumption }
  have ms "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q" { intro; apply h4; rewrite [bk]; apply bl "t" "q" >> assumption }
  have km "!q. ~may_set B out q ==> memory (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)) q = memory v q"
  { intro; have cd2 "called keeps back w v (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q))" { assumption }; unfold_at cd2 [called_def]; have g "!q. ~below w (bank v 31) q ==> memory (placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)) q = memory v q" { assumption }; apply g; intro; have no "may_set B out q" { apply h4; assumption }; absurd }
  conjs { assumption } { assumption }
  { exists "placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)"; conjs
    { apply lead_same "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "placed_on (core b) (\q. if seen b q = seen a q then memory v q else carries (M (seen b q)) q)" "z" { assumption } { assumption }
      { intro; have g "!q. seen b q <= seen a q \/ owed a (seen b q)" { assumption }; note k g "q"; have s2 "!q. seen a q <= n" { assumption }; note s3 s2 "q"; cases k { arith } { have lo "!t. owed a t ==> t <= n" { assumption }; apply lo; assumption } }
      { assumption }
      { assumption } { assumption } }
    { unfold [turn_def]; right; left; exists "keeps"; exists "back"; exists "w"; conjs { assumption } { assumption } { simp } { simp } }
    { assumption } }
  { assumption }
qed
