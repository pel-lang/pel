theorem parent_fit: !f act B Q Stop M e n h a v out gave. honest f act h 0 a M n ==> decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> lead f act B M e n h a v out gave ==>
  !t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d
proof
  intro; unfold_at h1 [honest_def]
  have two "alone f act h 0 a M n b N k /\ (0 = 0 ==> (!t. ~owed b t) ==> !B Q Stop e v out gave. decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> lead f act B M e n h a v out gave ==> !t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d)" { apply parent_owes; assumption }
  cases two
  have z0 "0 = 0" { simp }
  have g "!B Q Stop e v out gave. decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> lead f act B M e n h a v out gave ==> !t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { have z "0 = 0 ==> (!t. ~owed b t) ==> !B Q Stop e v out gave. decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> lead f act B M e n h a v out gave ==> !t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { assumption }; apply z >> assumption }
  have r "!t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { apply g "B" "Q" "Stop" "e" "v" "out" "gave" >> assumption }
  apply r "t" "q" >> assumption
qed

theorem child_fit: !f act B P Q M e n h j m a. honest f act h j a M n ==> child B j ==> waits f act B j P ==> leaves_alone f act Q ==> ground B M e n h j a ==>
  (waiting f act B P Q M e n h j m a \/ working f act B Q M e n h j m a) ==>
  !t q. owed a t ==> spans (M t) q ==> part_writes B j q /\ ?s. e < s /\ s < t /\ start_note B M j s
proof
  intro; unfold_at h1 [honest_def]
  have two "alone f act h j a M n b N k /\ ((!t. ~owed b t) ==> !B P Q e m. child B j ==> waits f act B j P ==> leaves_alone f act Q ==> ground B M e n h j a ==> (waiting f act B P Q M e n h j m a \/ working f act B Q M e n h j m a) ==> !t q. owed a t ==> spans (M t) q ==> part_writes B j q /\ ?s. e < s /\ s < t /\ start_note B M j s)" { apply child_owes; assumption }
  cases two
  have g "!B P Q e m. child B j ==> waits f act B j P ==> leaves_alone f act Q ==> ground B M e n h j a ==> (waiting f act B P Q M e n h j m a \/ working f act B Q M e n h j m a) ==> !t q. owed a t ==> spans (M t) q ==> part_writes B j q /\ ?s. e < s /\ s < t /\ start_note B M j s" { have z "(!t. ~owed b t) ==> !B P Q e m. child B j ==> waits f act B j P ==> leaves_alone f act Q ==> ground B M e n h j a ==> (waiting f act B P Q M e n h j m a \/ working f act B Q M e n h j m a) ==> !t q. owed a t ==> spans (M t) q ==> part_writes B j q /\ ?s. e < s /\ s < t /\ start_note B M j s" { assumption }; apply z; assumption }
  have r "!t q. owed a t ==> spans (M t) q ==> part_writes B j q /\ ?s. e < s /\ s < t /\ start_note B M j s" { apply g "B" "P" "Q" "e" "m" >> assumption }
  apply r "t" "q" >> assumption
qed

theorem finished_fit: !f act Q M n h i a. honest f act h i a M n ==> leaves_alone f act Q ==> Q (shed (core a)) ==> !t. ~owed a t
proof
  intro; unfold_at h1 [honest_def]
  have g "!Q. leaves_alone f act Q ==> Q (shed (core a)) ==> !t. owed a t ==> owed b t" { apply finished_owes "f" "act" "h" "i" "a" "M" "n" "b" "N" "k"; assumption }
  have r "!t. owed a t ==> owed b t" { apply g "Q" >> assumption }
  have o "owed b t" { apply r; assumption }; have no "~owed b t" { apply h5 }; absurd
qed

theorem honest_ahead: !o f act h i M n a b L l. moves o f act h i M n a b L l ==> honest f act h i b L l ==> (!t. owed a t ==> t <= n) ==>
  !t q. owed b t ==> spans (L t) q ==> seen b q < t
proof
  intro; unfold_at h2 [honest_def]
  have up "!u. owed b u ==> wfloor b < u /\ (!q. spans (L u) q ==> seen b q < u)" { apply moves_ahead "o" "f" "act" "h" "i" "M" "n" "a" "b" "L" "l" "b'" "N" "k" >> assumption }
  have r "wfloor b < t /\ (!q. spans (L t) q ==> seen b q < t)" { apply up; assumption }; cases r; have z "!q. spans (L t) q ==> seen b q < t" { assumption }; apply z; assumption
qed

theorem gang_now: !f act B P Q Stop M e n h X v out gave m b L l. gang f act B P Q M e n h X v out gave m ==>
  decent f act ==> stops f act Q Stop ==> now f act B Q Stop v out gave ==>
  moves F f act h 0 M n (X 0) b L l ==> honest f act h 0 b L l ==>
  ?w o2 g2 m2. soon f B (Stop B) w o2 g2 /\ gang f act B P Q L e l h (UPDATE X 0 b) w o2 g2 m2
proof
  intro; unfold_at h1 [gang_def]
  have ld "lead f act B M e n h (X 0) v out gave" { assumption }
  have fit "!t q. owed (X 0) t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { assumption }
  have kids "!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }
  have lw "(!t. owed (X 0) t ==> t <= n) /\ (!q. seen (X 0) q <= n)" { apply lead_low "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave"; assumption }; cases lw
  have K "!t q. owed b t ==> spans (L t) q ==> seen b q < t" { apply honest_ahead "F" "f" "act" "h" "0" "M" "n" "X 0" "b" "L" "l" >> assumption }
  obtain "?w o2 g2. soon f B (Stop B) w o2 g2 /\ lead f act B L e l h b w o2 g2 /\ n <= l /\ (!t. t <= n ==> L t = M t) /\ (!t q. owed (X 0) t ==> ~owed b t ==> spans (M t) q ==> may_set B out q) /\ (!j. out j ==> o2 j \/ ?d. e < d /\ d <= n /\ done_note B M j d /\ d <= wfloor b) /\ (!j q. out j ==> o2 j ==> part_owns B j q ==> memory w q = memory v q) /\ (L = M /\ l = n /\ g2 = gave \/ gives f act B Q M n v out gave (X 0) b L l w o2 g2)" { apply lead_moves "f" "act" "B" "Q" "Stop" "M" "e" "n" "h" "X 0" "v" "out" "gave" "b" "L" "l" "F" >> assumption }
  have l2 "lead f act B L e l h b w o2 g2" { assumption }
  have s2 "soon f B (Stop B) w o2 g2" { assumption }
  have fit2 "!t q. owed b t ==> spans (L t) q ==> all_writes B q /\ !j. o2 j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B L j d" { apply parent_fit "f" "act" "B" "Q" "Stop" "L" "e" "l" "h" "b" "w" "o2" "g2" >> assumption }
  have same "!t. t <= n ==> L t = M t" { assumption }
  have ch "!j. out j ==> o2 j \/ ?d. e < d /\ d <= n /\ done_note B M j d /\ d <= wfloor b" { assumption }
  have ch2 "!j. out j ==> o2 j \/ ?d. e < d /\ d <= n /\ done_note B M j d" { intro; have r "o2 j \/ ?d. e < d /\ d <= n /\ done_note B M j d /\ d <= wfloor b" { apply ch; assumption }; cases r { left; assumption } { right; exists "d"; conjs >> assumption } }
  have mem "!j q. out j ==> o2 j ==> part_owns B j q ==> memory w q = memory v q" { assumption }
  have off "!j. child B j ==> UPDATE X 0 b j = X j" { intro; apply update_off; apply child_not "B"; assumption }
  have how "L = M /\ l = n /\ g2 = gave \/ gives f act B Q M n v out gave (X 0) b L l w o2 g2" { assumption }
  cases how
  { have lm "L = M" { assumption }; have ln "l = n" { assumption }; have gg "g2 = gave" { assumption }
    exists "w"; exists "o2"; exists "g2"; exists "m"; split { assumption }
    { unfold [gang_def]; rewrite [update_at]; conjs { assumption } { assumption }
      { intro; have e1 "UPDATE X 0 b j = X j" { apply off; assumption }; rewrite [e1, lm, ln]
        apply crew_turn "f" "act" "B" "P j" "Q j" "M" "e" "n" "h" "v" "out" "gave" { apply kids; assumption } { rewrite [gg]; intro; assumption } { intro; apply ch2; assumption } { intro; apply mem "j" >> assumption } } } }
  { have gv "gives f act B Q M n v out gave (X 0) b L l w o2 g2" { assumption }; unfold_at gv [gives_def]
    have cj "child B j" { assumption }
    have ln "l = n + 1" { assumption }; have o2e "o2 = UPDATE out j T" { assumption }; have g2e "g2 = UPDATE gave j T" { assumption }; have oo "owed b = owed (X 0)" { assumption }
    have mw "!q. memory w q = memory v q" { assumption }
    have sn "start_note B L j (n + 1)" { assumption }
    have own1 "!q. part_owns B j q ==> reach_set B out q" { assumption }
    have ps "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 (X 0) /\ (!t. owed (X 0) t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen (X 0) q <= n)" { apply lead_parts "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave"; assumption }
    cases ps; have wk "word_ok B" { assumption }
    have ld1 "lead f act B M e n h (X 0) v out gave" { assumption }; unfold_at ld1 [lead_def]
    have dg "!j t. child B j ==> e < t ==> t <= n ==> done_note B M j t ==> gave j" { assumption }
    have si "writer (L (n + 1)) = 0 /\ spans (L (n + 1)) = cell 8 (start_at B j) /\ load 8 (carries (L (n + 1))) (start_at B j) = number B j" { apply start_is; assumption }
    cases si; have wr "writer (L (n + 1)) = 0" { assumption }; have sp "spans (L (n + 1)) = cell 8 (start_at B j)" { assumption }
    have word "!q. spans (L (n + 1)) q ==> word_byte B q" { intro; have z "spans (L (n + 1)) q" { assumption }; unfold_at z [sp]; apply start_cell "B" "j" >> assumption }
    have nos "!s. e < s ==> s <= n ==> ~start_note B M j s" { intro; intro; have yes "gave j" { apply start_gave "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave" "j" "s" >> assumption }; absurd }
    have clear "!q. part_owns B j q ==> !t. owed (X 0) t ==> ~spans (M t) q"
    { intro; intro
      have tl "t <= n" { have g "!t. owed (X 0) t ==> t <= n" { assumption }; apply g; assumption }
      have sm "L t = M t" { apply same; assumption }
      have r "all_writes B q /\ !j. o2 j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B L j d" { apply fit2 "t" "q" { rewrite [oo]; assumption } { rewrite [sm]; assumption } }
      cases r; have g "!j. o2 j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B L j d" { assumption }
      obtain "?d. e < d /\ d < t /\ done_note B L j d" { apply g "j" { rewrite [o2e, set_true]; left; simp } { assumption } }
      have e1 "done_note B L j d = done_note B M j d" { apply done_same; apply same; arith }; have z "done_note B L j d" { assumption }; unfold_at z [e1]
      have yes "gave j" { apply dg "j" "d" >> { assumption | arith } }; absurd }
    exists "w"; exists "o2"; exists "g2"; exists "UPDATE m j (memory v)"; split { assumption }
    { unfold [gang_def]; rewrite [update_at]; conjs { assumption } { assumption }
      { intro; have e1 "UPDATE X 0 b j' = X j'" { apply off; assumption }; rewrite [e1, ln, g2e]
        by_cases "j' = j"
        { have jj "j' = j" { assumption }; rewrite [jj, update_at]
          apply crew_given "f" "act" "B" "P j" "Q j" "M" "L" "e" "n" "h" "v" "out" "gave" "j" "X j" "m j" "w" "o2" "memory v" { apply kids; assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
          { intro; have ro "reach_set B out q" { apply own1; assumption }
            have nw "~word_byte B q" { apply reach_not_word "B" "out" >> assumption }
            have now "memory v q = newest M h n q" { apply lead_now "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave" { assumption } { assumption } { apply clear; assumption } }
            have n1 "newest L h n q = newest M h n q" { apply newest_before; assumption }
            have n2 "newest L h (n + 1) q = newest L h n q" { apply newest_same { arith } { intro; intro; have tn "t = n + 1" { arith }; have z "spans (L t) q" { assumption }; unfold_at z [tn]; have yes "word_byte B q" { apply word; assumption }; absurd } }
            split { assumption } { rewrite [now, n2, n1] } }
          { rewrite [o2e, set_true]; left; simp }
          { intro; rewrite [mw] } }
        { have ne "~(j' = j)" { assumption }; have e2 "UPDATE m j (memory v) j' = m j'" { apply update_off; assumption }; rewrite [e2]
          have cj2 "child B j'" { assumption }; have nz "~(j' = 0)" { apply child_not "B"; assumption }
          have c1 "crew f act B (P j') (Q j') L e (n + 1) h v out gave j' (X j') (m j')"
          { apply crew_other "f" "act" "B" "P j'" "Q j'" "M" { apply kids; assumption } { assumption } { assumption } { rewrite [wr]; arith } { intro; have eq "j' = j" { apply start_unique "B" "L" "j'" "j" "n + 1" >> assumption }; absurd }
            { intro; exists "j"; split { assumption } { left; assumption } }
            { intro; intro; have yes "word_byte B q" { apply word; assumption }; absurd } }
          apply crew_turn "f" "act" "B" "P j'" "Q j'" "L" "e" "n + 1" "h" "v" "out" "gave" { assumption }
          { intro; have z "UPDATE gave j T j'" { assumption }; unfold_at z [set_true]; have z2 "j' = j \/ gave j'" { assumption }; cases z2 { absurd } { assumption } }
          { intro; left; rewrite [o2e, set_true]; right; assumption }
          { intro; rewrite [mw] } } } } }
qed

theorem gang_parent: !f act B P Q Stop M e n h X v out gave m b L l. gang f act B P Q M e n h X v out gave m ==>
  decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==>
  moves F f act h 0 M n (X 0) b L l ==> honest f act h 0 b L l ==>
  ?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q L e l h (UPDATE X 0 b) w o2 g2 m2
proof
  intro; obtain "?C. kin gave B C /\ now f act C Q Stop v out gave" { apply soon_now >> assumption }
  have g2 "gang f act C P Q M e n h X v out gave m" { apply kin_gang "f" "act" "B" >> assumption }
  obtain "?w o2 g2 m2. soon f C (Stop C) w o2 g2 /\ gang f act C P Q L e l h (UPDATE X 0 b) w o2 g2 m2" { apply gang_now "f" "act" "C" "P" "Q" "Stop" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "b" "L" "l" >> assumption }
  exists "w"; exists "o2"; exists "g2"; exists "m2"; exists "C"; conjs { apply kin_none "gave"; assumption } { assumption } { assumption }
qed
