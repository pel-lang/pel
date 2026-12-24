theorem held_shift: !O z i M n h a v b w. held O z i M n h a v ==> rises a b ==> (!q. O q ==> seen b q = seen a q) ==> owed b = owed a ==>
  shed w = shed (core b) ==> (!q. O q ==> memory w q = memory v q) ==> held O z i M n h b w
proof
  intro; unfold_at h2 [rises_def]; unfold [held_def]; conjs { assumption }
  { intro; have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have sn "seen a q <= n" { apply held_seen "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "O" "z" "i" "M" "n" >> assumption }
    have e1 "seen b q = seen a q" { apply h3; assumption }
    have e2 "memory w q = memory v q" { apply h6; assumption }
    cases fl; rewrite [e1, e2]; conjs { arith } { arith } { assumption } { assumption } { assumption } }
  { rewrite [h4]; intro; apply held_owed "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
  { intro; have e1 "seen b q = seen a q" { apply h3; assumption }; rewrite [h4, e1]; apply held_notes "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
qed

define came f act B M (n:num) h j g a d =
  ?u. part_run f act B j g u /\ (!q. part_owns B j q ==> memory u q = newest M h d q) /\
    (!t q. part_owns B j q ==> d < t ==> t <= n ==> spans (M t) q ==> writer (M t) = 0 /\ owed a t);

theorem run_over: !f act B j g m u. part_run f act B j g u ==> (!q. part_owns B j q ==> m q = g q) ==>
  ?w. part_run f act B j m w /\ (!q. part_owns B j q ==> memory w q = memory u q)
proof
  intro; unfold_at h1 [part_run_def]
  have near "alike (own (part_reads B j) (part_writes B j)) (placed_on (part_entry B j) m) (placed_on (part_entry B j) g)"
  { unfold [alike_def]; split { rewrite [placed_shed, placed_shed] } { intro; rewrite [placed_memory, placed_memory]; apply h2; unfold [part_owns_def]; assumption } }
  have wide "covers (own (part_reads B j) (part_writes B j)) (part_reads B j)" { unfold [covers_def]; intro; apply own_left; assumption }
  obtain "?v. reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) v /\ alike (own (part_reads B j) (part_writes B j)) v u" { apply reaches_apart "f" "part_reads B j" "part_writes B j" "placed_on (part_entry B j) g" >> assumption }
  have al "alike (own (part_reads B j) (part_writes B j)) v u" { assumption }; unfold_at al [alike_def]
  have sh "shed v = shed u" { assumption }
  exists "v"; split
  { unfold [part_run_def]; split { assumption }
    { have bk "bank v = bank u" { have x "bank (shed v) = bank (shed u)" { rewrite [sh] }; unfold_at x [shed_bank]; assumption }
      have ct "counter v = counter u" { apply shed_counter; assumption }
      have tw "tells_word act u (done_at B j) (number B j)" { assumption }; unfold_at tw [tells_word_def]; unfold [tells_word_def]; rewrite [bk, ct]; exists "t"; exists "x"; conjs >> assumption } }
  { unfold [part_owns_def]; assumption }
qed

theorem came_over: !f act B M n h j g m a b d. came f act B M n h j g a d ==> (!q. part_owns B j q ==> m q = g q) ==>
  (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> ~part_owns B j q) ==> came f act B M n h j m b d
proof
  intro; unfold_at h1 [came_def]
  obtain "?w. part_run f act B j m w /\ (!q. part_owns B j q ==> memory w q = memory u q)" { apply run_over "f" "act" "B" "j" "g" >> assumption }
  have mu "!q. part_owns B j q ==> memory u q = newest M h d q" { assumption }
  have mw "!q. part_owns B j q ==> memory w q = memory u q" { assumption }
  unfold [came_def]; exists "w"; conjs { assumption }
  { intro; have e1 "memory w q = memory u q" { apply mw; assumption }; have e2 "memory u q = newest M h d q" { apply mu; assumption }; rewrite [e1, e2] }
  { intro; have k "writer (M t) = 0 /\ owed a t" { have g0 "!t q. part_owns B j q ==> d < t ==> t <= n ==> spans (M t) q ==> writer (M t) = 0 /\ owed a t" { assumption }; apply g0 "t" "q" >> assumption }
    cases k; split { assumption } { by_cases "owed b t" { assumption } { have no "~part_owns B j q" { apply h3 "t" "q" >> assumption }; absurd } } }
qed

define reach_set B (out:num -> bool) = own (may_see B out) (may_set B out);

define lead f act B M e n h a v out gave =
  ((word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 a /\ (!t. owed a t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen a q <= n)) /\
   (?z. held (reach_set B out) z 0 M n h a v) /\
   (!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q) /\
   (!j t. child B j ==> e < t ==> t <= n ==> start_note B M j t ==> ~owed a t ==> gave j) /\
   (!j t. child B j ==> e < t ==> t <= n ==> done_note B M j t ==> gave j) /\
   (!j t. out j ==> e < t ==> t <= n ==> done_note B M j t ==> came f act B M n h j (memory v) a t) /\
   (!i j q. out i ==> out j ==> ~(i = j) ==> part_writes B i q ==> ~part_owns B j q));

theorem set_not_word: !B out q. word_ok B ==> may_set B out q ==> ~word_byte B q
proof
  intro; unfold_at h2 [may_set_def]; unfold_at h1 [word_ok_def]
  have k "~all_reads B q /\ ~all_writes B q" { apply h6; assumption }; cases k; absurd
qed

theorem see_not_word: !B out q. word_ok B ==> may_see B out q ==> ~word_byte B q
proof
  intro; unfold_at h2 [may_see_def]; unfold_at h1 [word_ok_def]
  have k "~all_reads B q /\ ~all_writes B q" { apply h6; assumption }; cases k; absurd
qed

theorem reach_not_word: !B out q. word_ok B ==> reach_set B out q ==> ~word_byte B q
proof
  intro; unfold_at h2 [reach_set_def, own_def]; cases h2
  { have no "~word_byte B q" { apply see_not_word "B" "out" >> assumption }; absurd }
  { have no "~word_byte B q" { apply set_not_word "B" "out" >> assumption }; absurd }
qed

theorem set_not_part: !B out j q. out j ==> may_set B out q ==> ~part_owns B j q
proof intro; unfold_at h2 [may_set_def]; have k "~part_owns B j q" { apply h4; assumption }; absurd qed

theorem start_word: !B M j t. child B j ==> start_note B M j t ==> ?q. spans (M t) q /\ word_byte B q
proof
  intro; unfold_at h2 [start_note_def]; exists "start_at B j"; split { rewrite [h3]; apply cell_first }
  { unfold [word_byte_def]; exists "j"; split { assumption } { left; apply cell_first } }
qed

theorem lead_parts: !f act B M e n h a v out gave. lead f act B M e n h a v out gave ==>
  word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 a /\ (!t. owed a t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen a q <= n)
proof intro; unfold_at h1 [lead_def]; conjs >> assumption qed

theorem lead_shed: !f act B M e n h a v out gave. lead f act B M e n h a v out gave ==> shed v = shed (core a)
proof intro; unfold_at h1 [lead_def, held_def]; assumption qed

theorem lead_same: !f act B M e n h a v out gave b w z. lead f act B M e n h a v out gave ==>
  held (reach_set B out) z 0 M n h b w ==> (!q. seen b q <= n) ==> (!q. ~may_set B out q ==> memory w q = memory v q) ==>
  (!t. owed b t ==> owed a t) ==> (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q) ==>
  lead f act B M e n h b w out gave
proof
  intro; unfold_at h1 [lead_def]
  have wk "word_ok B" { assumption }
  have clear "!u p. owed a u ==> ~owed b u ==> spans (M u) p ==> ~word_byte B p" { intro; have ms "may_set B out p" { apply h6 "u" "p" >> assumption }; have no "~word_byte B p" { apply set_not_word "B" "out" >> assumption }; absurd }
  unfold [lead_def]; conjs { assumption } { assumption } { assumption }
  { have td "tidy B M e n 0 a" { assumption }; unfold_at td [tidy_def]; unfold [tidy_def]; intro
    have g "!t q. e < t ==> t <= n ==> word_byte B q ==> spans (M t) q ==> (?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = 0 /\ owed a t" { assumption }
    have r "(?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = 0 /\ owed a t" { apply g "t" "q" >> assumption }
    cases r { left; exists "j"; split >> assumption }
    { right; split { assumption } { by_cases "owed b t" { assumption } { have no "~word_byte B q" { apply clear "t" "q" >> assumption }; absurd } } } }
  { intro; have oa "owed a t" { apply h5; assumption }; have g "!t. owed a t ==> t <= n /\ writer (M t) = 0" { assumption }; apply g; assumption }
  { assumption }
  { exists "z"; assumption }
  { assumption }
  { intro; have g "!j t. child B j ==> e < t ==> t <= n ==> start_note B M j t ==> ~owed a t ==> gave j" { assumption }
    apply g "j" "t" { assumption } { assumption } { assumption } { assumption }
    { intro; obtain "?q. spans (M t) q /\ word_byte B q" { apply start_word "B" "M" "j" "t" >> assumption }; have no "~word_byte B q" { apply clear "t" "q" >> assumption }; absurd } }
  { assumption }
  { intro; have g "!j t. out j ==> e < t ==> t <= n ==> done_note B M j t ==> came f act B M n h j (memory v) a t" { assumption }
    have c "came f act B M n h j (memory v) a t" { apply g >> assumption }
    apply came_over "f" "act" "B" "M" "n" "h" "j" "memory v" "memory w" "a" "b" "t" { assumption }
    { intro; apply h4; intro; have no "~part_owns B j q" { apply set_not_part "B" "out" >> assumption }; absurd }
    { intro; have ms "may_set B out q" { apply h6 "t'" "q" >> assumption }; have no "~part_owns B j q" { apply set_not_part "B" "out" >> assumption }; absurd } }  { assumption }
qed

theorem came_grow: !f act B M L n h j g a b d. came f act B M n h j g a d ==> d <= n ==> (!t. t <= n ==> L t = M t) ==>
  (!t. owed a t ==> owed b t) ==> (!q. part_owns B j q ==> spans (L (n + 1)) q ==> writer (L (n + 1)) = 0 /\ owed b (n + 1)) ==>
  came f act B L (n + 1) h j g b d
proof
  intro; unfold_at h1 [came_def]; unfold [came_def]; exists "u"; conjs { assumption }
  { intro; have e "newest L h d q = newest M h d q" { apply newest_before; intro; apply h3; arith }; rewrite [e]; apply h6; assumption }
  { intro; by_cases "t = n + 1"
    { have tn "t = n + 1" { assumption }; have z "spans (L t) q" { assumption }; unfold_at z [tn]; rewrite [tn]; apply h5 "q" >> assumption }
    { have sm "L t = M t" { apply h3; arith }; have z "spans (L t) q" { assumption }; unfold_at z [sm]
      have k "writer (M t) = 0 /\ owed a t" { apply h7 "t" "q" >> { assumption | arith } }; cases k; rewrite [sm]; split { assumption } { apply h4; assumption } } }
qed
