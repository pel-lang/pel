define crewed b L kid RP WP (Rn:num -> num -> bool) (Wn:num -> num -> bool) c lo hi B (out:num -> bool) (gave:num -> bool) =
  ?Rd Wr. B = yard b L kid Rd Wr RP WP /\ out = (\j. ?r. lo <= r /\ r < hi /\ j = seat L r c) /\ hi <= L /\ (lo < hi ==> 1 <= c) /\ c < WORD /\
    (!r. lo <= r ==> r < hi ==> Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r) /\
    (!j. child B j ==> gave j ==> lap L j <= c) /\
    (!j. out j ==> gave j);

theorem crewed_see: !b L kid RP WP Rn Wn c lo hi B out gave x. crewed b L kid RP WP Rn Wn c lo hi B out gave ==> RP x ==>
  (!r. lo <= r ==> r < hi ==> ~kid_writes b Wn r x) ==> may_see B out x
proof
  intro; unfold_at h1 [crewed_def]; note k yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases k
  have e1 "all_reads (yard b L kid Rd Wr RP WP) = RP" { assumption }; have e2 "part_writes (yard b L kid Rd Wr RP WP) = Wr" { assumption }
  have eb "B = yard b L kid Rd Wr RP WP" { assumption }; have eo "out = (\j. ?r. lo <= r /\ r < hi /\ j = seat L r c)" { assumption }
  rewrite [may_see_def, eb, e1, e2, eo]; split { assumption }
  { intro; have ej "j = seat L r c" { assumption }
    have g "Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r" { have y "!r. lo <= r ==> r < hi ==> Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r" { assumption }; apply y >> assumption }
    cases g; have w "Wr (seat L r c) = kid_writes b Wn r" { assumption }; have z "Wr j x" { assumption }; unfold_at z [ej, w]
    have no "~kid_writes b Wn r x" { apply h3 >> assumption }; absurd }
qed

theorem crewed_set: !b L kid RP WP Rn Wn c lo hi B out gave x. crewed b L kid RP WP Rn Wn c lo hi B out gave ==> WP x ==>
  (!r. lo <= r ==> r < hi ==> ~kid_reads b Rn Wn r x) ==> may_set B out x
proof
  intro; unfold_at h1 [crewed_def]; note k yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases k
  have e1 "all_writes (yard b L kid Rd Wr RP WP) = WP" { assumption }; have e2 "part_writes (yard b L kid Rd Wr RP WP) = Wr" { assumption }; have e3 "part_reads (yard b L kid Rd Wr RP WP) = Rd" { assumption }
  have eb "B = yard b L kid Rd Wr RP WP" { assumption }; have eo "out = (\j. ?r. lo <= r /\ r < hi /\ j = seat L r c)" { assumption }
  rewrite [may_set_def, eb, e1, eo]; split { assumption }
  { intro; have ej "j = seat L r c" { assumption }
    have g "Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r" { have y "!r. lo <= r ==> r < hi ==> Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r" { assumption }; apply y >> assumption }
    cases g; have w "Wr (seat L r c) = kid_writes b Wn r" { assumption }; have w2 "Rd (seat L r c) = kid_reads b Rn Wn r" { assumption }
    have no "~kid_reads b Rn Wn r x" { apply h3 >> assumption }
    have z "part_owns (yard b L kid Rd Wr RP WP) j x" { assumption }; unfold_at z [part_owns_def, own_def, e2, e3, ej, w, w2]
    have two "kid_reads b Rn Wn r x \/ kid_writes b Wn r x" { assumption }
    cases two { absurd } { have y "kid_reads b Rn Wn r x" { have q "kid_writes b Wn r x" { assumption }; unfold_at q [kid_writes_def]; unfold [kid_reads_def]; have q2 "Wn r x \/ nest b r x" { assumption }; cases q2 { right; left; assumption } { right; right; right; assumption } }; absurd } }
qed

theorem crewed_ok: !b L kid RP WP Rn Wn c lo hi B out gave n fr a D. crewed b L kid RP WP Rn Wn c lo hi B out gave ==> site b L n fr a D RP WP Rn Wn ==> word_ok B
proof
  intro; unfold_at h1 [crewed_def]; unfold_at h2 [site_def]; have eb "B = yard b L kid Rd Wr RP WP" { assumption }; rewrite [eb]
  apply yard_ok { note m sp_even "b" "0"; have k "b = 16 * DIV b 16 + MOD b 16 /\ MOD b 16 < 16" { apply div_mod; arith }; cases k; apply arith_mod "b" "8" "2 * DIV b 16" "0" >> arith } { arith } { assumption } { assumption }
qed

theorem seat_one: !L r s c d. r < L ==> s < L ==> 1 <= c ==> 1 <= d ==> seat L r c = seat L s d ==> r = s /\ c = d
proof
  intro; have a "bay L (seat L r c) = r /\ lap L (seat L r c) = c" { apply seat_places >> assumption }; have e "bay L (seat L s d) = s /\ lap L (seat L s d) = d" { apply seat_places >> assumption }
  have q "seat L r c = seat L s d" { assumption }; cases a; cases e; have a1 "bay L (seat L r c) = r" { assumption }; have a2 "lap L (seat L r c) = c" { assumption }
  unfold_at a1 [q]; unfold_at a2 [q]; have b1 "bay L (seat L s d) = r" { assumption }; have b2 "lap L (seat L s d) = c" { assumption }; have e1 "bay L (seat L s d) = s" { assumption }; have e2 "lap L (seat L s d) = d" { assumption }
  unfold_at b1 [e1]; unfold_at b2 [e2]; split { have x "s = r" { assumption }; rewrite [x] } { have x "d = c" { assumption }; rewrite [x] }
qed

theorem out_add: !L i c. 1 <= c ==> UPDATE (\j. ?r. 0 <= r /\ r < i /\ j = seat L r c) (seat L i c) T = (\j. ?r. 0 <= r /\ r < i + 1 /\ j = seat L r c)
proof
  intro; ext; rewrite [set_true]; split
  { intro; cases h2 { exists "i"; conjs { arith } { arith } { assumption } } { exists "r"; conjs { arith } { arith } { assumption } } }
  { intro; by_cases "r = i" { left; have e "r = i" { assumption }; have x1 "x = seat L r c" { assumption }; unfold_at x1 [e]; assumption } { right; exists "r"; conjs { arith } { arith } { assumption } } }
qed

theorem out_drop: !L k g c. 1 <= c ==> g <= L ==> k < g ==> UPDATE (\j. ?r. k <= r /\ r < g /\ j = seat L r c) (seat L k c) F = (\j. ?r. k + 1 <= r /\ r < g /\ j = seat L r c)
proof
  intro; ext; rewrite [set_false]; split
  { intro; cases h4; exists "r"; conjs { by_cases "r = k" { have e "r = k" { assumption }; have x1 "x = seat L r c" { assumption }; unfold_at x1 [e]; absurd } { arith } } { assumption } { assumption } }
  { intro; split { intro; have y "seat L r c = seat L k c" { have a1 "x = seat L r c" { assumption }; have a2 "x = seat L k c" { assumption }; unfold_at a1 [a2]; have a3 "seat L k c = seat L r c" { assumption }; rewrite [a3] }
      have z "r = k /\ c = c" { apply seat_one "L" { arith } { arith } { assumption } { assumption } { assumption } }; cases z; arith } { exists "r"; conjs { arith } { assumption } { assumption } } }
qed

define kid_place b L (kid:num -> mach) (Rn:num -> num -> bool) (Wn:num -> num -> bool) c i C =
  (child C (seat L i c) /\ start_at C (seat L i c) = b + i * 131072 /\ done_at C (seat L i c) = b + i * 131072 + 128 /\ number C (seat L i c) = c /\
   part_reads C (seat L i c) = kid_reads b Rn Wn i /\ part_writes C (seat L i c) = kid_writes b Wn i /\ part_entry C (seat L i c) = gain (kid (seat L i c)) 8 c);

theorem yard_place: !b L kid Rd Wr RP WP Rn Wn i c. i < L ==> 1 <= c ==> c < WORD ==> Rd (seat L i c) = kid_reads b Rn Wn i ==> Wr (seat L i c) = kid_writes b Wn i ==>
  kid_place b L kid Rn Wn c i (yard b L kid Rd Wr RP WP)
proof
  intro; note k yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases k
  have e1 "start_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072)" { assumption }; have e2 "done_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072 + 128)" { assumption }
  have e3 "number (yard b L kid Rd Wr RP WP) = lap L" { assumption }; have e4 "part_reads (yard b L kid Rd Wr RP WP) = Rd" { assumption }; have e5 "part_writes (yard b L kid Rd Wr RP WP) = Wr" { assumption }
  have e6 "part_entry (yard b L kid Rd Wr RP WP) = (\j. gain (kid j) 8 (lap L j))" { assumption }
  have s "bay L (seat L i c) = i /\ lap L (seat L i c) = c" { apply seat_places >> assumption }; cases s; have s1 "bay L (seat L i c) = i" { assumption }; have s2 "lap L (seat L i c) = c" { assumption }
  unfold [kid_place_def]; conjs { apply seat_child >> assumption } { rewrite [e1, s1] } { rewrite [e2, s1] } { rewrite [e3, s2] } { rewrite [e4, h4] } { rewrite [e5, h5] } { rewrite [e6, s2] }
qed

theorem crewed_place: !b L kid RP WP Rn Wn c lo hi B out gave k. crewed b L kid RP WP Rn Wn c lo hi B out gave ==> lo <= k ==> k < hi ==> kid_place b L kid Rn Wn c k B /\ out (seat L k c)
proof
  intro; unfold_at h1 [crewed_def]; have eb "B = yard b L kid Rd Wr RP WP" { assumption }; have eo "out = (\j. ?r. lo <= r /\ r < hi /\ j = seat L r c)" { assumption }
  have c1 "1 <= c" { have g "lo < hi ==> 1 <= c" { assumption }; apply g; arith }
  have r "Rd (seat L k c) = kid_reads b Rn Wn k /\ Wr (seat L k c) = kid_writes b Wn k" { have y "!r. lo <= r ==> r < hi ==> Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r" { assumption }; apply y >> assumption }; cases r
  split { rewrite [eb]; apply yard_place { arith } { assumption } { assumption } { assumption } { assumption } } { rewrite [eo]; exists "k"; conjs { assumption } { assumption } { simp } }
qed

theorem crewed_give: !b L kid RP WP Rn Wn c i B out gave. crewed b L kid RP WP Rn Wn c 0 i B out gave ==> i < L ==> 1 <= c ==> ~gave (seat L i c) ==>
  ?C. kin gave B C /\ crewed b L kid RP WP Rn Wn c 0 (i + 1) C (UPDATE out (seat L i c) T) (UPDATE gave (seat L i c) T) /\ kid_place b L kid Rn Wn c i C /\
    may_see C out = may_see B out /\ may_set C out = may_set B out
proof
  intro; unfold_at h1 [crewed_def]; have eb "B = yard b L kid Rd Wr RP WP" { assumption }; have eo "out = (\j. ?r. 0 <= r /\ r < i /\ j = seat L r c)" { assumption }
  have cw "c < WORD" { assumption }; have og "!j. out j ==> gave j" { assumption }
  have kn "kin gave B (yard b L kid (UPDATE Rd (seat L i c) (kid_reads b Rn Wn i)) (UPDATE Wr (seat L i c) (kid_writes b Wn i)) RP WP)" { rewrite [eb]; apply yard_kin; assumption }
  exists "yard b L kid (UPDATE Rd (seat L i c) (kid_reads b Rn Wn i)) (UPDATE Wr (seat L i c) (kid_writes b Wn i)) RP WP"
  have s "bay L (seat L i c) = i /\ lap L (seat L i c) = c" { apply seat_places >> assumption }; cases s; have s2 "lap L (seat L i c) = c" { assumption }
  conjs { assumption }
  { unfold [crewed_def]; exists "UPDATE Rd (seat L i c) (kid_reads b Rn Wn i)"; exists "UPDATE Wr (seat L i c) (kid_writes b Wn i)"; conjs { simp } { rewrite [eo]; apply out_add; assumption } { arith } { intro; assumption } { assumption }
    { intro; by_cases "r = i" { have e "r = i" { assumption }; rewrite [e]; split { rewrite [update_at] } { rewrite [update_at] } }
      { have ne "~(seat L r c = seat L i c)" { intro; have z "r = i /\ c = c" { apply seat_one "L" >> { assumption | arith } }; cases z; absurd }
        have a1 "UPDATE Rd (seat L i c) (kid_reads b Rn Wn i) (seat L r c) = Rd (seat L r c)" { apply update_off; assumption }; have a2 "UPDATE Wr (seat L i c) (kid_writes b Wn i) (seat L r c) = Wr (seat L r c)" { apply update_off; assumption }
        rewrite [a1, a2]; have y "!r. 0 <= r ==> r < i ==> Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r" { assumption }; apply y >> arith } }
    { intro; have cc "child (yard b L kid (UPDATE Rd (seat L i c) (kid_reads b Rn Wn i)) (UPDATE Wr (seat L i c) (kid_writes b Wn i)) RP WP) = child B" { apply kin_child "gave"; assumption }
      have cj "child B j" { have z "child (yard b L kid (UPDATE Rd (seat L i c) (kid_reads b Rn Wn i)) (UPDATE Wr (seat L i c) (kid_writes b Wn i)) RP WP) j" { assumption }; unfold_at z [cc]; assumption }
      have g "UPDATE gave (seat L i c) T j" { assumption }; unfold_at g [set_true]; have g2 "j = seat L i c \/ gave j" { assumption }; cases g2
      { have e "j = seat L i c" { assumption }; rewrite [e, s2]; arith } { have y "!j. child B j ==> gave j ==> lap L j <= c" { assumption }; apply y >> assumption } }
    { intro; have g "UPDATE out (seat L i c) T j" { assumption }; unfold_at g [set_true]; rewrite [set_true]; have g2 "j = seat L i c \/ out j" { assumption }; cases g2 { left; assumption } { right; apply og; assumption } } }
  { apply yard_place { assumption } { assumption } { assumption } { rewrite [update_at] } { rewrite [update_at] } }
  { apply kin_see "gave" >> assumption } { apply kin_set "gave" >> assumption }
qed

theorem crewed_back: !b L kid RP WP Rn Wn c k g B out gave. crewed b L kid RP WP Rn Wn c k g B out gave ==> k < g ==> crewed b L kid RP WP Rn Wn c (k + 1) g B (UPDATE out (seat L k c) F) gave
proof
  intro; unfold_at h1 [crewed_def]; have eo "out = (\j. ?r. k <= r /\ r < g /\ j = seat L r c)" { assumption }
  have c1 "1 <= c" { have y "k < g ==> 1 <= c" { assumption }; apply y; assumption }
  unfold [crewed_def]; exists "Rd"; exists "Wr"; conjs { assumption } { rewrite [eo]; apply out_drop >> assumption } { assumption } { intro; assumption } { assumption }
  { intro; have y "!r. k <= r ==> r < g ==> Rd (seat L r c) = kid_reads b Rn Wn r /\ Wr (seat L r c) = kid_writes b Wn r" { assumption }; apply y { arith } { assumption } }
  { assumption } { intro; have z "UPDATE out (seat L k c) F j" { assumption }; unfold_at z [set_false]; have og "!j. out j ==> gave j" { assumption }; apply og; assumption }
qed

theorem crewed_done: !b L kid RP WP Rn Wn c g B out gave. crewed b L kid RP WP Rn Wn c g g B out gave ==> out = blank
proof
  intro; unfold_at h1 [crewed_def]; have eo "out = (\j. ?r. g <= r /\ r < g /\ j = seat L r c)" { assumption }
  rewrite [eo]; ext; rewrite [blank_def]; split { intro; arith } { intro; absurd }
qed
