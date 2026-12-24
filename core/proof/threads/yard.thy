theorem times_up: !a b L. a <= b ==> a * L <= b * L
proof intro; have k "L * a <= L * b" { apply arith_le_mul; assumption }; have x "L * a = a * L" { ring }; have y "L * b = b * L" { ring }; unfold_at k [x, y]; assumption qed

theorem quotient_under: !a q L. a < q * L ==> DIV a L < q
proof
  intro; by_cases "DIV a L < q" { assumption }
  { by_cases "L = 0" { have z "L = 0" { assumption }; unfold_at h1 [z]; arith }
    { have k "a = L * DIV a L + MOD a L /\ MOD a L < L" { apply div_mod; arith }; cases k
      have m "q * L <= DIV a L * L" { apply times_up; arith }
      have x "L * DIV a L = DIV a L * L" { ring }; arith } }
qed

define bay L j = MOD (DIFF j 1) L;

define lap L j = DIV (DIFF j 1) L + 1;

define seat L r c = 1 + r + DIFF c 1 * L;

define yard b L kid Rd Wr RP WP =
  Pool (1 + DIFF WORD 1 * L) (\j. b + bay L j * 131072) (\j. b + bay L j * 131072 + 128) (lap L) Rd Wr (\j. gain (kid j) 8 (lap L j)) RP WP;

theorem seat_places: !L r c. r < L ==> 1 <= c ==> bay L (seat L r c) = r /\ lap L (seat L r c) = c
proof
  intro; have d "DIFF (seat L r c) 1 = DIFF c 1 * L + r" { rewrite [seat_def]; diffs; arith }
  have k "DIV (DIFF (seat L r c) 1) L = DIFF c 1 /\ MOD (DIFF (seat L r c) 1) L = r" { split { apply arith_div "DIFF (seat L r c) 1" "L" "DIFF c 1" "r" { rewrite [d] } { assumption } } { apply arith_mod "DIFF (seat L r c) 1" "L" "DIFF c 1" "r" { rewrite [d] } { assumption } } }
  cases k; have k1 "DIV (DIFF (seat L r c) 1) L = DIFF c 1" { assumption }; have k2 "MOD (DIFF (seat L r c) 1) L = r" { assumption }
  rewrite [bay_def, lap_def, k1, k2]; split { simp } { diffs; arith }
qed

theorem seat_back: !L j. 0 < L ==> 0 < j ==> seat L (bay L j) (lap L j) = j
proof
  intro; have e "DIFF j 1 = L * DIV (DIFF j 1) L + MOD (DIFF j 1) L /\ MOD (DIFF j 1) L < L" { apply div_mod; assumption }; cases e
  have x "L * DIV (DIFF j 1) L = DIV (DIFF j 1) L * L" { ring }
  have d "DIFF (DIV (DIFF j 1) L + 1) 1 = DIV (DIFF j 1) L" { diffs; arith }
  have k "DIFF j 1 + 1 = j" { diffs; arith }
  rewrite [seat_def, bay_def, lap_def, d]; arith
qed

theorem yard_parts: !b L kid Rd Wr RP WP. parts (yard b L kid Rd Wr RP WP) = 1 + DIFF WORD 1 * L /\
  start_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072) /\ done_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072 + 128) /\
  number (yard b L kid Rd Wr RP WP) = lap L /\ part_reads (yard b L kid Rd Wr RP WP) = Rd /\ part_writes (yard b L kid Rd Wr RP WP) = Wr /\
  part_entry (yard b L kid Rd Wr RP WP) = (\j. gain (kid j) 8 (lap L j)) /\ all_reads (yard b L kid Rd Wr RP WP) = RP /\ all_writes (yard b L kid Rd Wr RP WP) = WP
proof intro; unfold [yard_def]; rewrite [parts_def, start_at_def, done_at_def, number_def, part_reads_def, part_writes_def, part_entry_def, all_reads_def, all_writes_def]; conjs >> simp qed

theorem yard_child: !b L kid Rd Wr RP WP j. child (yard b L kid Rd Wr RP WP) j ==> bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j
proof
  intro; note k yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases k; have p "parts (yard b L kid Rd Wr RP WP) = 1 + DIFF WORD 1 * L" { assumption }
  unfold_at h1 [child_def, p]
  have jl "j < 1 + DIFF WORD 1 * L" { assumption }; have j0 "0 < j" { assumption }
  have L0 "0 < L" { by_cases "L = 0" { have l0 "L = 0" { assumption }; unfold_at jl [l0]; arith } { arith } }
  have m "MOD (DIFF j 1) L < L" { have e "DIFF j 1 = L * DIV (DIFF j 1) L + MOD (DIFF j 1) L /\ MOD (DIFF j 1) L < L" { apply div_mod; assumption }; cases e; assumption }
  have w "WORD = 18446744073709551616" { simp [WORD_def] }
  have dw "DIFF WORD 1 = 18446744073709551615" { rewrite [w]; diffs; arith }
  have d "DIV (DIFF j 1) L < DIFF WORD 1" { apply quotient_under; diffs; arith }
  rewrite [bay_def, lap_def]; conjs { assumption } { arith } { arith } { assumption }
qed

theorem seat_child: !b L kid Rd Wr RP WP r c. r < L ==> 1 <= c ==> c < WORD ==> child (yard b L kid Rd Wr RP WP) (seat L r c)
proof
  intro; note k yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases k; have p "parts (yard b L kid Rd Wr RP WP) = 1 + DIFF WORD 1 * L" { assumption }
  rewrite [child_def, p, seat_def]; split { arith }
  { have e "DIFF c 1 + 1 <= DIFF WORD 1" { diffs; arith }
    have m "(DIFF c 1 + 1) * L <= DIFF WORD 1 * L" { apply times_up; assumption }
    have x "(DIFF c 1 + 1) * L = DIFF c 1 * L + L" { ring }; arith }
qed

define word_free b L (D:num -> bool) = !r q. r < L ==> (cell 8 (b + r * 131072) q \/ cell 8 (b + r * 131072 + 128) q) ==> ~D q;

theorem eights: !b r. MOD b 8 = 0 ==> MOD (b + r * 131072) 8 = 0 /\ MOD (b + r * 131072 + 128) 8 = 0
proof
  intro; have k "b = 8 * DIV b 8 + MOD b 8 /\ MOD b 8 < 8" { apply div_mod; arith }; cases k
  split { apply arith_mod "b + r * 131072" "8" "DIV b 8 + r * 16384" "0" >> arith } { apply arith_mod "b + r * 131072 + 128" "8" "DIV b 8 + r * 16384 + 16" "0" >> arith }
qed

theorem bays_in: !b L r. r < L ==> b + L * 131072 <= WORD ==> b + r * 131072 + 131072 <= WORD
proof intro; arith qed

theorem yard_ok: !b L kid Rd Wr RP WP. MOD b 8 = 0 ==> b + L * 131072 <= WORD ==> word_free b L RP ==> word_free b L WP ==> word_ok (yard b L kid Rd Wr RP WP)
proof
  intro; note k yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases k
  have e1 "start_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072)" { assumption }; have e2 "done_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072 + 128)" { assumption }
  have e3 "number (yard b L kid Rd Wr RP WP) = lap L" { assumption }
  have e4 "all_reads (yard b L kid Rd Wr RP WP) = RP" { assumption }; have e5 "all_writes (yard b L kid Rd Wr RP WP) = WP" { assumption }
  have in "!j. child (yard b L kid Rd Wr RP WP) j ==> bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j" { intro; apply yard_child "b" "L" "kid" "Rd" "Wr" "RP" "WP"; assumption }
  unfold [word_ok_def]; rewrite [e1, e2, e3, e4, e5]; conjs
  { intro; have i1 "bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j" { apply in; assumption }; cases i1
    note m eights "b" "bay L j"; have m2 "MOD (b + bay L j * 131072) 8 = 0 /\ MOD (b + bay L j * 131072 + 128) 8 = 0" { apply m; assumption }; cases m2
    have up "b + bay L j * 131072 + 131072 <= WORD" { apply bays_in "b" "L" >> assumption }
    conjs { unfold [cell_ok_def]; conjs { right; simp } { assumption } { arith } } { unfold [cell_ok_def]; conjs { right; simp } { assumption } { arith } } { assumption } }
  { intro; have i1 "bay L i < L /\ 1 <= lap L i /\ lap L i < WORD /\ 0 < i" { apply in; assumption }; cases i1
    have i2 "bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j" { apply in; assumption }; cases i2
    have s1 "seat L (bay L i) (lap L i) = i" { apply seat_back >> { assumption | arith } }; have s2 "seat L (bay L j) (lap L j) = j" { apply seat_back >> { assumption | arith } }
    have ll "lap L i = lap L j" { assumption }
    have go "bay L i = bay L j ==> i = j" { intro; have bb "bay L i = bay L j" { assumption }; unfold_at s1 [bb, ll]; have s3 "seat L (bay L j) (lap L j) = i" { assumption }; unfold_at s3 [s2]; have s5 "j = i" { assumption }; rewrite [s5] }
    conjs { intro; apply go; arith } { intro; apply go; arith } { intro; by_cases "bay L i <= bay L j" >> arith } }
  { intro; have wb "word_byte (yard b L kid Rd Wr RP WP) q" { assumption }; unfold_at wb [word_byte_def, e1, e2]; have i1 "bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j" { apply in; assumption }; cases i1
    have f1 "word_free b L RP" { assumption }; have f2 "word_free b L WP" { assumption }; unfold_at f1 [word_free_def]; unfold_at f2 [word_free_def]; split
    { have g "!r q. r < L ==> (cell 8 (b + r * 131072) q \/ cell 8 (b + r * 131072 + 128) q) ==> ~RP q" { assumption }; apply g "bay L j" >> assumption }
    { have g "!r q. r < L ==> (cell 8 (b + r * 131072) q \/ cell 8 (b + r * 131072 + 128) q) ==> ~WP q" { assumption }; apply g "bay L j" >> assumption } }
qed

theorem yard_kin: !g b L kid Rd Wr RP WP j A D. ~(g j) ==> kin g (yard b L kid Rd Wr RP WP) (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP)
proof
  intro; note k yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases k
  note l yard_parts "b" "L" "kid" "UPDATE Rd j A" "UPDATE Wr j D" "RP" "WP"; cases l
  have a1 "parts (yard b L kid Rd Wr RP WP) = 1 + DIFF WORD 1 * L" { assumption }; have b1 "parts (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = 1 + DIFF WORD 1 * L" { assumption }
  have a2 "start_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072)" { assumption }; have b2 "start_at (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = (\j. b + bay L j * 131072)" { assumption }
  have a3 "done_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072 + 128)" { assumption }; have b3 "done_at (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = (\j. b + bay L j * 131072 + 128)" { assumption }
  have a4 "number (yard b L kid Rd Wr RP WP) = lap L" { assumption }; have b4 "number (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = lap L" { assumption }
  have a5 "part_entry (yard b L kid Rd Wr RP WP) = (\j. gain (kid j) 8 (lap L j))" { assumption }; have b5 "part_entry (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = (\j. gain (kid j) 8 (lap L j))" { assumption }
  have a6 "all_reads (yard b L kid Rd Wr RP WP) = RP" { assumption }; have b6 "all_reads (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = RP" { assumption }
  have a7 "all_writes (yard b L kid Rd Wr RP WP) = WP" { assumption }; have b7 "all_writes (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = WP" { assumption }
  have a8 "part_reads (yard b L kid Rd Wr RP WP) = Rd" { assumption }; have b8 "part_reads (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = UPDATE Rd j A" { assumption }
  have a9 "part_writes (yard b L kid Rd Wr RP WP) = Wr" { assumption }; have b9 "part_writes (yard b L kid (UPDATE Rd j A) (UPDATE Wr j D) RP WP) = UPDATE Wr j D" { assumption }
  unfold [kin_def]; rewrite [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9]; conjs { simp } { simp } { simp } { simp } { simp } { simp } { simp }
  { intro; have ne "~(j' = j)" { intro; have e "j' = j" { assumption }; have g "g j'" { assumption }; unfold_at g [e]; absurd }
    split { apply update_off; assumption } { apply update_off; assumption } }
qed
