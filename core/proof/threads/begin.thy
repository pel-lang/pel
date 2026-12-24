primrec printed: (!p q. printed End p q = 0) /\ (!b rest p q. printed (Byte b rest) p q = (if q = p then b else printed rest (p + 1) q));

theorem printed_off: !s p q. q < p \/ p + extent s <= q ==> printed s p q = 0
proof
  apply bytes_induct { intro; rewrite [printed_def] }
  { intro; unfold_at h2 [extent_def]; have ne "~(q = p)" { cases h2 >> arith }; rewrite [printed_def]; simp [ne]; apply h1; cases h2 { left; arith } { right; arith } }
qed

theorem printed_byte: !b rest p q. printed (Byte b rest) p p = b /\ (p < q ==> printed (Byte b rest) p q = printed rest (p + 1) q)
proof intro; rewrite [printed_def]; split { simp } { intro; have ne "~(q = p)" { arith }; simp [ne] } qed

theorem printed_same: !s g p. (!q. p <= q ==> g q = printed s p q) ==> loaded s g p
proof
  apply bytes_induct { intro; rewrite [loaded_def] }
  { intro_as "b"; intro_as "rest"; intro; rewrite [loaded_def]; note y printed_byte "b" "rest" "p"
    split
    { have v "g p = printed (Byte b rest) p p" { apply h2; arith }; note y2 printed_byte "b" "rest" "p" "p"; cases y2; rewrite [v]; assumption }
    { apply h1; intro; have v "g q = printed (Byte b rest) p q" { apply h2; arith }; note y3 printed_byte "b" "rest" "p" "q"; cases y3; have w "printed (Byte b rest) p q = printed rest (p + 1) q" { have lt "p < q" { arith }; have im "p < q ==> printed (Byte b rest) p q = printed rest (p + 1) q" { assumption }; apply im; assumption }; rewrite [v, w] } }
qed

theorem printed_on: !s p. loaded s (printed s p) p
proof intro; apply printed_same; intro; simp qed

define idling (s:mach) = Self s (\q. 0) 0 0 0 0 0 (\t. F);

define crew_begins at k (grant:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) image =
  ?R W RP WP Rd Wr door kr kz kc kn kv r z c p g nf vf h X M n y.
    16384 <= r (k + 1) /\ launched image R W RP WP door r p g k /\ grant R W r g /\
    (!j. 0 < j ==> kid_state (r k) (DIV (r (k + 1)) 16384) (p + at) kr (text_act p (p + extent image) g door) j) /\
    opening (text_act p (p + extent image) g door) (yard (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) Rd Wr RP WP) (polls (within p (p + extent image) (fetch g)) (idle_kid (p + at) kr kz kc kn kv)) h M n y X (Mach r z c p g nf vf) /\
    honest (within p (p + extent image) (fetch g)) (text_act p (p + extent image) g door) h 0 (X 0) M n;

define kid_first b L e j (i:num) = if i = 0 then lap L j else if i = 1 then b + bay L j * 131072 else if i = 31 then b + bay L j * 131072 + 131072 else if i = 30 then e else 0;

define crew_first b L e q s i = idling (if i = 0 then s else kids q (kid_first b L e) (\j. F) (\j. F) (\j. F) (\j. F) i);

theorem kid_firsts: !b L e q act j. e < WORD ==> act e = Rest ==> kid_state b L q (kid_first b L e) act j
proof intro; unfold [kid_state_def, kid_first_def]; simp; split >> assumption qed

theorem idling_is: !s. core (idling s) = s /\ seen (idling s) = (\q. 0) /\ owed (idling s) = (\t. F) /\ rfloor (idling s) = 0 /\ wfloor (idling s) = 0
proof intro; unfold [idling_def]; simp [core_def, seen_def, owed_def, rfloor_def, wfloor_def] qed

theorem newest_none: !h. newest no_notes h 0 = h
proof
  intro; ext; have l "last no_notes 0 x 0" { unfold [last_def]; split { left; simp } { intro; arith } }
  have n "newest no_notes h 0 x = (if 0 = 0 then h x else carries (no_notes 0) x)" { apply newest_is; assumption }; rewrite [n]; simp
qed

theorem word_zero: !(g:num -> num) x. (!q. x <= q ==> q < x + 8 ==> g q = 0) ==> load 8 g x = 0
proof
  intro; have e "load 8 g x = load 8 zero x" { apply load_same; intro; unfold [zero_def]; apply h1 >> arith }; rewrite [e]; apply load_empty
qed

theorem unused_zero: !(g:num -> num) x v. (!q. x <= q ==> q < x + 8 ==> g q = 0) ==> 0 < v ==> unused no_notes 0 g x v
proof
  intro; have w "load 8 g x = 0" { apply word_zero; assumption }
  unfold [unused_def]; split { rewrite [w]; have m "MOD 0 WORD = 0" { unfold [WORD_def]; simp }; rewrite [m]; arith } { intro; have z "spans (no_notes t) q" { assumption }; unfold_at z [no_notes_def, spans_def]; absurd }
qed

theorem child_waits: !f p kr kz kc kn kv j. polls f (idle_kid p kr kz kc kn kv) j (shed (kids p kr kz kc kn kv j))
proof
  intro; unfold [polls_def, heads_def, kids_def]; rewrite [shed_def]; exists "Mach (kr j) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j)"; split { apply reaches_rule1 }
  { unfold [idle_kid_def]; exists "kr j 8"; have e "UPDATE (kr j) 8 (kr j 8) = kr j" { ext; unfold [UPDATE_def]; by_cases "x = 8" { have q "x = 8" { assumption }; simp [q] } { have q "~(x = 8)" { assumption }; simp [q] } }; rewrite [e] }
qed

theorem crew_start: !at k grant image R W RP WP door r z c p g nf vf.
  launched image R W RP WP door r p g k ==> grant R W r g ==> 16384 <= r (k + 1) ==> (!q. r k <= q ==> q < r k + r (k + 1) * 8 ==> g q = 0) ==> crew_begins at k grant image
proof
  intro; have la "launched image R W RP WP door r p g k" { assumption }; unfold_at la [launched_def, filed_def]
  obtain "?L. L = DIV (r (k + 1)) 16384" { exists "DIV (r (k + 1)) 16384"; simp }; have le "L = DIV (r (k + 1)) 16384" { assumption }
  have dm "r (k + 1) = 16384 * DIV (r (k + 1)) 16384 + MOD (r (k + 1)) 16384 /\ MOD (r (k + 1)) 16384 < 16384" { apply div_mod; arith }; cases dm
  have big "L * 16384 <= r (k + 1)" { arith }; have pos "0 < L" { arith }
  obtain "?kr. kr = kid_first (r k) L (r 30)" { exists "kid_first (r k) L (r 30)"; simp }; have kre "kr = kid_first (r k) L (r 30)" { assumption }
  obtain "?s. s = Mach r z c p g nf vf" { exists "Mach r z c p g nf vf"; simp }; have se "s = Mach r z c p g nf vf" { assumption }
  obtain "?X. X = crew_first (r k) L (r 30) (p + at) s" { exists "crew_first (r k) L (r 30) (p + at) s"; simp }; have xe "X = crew_first (r k) L (r 30) (p + at) s" { assumption }
  have x0 "X 0 = idling s" { rewrite [xe, crew_first_def]; simp }
  have xj "!j. 0 < j ==> X j = idling (kids (p + at) kr (\j. F) (\j. F) (\j. F) (\j. F) j)" { intro; have nz "~(j = 0)" { arith }; rewrite [xe, kre, crew_first_def]; simp [nz] }
  have all "!i. ?u. X i = idling u" { intro; by_cases "i = 0" { have q "i = 0" { assumption }; exists "s"; rewrite [q, x0] } { exists "kids (p + at) kr (\j. F) (\j. F) (\j. F) (\j. F) i"; apply xj; arith } }
  have back "DIV (r (k + 1)) 16384 = L" { rewrite [le] }
  have calmly "!i. seen (X i) = (\q. 0) /\ owed (X i) = (\t. F) /\ rfloor (X i) = 0 /\ wfloor (X i) = 0" { intro; note w all "i"; cases w; have e "X i = idling u" { assumption }; note y idling_is "u"; cases y; rewrite [e]; conjs >> assumption }
  unfold [crew_begins_def]
  exists "R"; exists "W"; exists "RP"; exists "WP"; exists "\i. nothing"; exists "\i. nothing"; exists "door"; exists "kr"; exists "\j. F"; exists "\j. F"; exists "\j. F"; exists "\j. F"; exists "r"; exists "z"; exists "c"; exists "p"; exists "g"; exists "nf"; exists "vf"; exists "g"; exists "X"; exists "no_notes"; exists "0"; exists "0"
  rewrite [back]; conjs { assumption } { assumption } { assumption }
  { intro; rewrite [kre]; apply kid_firsts { assumption } { have b "text_act p (p + extent image) g door (r 30) = door (r 30)" { apply act_beyond; assumption }; rewrite [b]; assumption } }
  { unfold [opening_def]; conjs
    { note y calmly "0"; cases y; have o "owed (X 0) = (\t. F)" { assumption }; have e "seen (X 0) = (\q. 0)" { assumption }
      unfold [settled_at_def]; conjs { arith } { arith } { arith } { intro; rewrite [e]; arith } { intro; have z "owed (X 0) t" { assumption }; unfold_at z [o]; absurd } { intro; arith } }
    { have e "core (X 0) = s" { rewrite [x0]; note y idling_is "s"; cases y; assumption }; rewrite [e]; rewrite [se] }
    { rewrite [newest_none, memory_def] }
    { intro; note y calmly "i"; cases y; have e "seen (X i) = (\q. 0)" { assumption }; rewrite [e]; arith }
    { intro; have in "bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j" { apply yard_child "r k" "L" "kids (p + at) kr (\j. F) (\j. F) (\j. F) (\j. F)" "(\i. nothing)" "(\i. nothing)" "RP" "WP"; assumption }; cases in
      note y calmly "j"; cases y; have o "owed (X j) = (\t. F)" { assumption }
      have xx "X j = idling (kids (p + at) kr (\j. F) (\j. F) (\j. F) (\j. F) j)" { apply xj; assumption }
      have cc "core (X j) = kids (p + at) kr (\j. F) (\j. F) (\j. F) (\j. F) j" { rewrite [xx]; note y2 idling_is "kids (p + at) kr (\j. F) (\j. F) (\j. F) (\j. F) j"; cases y2; assumption }
      have room "bay L j * 131072 + 131072 <= r (k + 1) * 8" { arith }
      unfold [yard_def]; rewrite [start_at_def, done_at_def, number_def]; conjs
      { intro; have z "owed (X j) t" { assumption }; unfold_at z [o]; absurd }
      { rewrite [cc]; apply child_waits }
      { apply unused_zero { intro; apply h4 >> arith } { arith } }
      { apply unused_zero { intro; apply h4 >> arith } { arith } } } }
  { unfold [honest_def]; exists "X 0"; exists "no_notes"; exists "0"; split { apply alone_rule1 } { intro; note y calmly "0"; cases y; have o "owed (X 0) = (\t. F)" { assumption }; have z "owed (X 0) t" { assumption }; unfold_at z [o]; absurd } }
qed
