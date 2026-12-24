define manned f act (J:pool -> (num -> bool) -> (num -> num) -> bool) Q b k (r:num -> num) =
  (filed r /\ ?d1 d2 ds df RP WP kr kz kc kn kv. hall f act Q d1 d2 ds df b (DIV k 16384) kr /\ camp b (DIV k 16384) RP WP /\ J = tent b (DIV k 16384) (kids Q kr kz kc kn kv) RP WP);

theorem manned_same: !f act J Q b k r c m q. manned f act J Q b k r ==> filed q ==> c = b ==> m = k ==> manned f act J Q c m q
proof intro; unfold_at h1 [manned_def]; rewrite [h3, h4]; unfold [manned_def]; split { assumption } { exists "d1"; exists "d2"; exists "ds"; exists "df"; exists "RP"; exists "WP"; exists "kr"; exists "kz"; exists "kc"; exists "kn"; exists "kv"; conjs >> assumption } qed

theorem filed_same: !(r:num -> num) q. filed r ==> q 15 < WORD ==> q 30 < WORD ==> (!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> q j = r j) ==> filed q
proof
  intro; unfold_at h1 [filed_def]; have old "!j. 15 <= j ==> j <= 23 ==> (r:num -> num) j < WORD" { assumption }; have same "!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> q j = r j" { assumption }
  unfold [filed_def]; conjs
  { intro; by_cases "j = 15" { have e "j = 15" { assumption }; rewrite [e]; assumption } { have e "q j = r j" { apply same { arith } { intro; have s "scratch j" { assumption }; unfold_at s [scratch_def]; arith } { arith } { arith } }; rewrite [e]; apply old >> assumption } }
  { have e "q 29 = r 29" { apply same { arith } { simp [scratch_def] } { arith } { arith } }; rewrite [e]; assumption }
  { assumption }
qed

theorem weaves_pure: !f act J R W s P. returns f R W s P ==> weaves f act J R W s P
proof intro; apply pass_w "P" { assumption } { intro; apply leave_w; assumption } qed

theorem act_here: !lo hi h door q a b c d w. loaded (Byte a (Byte b (Byte c (Byte d End)))) h q ==> aligned q ==> lo <= q ==> q + 4 <= hi ==> order (word a b c d) = w ==> text_act lo hi h door q = w
proof
  intro; unfold_at h1 [loaded_def, add_assoc]; simp_at h1 []; cases h1; unfold [text_act_def]
  have r "lo <= q /\ q + 4 <= hi" { split >> assumption }; have e1 "aligned q" { assumption }
  have a0 "h q = a" { assumption }; have a1 "h (q + 1) = b" { assumption }; have a2 "h (q + 2) = c" { assumption }; have a3 "h (q + 3) = d" { assumption }; have e7 "order (word a b c d) = w" { assumption }
  rewrite [r, e1, cond_true, a0, a1, a2, a3, e7] >> simp
qed

theorem act_beyond: !lo hi h door q. (q < lo \/ hi <= q) ==> text_act lo hi h door q = door q
proof intro; unfold [text_act_def]; have n "~(lo <= q /\ q + 4 <= hi)" { intro; cases h1 >> arith }; simp [n] qed

theorem door_at: !p a d k. d + a + k = WORD ==> k <= p ==> p + a < WORD ==> WADD (p + a) d = DIFF p k
proof
  intro; unfold [WADD_def]; have e "p = k + DIFF p k" { apply arith_diff_ge; assumption }
  apply arith_mod "p + a + d" "WORD" "1" "DIFF p k" >> arith
qed

theorem load_byte_word: !h a. (!j. j < 8 ==> h (a + j) < 256) ==> load 8 h a < WORD
proof
  intro; have k "load 8 h a < octet_limit 8" { apply packed_bound; assumption }; have w "octet_limit 8 = WORD" { apply octet_limit_word }; unfold_at k [w]; assumption
qed

theorem room_word: !b k h. ordinary b (k * 8) h ==> 0 < DIV k 16384 ==> load 8 h (b + 256) < WORD
proof
  intro; unfold_at h1 [ordinary_def]; have d "k = 16384 * DIV k 16384 + MOD k 16384 /\ MOD k 16384 < 16384" { apply div_mod; arith }; cases d
  apply load_byte_word; intro; have g "h (b + (256 + j)) < 256" { apply h3; arith }; have e "b + (256 + j) = b + 256 + j" { arith }; unfold_at g [e]; assumption
qed

define crew_here f act p = (?d1 d2 ds df. p + 288 < WORD /\ crew_open f p /\ crew_give f d1 p /\ crew_own f p /\ crew_take f d2 p /\ crew_close f p /\ crew_kid f p /\
  act (p + 116) = Last 8 T 1 9 /\ act (p + 192) = First 8 1 8 9 /\ act (p + 228) = First 8 1 8 1 /\ act (p + 280) = Last 8 T 0 9 /\
  WADD (p + 96) d1 = ds /\ WADD (p + 172) d2 = df /\ act ds = Call steady T 8192 /\ act df = Call steady T 8192);

theorem hall_from: !f act p b L kr. decent f act ==> crew_here f act p ==> (!j. 0 < j ==> kid_state b L p kr act j) ==> ?d1 d2 ds df. hall f act p d1 d2 ds df b L kr
proof
  intro; unfold_at h2 [crew_here_def]; cases h2; exists "d1"; exists "d2"; exists "ds"; exists "df"; unfold [hall_def]; conjs >> assumption
qed

define launched image R W RP WP (door:num -> act) (r:num -> num) p (g:num -> num) k =
  (aligned p /\ 8 <= p /\ loaded image g p /\ p + extent image < WORD /\ untouched WP p (p + extent image) /\
   (!x. byte_in (r k) (r (k + 1) * 8) x ==> x < p \/ p + extent image <= x) /\
   (r 30 < p \/ p + extent image <= r 30) /\ door (r 30) = Rest /\ door (DIFF p 8) = Call steady T 8192 /\ door (DIFF p 4) = Call steady T 8192 /\
   filed r /\ camp (r k) (DIV (r (k + 1)) 16384) RP WP /\ covers RP R /\ covers WP W /\ (!x. r k + 256 <= x ==> x < r k + 264 ==> ~W x));

define conforms_crew at k (grant:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) (effect:(num -> num) -> (num -> num) -> mach -> bool) image =
  !R W RP WP Rd Wr door kr kz kc kn kv r z c p g nf vf h X M n y Y N e.
    launched image R W RP WP door r p g k ==> grant R W r g ==>
    (!j. 0 < j ==> kid_state (r k) (DIV (r (k + 1)) 16384) (p + at) kr (text_act p (p + extent image) g door) j) ==>
    opening (text_act p (p + extent image) g door) (yard (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) Rd Wr RP WP) (polls (within p (p + extent image) (fetch g)) (idle_kid (p + at) kr kz kc kn kv)) h M n y X (Mach r z c p g nf vf) ==>
    honest (within p (p + extent image) (fetch g)) (text_act p (p + extent image) g door) h 0 (X 0) M n ==>
    late (within p (p + extent image) (fetch g)) (text_act p (p + extent image) g door) h (1 + DIFF WORD 1 * DIV (r (k + 1)) 16384) X M n Y N e ==>
    (!i. i < 1 + DIFF WORD 1 * DIV (r (k + 1)) 16384 ==>
      fenced (within p (p + extent image) (fetch g)) (text_act p (p + extent image) g door) RP WP (room_words (r k) (DIV (r (k + 1)) 16384)) (core (Y i))) /\
    sole (within p (p + extent image) (fetch g)) (text_act p (p + extent image) g door) (room_words (r k) (DIV (r (k + 1)) 16384)) (room_starts (r k) (DIV (r (k + 1)) 16384)) (1 + DIFF WORD 1 * DIV (r (k + 1)) 16384) Y N e /\
    (text_act p (p + extent image) g door (counter (core (Y 0))) = Rest ==>
      ?v. effect r g v /\ shed v = shed (core (Y 0)) /\ !q. own RP WP q ==> newest N h e q = memory v q);

theorem crew_image: !at k grant effect image n. extent image = n ==>
  (!p g door. aligned p ==> 8 <= p ==> loaded image g p ==> p + n < WORD ==> door (DIFF p 8) = Call steady T 8192 ==> door (DIFF p 4) = Call steady T 8192 ==> crew_here (within p (p + n) (fetch g)) (text_act p (p + n) g door) (p + at)) ==>
  (!act J R W r z c p g nf vf. aligned p ==> loaded image g p ==> p + n < WORD ==> grant R W r g ==> manned (within p (p + n) (fetch g)) act J (p + at) (r k) (r (k + 1)) r ==> weaves (within p (p + n) (fetch g)) act J R W (Mach r z c p g nf vf) (effect r g)) ==>
  (!r g t. effect r g t ==> counter t = r 30) ==>
  (!R W r g. grant R W r g ==> ordinary (r k) (r (k + 1) * 8) g) ==>
  conforms_crew at k grant effect image
proof
  intro; have en "extent image = n" { assumption }; unfold [conforms_crew_def]; intro
  have be "launched image R W RP WP door r p g k" { assumption }; unfold_at be [launched_def, en]
  have ks "!j. 0 < j ==> kid_state (r k) (DIV (r (k + 1)) 16384) (p + at) kr (text_act p (p + extent image) g door) j" { assumption }; unfold_at ks [en]
  have op "opening (text_act p (p + extent image) g door) (yard (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) Rd Wr RP WP) (polls (within p (p + extent image) (fetch g)) (idle_kid (p + at) kr kz kc kn kv)) h M n' y X (Mach r z c p g nf vf)" { assumption }; unfold_at op [en]
  have ho "honest (within p (p + extent image) (fetch g)) (text_act p (p + extent image) g door) h 0 (X 0) M n'" { assumption }; unfold_at ho [en]
  have la "late (within p (p + extent image) (fetch g)) (text_act p (p + extent image) g door) h (1 + DIFF WORD 1 * DIV (r (k + 1)) 16384) X M n' Y N e" { assumption }; unfold_at la [en]
  rewrite [en]
  have al "grant R W r g" { assumption }
  obtain "?f. f = within p (p + n) (fetch g)" { exists "within p (p + n) (fetch g)"; simp }
  obtain "?act. act = text_act p (p + n) g door" { exists "text_act p (p + n) g door"; simp }
  have ef "f = within p (p + n) (fetch g)" { assumption }; have ea "act = text_act p (p + n) g door" { assumption }
  have dc "decent f act" { rewrite [ef, ea]; apply text_decent }
  have ch "crew_here f act (p + at)" { rewrite [ef, ea]; apply h2 >> assumption }
  have ha "?d1 d2 ds df. hall f act (p + at) d1 d2 ds df (r k) (DIV (r (k + 1)) 16384) kr" { apply hall_from { assumption } { assumption } { rewrite [ea]; assumption } }; cases ha
  have ma "manned f act (tent (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) RP WP) (p + at) (r k) (r (k + 1)) r"
  { unfold [manned_def]; split { assumption } { exists "d1"; exists "d2"; exists "ds"; exists "df"; exists "RP"; exists "WP"; exists "kr"; exists "kz"; exists "kc"; exists "kn"; exists "kv"; conjs { assumption } { assumption } { simp } } }
  have gu "guards (tent (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) RP WP) R W" { apply tent_guard { assumption } { assumption } { intro; have y "!x. r k + 256 <= x ==> x < r k + 264 ==> ~W x" { assumption }; have z "~W x" { apply y >> assumption }; absurd } }
  have we "weaves f act (tent (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) RP WP) R W (Mach r z c p g nf vf) (effect r g)"
  { have y "manned (within p (p + n) (fetch g)) act (tent (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) RP WP) (p + at) (r k) (r (k + 1)) r" { have z "manned f act (tent (r k) (DIV (r (k + 1)) 16384) (kids (p + at) kr kz kc kn kv) RP WP) (p + at) (r k) (r (k + 1)) r" { assumption }; unfold_at z [ef]; assumption }; rewrite [ef]; apply h3 >> assumption }
  have goal "(!i. i < 1 + DIFF WORD 1 * DIV (r (k + 1)) 16384 ==> fenced f act RP WP (room_words (r k) (DIV (r (k + 1)) 16384)) (core (Y i))) /\ sole f act (room_words (r k) (DIV (r (k + 1)) 16384)) (room_starts (r k) (DIV (r (k + 1)) 16384)) (1 + DIFF WORD 1 * DIV (r (k + 1)) 16384) Y N e /\ (act (counter (core (Y 0))) = Rest ==> ?v. effect r g v /\ shed v = shed (core (Y 0)) /\ !q. own RP WP q ==> newest N h e q = memory v q)"
  { apply threads_run "f" "act" "p + at" "d1" "d2" "ds" "df" "r k" "DIV (r (k + 1)) 16384" "Rd" "Wr" "RP" "WP" "kr" "kz" "kc" "kn" "kv" "R" "W" "effect r g" "h" "X" "M" "n'" "y" "Y" "N" "e" "Mach r z c p g nf vf" { assumption } { assumption } { assumption } { assumption }
  { intro; have cn "counter t = r 30" { apply h4 "r" "g"; assumption }; rewrite [cn, ea]; have b "text_act p (p + n) g door (r 30) = door (r 30)" { apply act_beyond; assumption }; rewrite [b]; assumption }
  { intro; rewrite [memory_def]; apply room_word "r k" "r (k + 1)" "g" { apply h5 "R" "W"; assumption } { assumption } }
  { rewrite [ef, ea]; assumption } { rewrite [ef, ea]; assumption } { rewrite [ef, ea]; assumption } }
  unfold_at goal [ef, ea]; conjs >> assumption
qed
