primrec tame:
  (!d n. tame (Movz d n) <=> n < WORD) /\
  (!d n. tame (Mov d n) <=> T) /\
  (!d n m. tame (Add d n m) <=> T) /\
  (!d n. tame (Lsr8 d n) <=> T) /\
  (!n m. tame (Cmp n m) <=> T) /\
  (!d. tame (CsetEq d) <=> T) /\
  (!d. tame (CsetLo d) <=> T) /\
  (!t n m. tame (Ldrb t n m) <=> T) /\
  (!t n m. tame (Strb t n m) <=> T) /\
  (!n m. tame (Cbz n m) <=> T) /\
  (!n. tame (Branch n) <=> T) /\
  (tame Ret <=> T) /\
  (tame Undefined <=> T) /\
  (!d n i. tame (Addi d n i) <=> T) /\
  (!d n i. tame (Subi d n i) <=> T) /\
  (!n. tame (Bne n) <=> T) /\
  (!n. tame (Blo n) <=> T) /\
  (!v. tame (Vector v) <=> T) /\
  (!d n m. tame (Mul d n m) <=> T) /\
  (!i. tame (Subsp i) <=> T) /\
  (!i. tame (Addsp i) <=> T) /\
  (!t i. tame (Strx t i) <=> T) /\
  (!t i. tame (Ldrx t i) <=> T) /\
  (!d n. tame (Adr d n) <=> T) /\
  (!n. tame (Blr n) <=> T) /\
  (!d n m. tame (Sub d n m) <=> T) /\
  (!d n m. tame (Udiv d n m) <=> T) /\
  (!d n m. tame (Andx d n m) <=> T) /\
  (!d n m. tame (Orr d n m) <=> T) /\
  (!d n m. tame (Eor d n m) <=> T) /\
  (!d i. tame (Spadd d i) <=> T) /\
  (!t n m. tame (Ldrq t n m) <=> T) /\
  (!t n m. tame (Strq t n m) <=> T) /\
  (!n. tame (Bhs n) <=> T);

theorem tame_reg: !n i. tame i ==> tame (reg n i)
proof intro; unfold [reg_def]; cases "n = 31" >> simp qed

theorem tame_if: !c x y. tame x ==> tame y ==> tame (if c then x else y)
proof intro; cases "c:bool" >> simp qed

theorem mod_less: !a. MOD a WORD < WORD
proof
  intro
  have pos "0 < WORD" { arith [WORD_def] }
  note d div_mod "a" "WORD"
  arith
qed

theorem mod_byte: !a. MOD a 256 < 256
proof
  intro
  have pos "0 < 256" { arith }
  note d div_mod "a" "256"
  arith
qed

theorem tame_movz: !d n. tame (Movz d (MOD n 65536))
proof
  intro; unfold [tame_def]
  have pos "0 < 65536" { simp }
  note d div_mod "n" "65536"
  arith [WORD_def]
qed

theorem tame_decode: !w. tame (decode w)
proof
  intro; unfold [decode_def]
  repeat { apply tame_if { repeat { apply tame_reg }; apply tame_movz | simp } }
  simp
qed

theorem tame_fetch: !h p. tame (fetch h p)
proof
  intro; unfold [fetch_def]; apply tame_if { apply tame_decode } { simp }
qed

theorem tame_within: !lo hi f. (!p. tame (f p)) ==> !p. tame (within lo hi f p)
proof
  intro; unfold [within_def]; apply tame_if { apply h1 } { simp }
qed

define fine (r:num -> num) (h:num -> num) = (!y. r y < WORD) /\ (!q. h q < 256);

primrec fines: (!r z c p h. fines (Mach r z c p h) <=> fine r h);

theorem fine_update: !r h d v. fine r h /\ v < WORD ==> fine (UPDATE r d v) h
proof
  intro; unfold_at h1 [fine_def]; unfold [fine_def, UPDATE_def]; split
  { intro; cases "y = (d:num)" >> simp }
  { assumption }
qed

theorem fine_byte: !r h d v. fine r h /\ v < 256 ==> fine r (UPDATE h d v)
proof
  intro; unfold_at h1 [fine_def]; unfold [fine_def, UPDATE_def]; split
  { assumption }
  { intro; cases "q = (d:num)" >> simp }
qed

theorem fine_setv: !r h d f. fine r h /\ (!i. f i < WORD) ==> fine (setv r d f) h
proof
  intro; unfold_at h1 [fine_def]; unfold [fine_def, setv_def, splice_def]; split
  { intro; cases "64 + 16 * d <= y /\ y < 64 + 16 * d + 16" >> simp }
  { assumption }
qed

theorem fine_store: !n r h a v. fine r h ==> fine r (store n h a v)
proof
  apply num_induct
  { intro; rewrite [store_def]; assumption }
  { intro; rewrite [store_def]; apply h1; apply fine_byte
    { assumption }
    { have pos "0 < 256" { simp }
      note d div_mod "v" "256"
      arith } }
qed

theorem room_exists: ?g. g 0 = 1 /\ (!n. g (SUC n) = 256 * g n)
proof
  use num_rec "1" "\(m:num) (n:num). 256 * m"
  exists "g"; simp
qed

specify room_def room room_exists;

theorem room_word: room 8 = WORD
proof
  have step "!n m. n = SUC m ==> room n = 256 * room m" { intro; rewrite [h1, room_def] }
  have a0 "room 0 = 1" { rewrite [room_def] }
  have a1 "room 1 = 256 * room 0" { apply step; arith }
  have a2 "room 2 = 256 * room 1" { apply step; arith }
  have a3 "room 3 = 256 * room 2" { apply step; arith }
  have a4 "room 4 = 256 * room 3" { apply step; arith }
  have a5 "room 5 = 256 * room 4" { apply step; arith }
  have a6 "room 6 = 256 * room 5" { apply step; arith }
  have a7 "room 7 = 256 * room 6" { apply step; arith }
  have a8 "room 8 = 256 * room 7" { apply step; arith }
  rewrite [a8, a7, a6, a5, a4, a3, a2, a1, a0, WORD_def]; simp
qed

theorem load_less: !n h a. (!q. h q < 256) ==> load n h a < room n
proof
  apply num_induct
  { intro; rewrite [load_def, room_def]; simp }
  { intro; rewrite [load_def, room_def]
    note t h1 "h" "a + 1"
    note b h2 "a"
    arith }
qed

theorem load_store: !n h a v. v < room n ==> load n (store n h a v) a = v
proof
  apply num_induct
  { intro; unfold_at h1 [room_def]; rewrite [load_def]; arith }
  { intro; unfold_at h2 [room_def]; rewrite [load_def, store_def]
    have pos "0 < 256" { simp }
    note d div_mod "v" "256"
    have small "DIV v 256 < room n" { arith }
    note rest h1 "UPDATE h a (MOD v 256)" "a + 1" "DIV v 256"
    have first "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = MOD v 256"
      { have o "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = UPDATE h a (MOD v 256) a"
          { apply store_outside; left; arith }
        rewrite [o, update_at] }
    rewrite [first, rest]; arith }
qed

theorem fine_flag: !r h d c x y. fine r h /\ x < WORD /\ y < WORD ==>
  fine (UPDATE r d (if c then x else y)) h
proof intro; apply fine_update { assumption } { cases "c:bool" >> simp } qed

theorem min_less: !a b m. a < m ==> MIN a b < m
proof
  intro; unfold [MIN_def]; cases "a <= (b:num)"
  { simp }
  { simp; arith }
qed

theorem vgo_fine: !v R r z c p h. fine r h ==> fines (vgo v R r z c p h)
proof
  have w255 "255 < WORD" { arith [WORD_def] }
  have w0 "0 < WORD" { arith [WORD_def] }
  apply vinstr_induct
  { intro
    have b "!q. h q < 256" { unfold_at h1 [fine_def]; assumption }
    unfold [vgo_def]
    cases "!i. i < x0 ==> (R:num -> bool) (WADD (WADD (r x2) (r x3)) i)"
    { simp; apply fine_setv { assumption }
      { intro; cases "i < (x0:num)"
        { simp; note t b "WADD (WADD (r x2) (r x3)) i"; arith [WORD_def] }
        { simp } } }
    { simp } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; cases "lanes r x1 i = lanes r x2 i" >> simp } }
  { intro
    have b "!y. r y < WORD" { unfold_at h1 [fine_def]; assumption }
    unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; apply min_less; unfold [lanes_def, slice_def]; apply b } }
  { intro
    have b "!y. r y < WORD" { unfold_at h1 [fine_def]; assumption }
    unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; cases "i = 0"
      { simp [MINV_def]; apply min_less; unfold [lanes_def, slice_def]; apply b }
      { simp } } }
  { intro
    have b "!y. r y < WORD" { unfold_at h1 [fine_def]; assumption }
    unfold [vgo_def, fines_def]; apply fine_update { assumption }
    { unfold [lanes_def, slice_def]; apply b } }
qed

theorem go_fine: !i R W r z c p h. tame i /\ fine r h ==> fines (go i R W r z c p h)
proof
  have w1 "1 < WORD" { arith [WORD_def] }
  have w0 "0 < WORD" { arith [WORD_def] }
  apply instr_induct
  { intro; unfold_at h1 [tame_def]; unfold [go_def, fines_def]; apply fine_update >> assumption }
  { intro; have b "!y. r y < WORD" { unfold_at h2 [fine_def]; assumption }
    unfold [go_def, fines_def]; apply fine_update { assumption } { apply b } }
  { intro; unfold [go_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; have b "!y. r y < WORD" { unfold_at h2 [fine_def]; assumption }
    unfold [go_def, fines_def]; apply fine_update { assumption }
    { have pos "0 < 256" { simp }
      note d div_mod "r x1" "256"; note t b "x1"; arith } }
  { intro; unfold [go_def, fines_def]; assumption }
  { intro; unfold [go_def, fines_def]; apply fine_flag >> assumption }
  { intro; unfold [go_def, fines_def]; apply fine_flag >> assumption }
  { intro; have b "!q. h q < 256" { unfold_at h2 [fine_def]; assumption }
    unfold [go_def]; cases "(R:num -> bool) (WADD (r x1) (r x2))"
    { simp; apply fine_update { assumption } { note t b "WADD (r x1) (r x2)"; arith [WORD_def] } }
    { simp } }
  { intro; unfold [go_def]; cases "(W:num -> bool) (WADD (r x1) (r x2))"
    { simp; apply fine_byte { assumption }
      { have pos "0 < 256" { simp }
        note d div_mod "r x0" "256"; arith } }
    { simp } }
  { intro; unfold [go_def, fines_def]; assumption }
  { intro; unfold [go_def, fines_def]; assumption }
  { intro; unfold [go_def, fines_def]; assumption }
  { intro; unfold [go_def, fines_def]; assumption }
  { intro; unfold [go_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [go_def, fines_def, WSUB_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [go_def, fines_def]; assumption }
  { intro; unfold [go_def, fines_def]; assumption }
  { intro; unfold [go_def]; apply vgo_fine; assumption }
  { intro; unfold [go_def, fines_def, WMUL_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [go_def, fines_def, WSUB_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [go_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [go_def]
    cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r 31 + x1 + j))"
    { simp; apply fine_store; assumption }
    { simp } }
  { intro; have b "!q. h q < 256" { unfold_at h2 [fine_def]; assumption }
    unfold [go_def]
    cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 31 + x1 + j))"
    { simp; apply fine_update { assumption }
      { have rw "load 8 h (r 31 + x1) < room 8" { apply load_less; assumption }
        unfold_at rw [room_word]; assumption } }
    { simp } }
  { intro; unfold [go_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [go_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [go_def, fines_def, WSUB_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; have b "!y. r y < WORD" { unfold_at h2 [fine_def]; assumption }
    unfold [go_def, fines_def]; apply fine_update { assumption } { apply wdiv_less; apply b } }
  { intro; unfold [go_def, fines_def]; apply fine_update { assumption } { apply band_word } }
  { intro; unfold [go_def, fines_def]; apply fine_update { assumption } { apply bor_word } }
  { intro; unfold [go_def, fines_def]; apply fine_update { assumption } { apply bxor_word } }
  { intro; unfold [go_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; have b "!q. h q < 256" { unfold_at h2 [fine_def]; assumption }
    unfold [go_def]
    cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r x1 + 8 * r x2 + j))"
    { simp; apply fine_update { assumption }
      { have rw "load 8 h (r x1 + 8 * r x2) < room 8" { apply load_less; assumption }
        unfold_at rw [room_word]; assumption } }
    { simp } }
  { intro; unfold [go_def]
    cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r x1 + 8 * r x2 + j))"
    { simp; apply fine_store; assumption }
    { simp } }
  { intro; unfold [go_def, fines_def]; assumption }
qed

theorem reaches_fine: !f R W s t. reaches f R W s t ==> (!p. tame (f p)) /\ fines s ==> fines t
proof
  apply reaches_induct
  { intro; assumption }
  { intro; apply h1
    { assumption }
    { use mach_cases "s"
      unfold_at h3 [h4, fines_def]
      rewrite [h4, step_def]; apply go_fine { apply h2 } { assumption } } }
qed
