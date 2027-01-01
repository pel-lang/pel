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
  (!n. tame (Bhs n) <=> T) /\
  (!x. tame (Ext x) <=> T) /\
  (!x. tame (Wide x) <=> T);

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

theorem tame_wdecode: !w. tame (wdecode w)
proof
  intro; unfold [wdecode_def]
  repeat { apply tame_if { simp } }
  simp
qed

theorem tame_decode: !w. tame (decode w)
proof
  intro; unfold [decode_def]
  repeat { apply tame_if { repeat { apply tame_reg }; apply tame_movz | apply tame_wdecode | simp } }
  simp
qed

theorem tame_fetch: !h p. tame (fetch h p)
proof
  intro; unfold [fetch_def]; unfold [understood_def]; apply tame_if { apply tame_if { simp } { apply tame_decode } } { simp }
qed

theorem tame_within: !lo hi f. (!p. tame (f p)) ==> !p. tame (within lo hi f p)
proof
  intro; unfold [within_def]; apply tame_if { apply h1 } { simp }
qed

define fine (r:num -> num) (h:num -> num) = (!y. r y < WORD) /\ (!q. h q < 256);

primrec fines: (!r z c p h nf vf. fines (Mach r z c p h nf vf) <=> fine r h);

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

theorem fines_if: !b s t. fines s ==> fines t ==> fines (if b then s else t)
proof intro; cases "b:bool" >> simp qed

theorem vgo_fine: !v R r z c p h nf vf. fine r h ==> fines (vgo v R r z c p h nf vf)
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
  { intro; unfold [vgo_def]; apply fines_if
    { unfold [fines_def]; apply fine_setv { assumption }
      { intro; note t dput_small "fadd (dget r x1) (dget r x2)" "i"; arith [WORD_def] } }
    { unfold [fines_def]; assumption } }
  { intro; unfold [vgo_def]; apply fines_if
    { unfold [fines_def]; apply fine_setv { assumption }
      { intro; note t dput_small "fmul (dget r x1) (dget r x2)" "i"; arith [WORD_def] } }
    { unfold [fines_def]; assumption } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; note t dput_small "r x1" "i"; arith [WORD_def] } }
  { intro; unfold [vgo_def, fines_def]; apply fine_update { assumption }
    { apply dget_small } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; note t vb4_small "MOD (vw4 (lanes r x1) (DIV i 4) + vw4 (lanes r x2) (DIV i 4)) 4294967296" "i"; arith [WORD_def] } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; note t vb4_small "BXOR (vw4 (lanes r x1) (DIV i 4)) (vw4 (lanes r x2) (DIV i 4))" "i"; arith [WORD_def] } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; note t vb4_small "MOD (vw4 (lanes r x1) (DIV i 4) * pow2 x2) 4294967296" "i"; arith [WORD_def] } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; note t vb4_small "pow2 x2 * DIV (vw4 (lanes r x0) (DIV i 4)) (pow2 x2) + DIV (vw4 (lanes r x1) (DIV i 4)) (pow2 (DIFF 32 x2))" "i"; arith [WORD_def] } }
  { intro
    have b "!y. r y < WORD" { unfold_at h1 [fine_def]; assumption }
    unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; cases "i + x3 < 16" { simp; arith [WORD_def] } { simp; arith [WORD_def] } } }
  { intro
    have b "!y. r y < WORD" { unfold_at h1 [fine_def]; assumption }
    unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; cases "i < 8" { simp; unfold [lanes_def, slice_def]; apply b } { simp; arith [WORD_def] } } }
  { intro; unfold [vgo_def, fines_def]; apply fine_update { assumption }
    { apply hget_small } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; note t vb4_small "BAND (vw4 (lanes r x1) (DIV i 4)) (vw4 (lanes r x2) (DIV i 4))" "i"; arith [WORD_def] } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; have w255 "255 < WORD" { arith [WORD_def] }; cases "lanes r x2 i < lanes r x1 i" >> simp } }
  { intro; unfold [vgo_def, fines_def]; apply fine_setv { assumption }
    { intro; cases "i < 8"
      { have pos "0 < 256" { simp }
        note v div_mod "DIV (MOD (lanes r x1 (2 * i)) 256 + 256 * MOD (lanes r x1 (2 * i + 1)) 256) 16" "256"
        simp; arith [WORD_def] }
      { have zero "0 < WORD" { arith [WORD_def] }; simp } } }
qed

theorem alim_mod: !v sf. MOD v (alim sf) < WORD
proof
  intro
  have pos "0 < alim sf" { unfold [alim_def]; cases "sf = 0" >> simp >> arith [WORD_def] }
  have le "alim sf <= WORD" { unfold [alim_def]; cases "sf = 0" >> simp >> arith [WORD_def] }
  note d div_mod "v" "alim sf"
  arith
qed

theorem fine_aput: !sf r h d v. fine r h ==> fine (aput sf r d v) h
proof
  intro; unfold [aput_def]; cases "d = 31"
  { simp; assumption }
  { simp; apply fine_update { assumption } { apply alim_mod } }
qed

theorem fine_aputsp: !sf r h d v. fine r h ==> fine (aputsp sf r d v) h
proof intro; unfold [aputsp_def]; apply fine_update { assumption } { apply alim_mod } qed

theorem fine_link: !r h p. fine r h ==> fine (UPDATE r 30 (WADD p 4)) h
proof intro; unfold [WADD_def]; apply fine_update { assumption } { apply mod_less } qed

theorem fine_awb: !r h n am off. fine r h ==> fine (awb r n am off) h
proof
  intro; unfold [awb_def]; cases "am = 0"
  { simp; assumption }
  { simp; unfold [WADD_def]; apply fine_update { assumption } { apply mod_less } }
qed

theorem aadd_fine: !sf op s sp d x y ci r z c p h nf vf. fine r h ==> fines (aadd sf op s sp d x y ci r z c p h nf vf)
proof
  intro; unfold [aadd_def]; cases "s = 0"
  { simp; cases "sp:bool"
    { simp; apply fine_aputsp; assumption }
    { simp; apply fine_aput; assumption } }
  { simp; apply fine_aput; assumption }
qed

theorem alogic_fine: !sf opc sp d x y r z c p h nf vf. fine r h ==> fines (alogic sf opc sp d x y r z c p h nf vf)
proof
  intro; unfold [alogic_def]; cases "opc = 3"
  { simp; apply fine_aput; assumption }
  { simp; cases "sp:bool"
    { simp; apply fine_aputsp; assumption }
    { simp; apply fine_aput; assumption } }
qed

theorem amem_fine: !k kd t n a r s R W z c p h nf vf. fine r h /\ fine s h ==> fines (amem k kd t n a r s R W z c p h nf vf)
proof
  intro; unfold [amem_def]; cases "kd = 0"
  { simp; cases "aok W r n a k"
    { simp; apply fine_store; assumption }
    { simp; assumption } }
  { simp; cases "aok R r n a k"
    { simp; apply fine_aput; assumption }
    { simp; assumption } }
qed

theorem apair_fine: !k kd l t u n a r s R W z c p h nf vf. fine r h /\ fine s h ==> fines (apair k kd l t u n a r s R W z c p h nf vf)
proof
  intro; unfold [apair_def]; cases "l = 0"
  { simp; cases "aok W r n a (2 * k)"
    { simp; apply fine_store; apply fine_store; assumption }
    { simp; assumption } }
  { simp; cases "aok R r n a (2 * k)"
    { simp; apply fine_aput; apply fine_aput; assumption }
    { simp; assumption } }
qed

theorem ago_fine: !x R W r z c p h nf vf. fine r h ==> fines (ago x R W r z c p h nf vf)
proof
  apply ainstr_induct
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def]; apply aadd_fine; assumption }
  { intro; unfold [ago_def]; apply alogic_fine; assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def]; apply alogic_fine; assumption }
  { intro; unfold [ago_def]; apply aadd_fine; assumption }
  { intro; unfold [ago_def]; apply aadd_fine; assumption }
  { intro; unfold [ago_def]; apply aadd_fine; assumption }
  { intro; unfold [ago_def]; cases "aholds x5 z c nf vf" >> simp >> unfold [fines_def] >> assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_aput; assumption }
  { intro; unfold [ago_def, fines_def]; assumption }
  { intro; unfold [ago_def, fines_def]; apply fine_link; assumption }
  { intro; unfold [ago_def, fines_def]; cases "x0 = 1"
    { simp; apply fine_link; assumption }
    { simp; assumption } }
  { intro; unfold [ago_def, fines_def]; assumption }
  { intro; unfold [ago_def, fines_def]; assumption }
  { intro; unfold [ago_def]; apply amem_fine { assumption } { apply fine_awb; assumption } }
  { intro; unfold [ago_def]; apply amem_fine >> assumption }
  { intro; unfold [ago_def]; apply amem_fine >> assumption }
  { intro; unfold [ago_def]; apply apair_fine { assumption } { apply fine_awb; assumption } }
qed

theorem wset_fine: !r d g z c p h nf vf. fine r h ==> fines (wset r d g z c p h nf vf)
proof
  intro; unfold [wset_def, fines_def]; apply fine_setv { assumption }
  { intro; have pos "0 < 256" { simp }; note m div_mod "g i" "256"; arith [WORD_def] }
qed

theorem wbyte_word: !(h:num -> num) k a i. (!q. h q < 256) ==> (if i < k then h (a + i) else 0) < WORD
proof
  intro; cases "i < (k:num)"
  { simp; note t h1 "a + i"; arith [WORD_def] }
  { simp; arith [WORD_def] }
qed

theorem wmem_fine: !l k t n a R W r z c p h nf vf. fine r h ==> fines (wmem l k t n a R W r z c p h nf vf)
proof
  intro; have b "!q. h q < 256" { unfold_at h1 [fine_def]; assumption }
  unfold [wmem_def]; cases "l = 1"
  { simp; unfold [wload_def]; cases "aok R r n a k"
    { simp; apply fine_setv { assumption } { intro; apply wbyte_word; assumption } }
    { simp; assumption } }
  { simp; unfold [wstore_def]; cases "aok W r n a k"
    { simp; apply fine_store; assumption }
    { simp; assumption } }
qed

theorem wpair_fine: !l k t u n a R W r z c p h nf vf. fine r h ==> fines (wpair l k t u n a R W r z c p h nf vf)
proof
  intro; have b "!q. h q < 256" { unfold_at h1 [fine_def]; assumption }
  unfold [wpair_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)"
    { simp; apply fine_setv
      { apply fine_setv { assumption } { intro; apply wbyte_word; assumption } }
      { intro; cases "i < (k:num)" { simp; note t b "a + (k + i)"; arith [WORD_def] } { simp; arith [WORD_def] } } }
    { simp; assumption } }
  { simp; cases "aok W r n a (2 * k)"
    { simp; apply fine_store; apply fine_store; assumption }
    { simp; assumption } }
qed

theorem wmoved_fine: !l k t lane n a v R W r z c p h nf vf. v < WORD ==> fine r h ==> fines (wmoved l k t lane n a v R W r z c p h nf vf)
proof
  intro; have b "!q. h q < 256" { unfold_at h2 [fine_def]; assumption }
  unfold [wmoved_def]; cases "l = 1"
  { simp; cases "aok R r n a k"
    { simp [fines_def]; apply fine_update { apply fine_setv { assumption } { intro; apply wbyte_word; assumption } } { assumption } }
    { simp; assumption } }
  { simp; cases "aok W r n a k"
    { simp [fines_def]; apply fine_update { apply fine_store; assumption } { assumption } }
    { simp; assumption } }
qed

theorem wdealt_fine: !b g k y j (x:num -> num) i. (!i. x i < WORD) ==> wdealt b g k y j x i < WORD
proof
  intro; have all "!i. x i < WORD" { assumption }
  unfold [wdealt_def]; cases "i < (y:num)" { simp; apply all } { simp; arith [WORD_def] }
qed

theorem wdeal_fine: !b g k y t (x:num -> num) r h. (!i. x i < WORD) ==> fine r h ==> fine (wdeal b g k y t x r) h
proof
  intro; unfold [wdeal_def]
  cases "g = 1" { simp; apply fine_setv { assumption } { intro; apply wdealt_fine; assumption } } { simp
  cases "g = 2" { simp; apply fine_setv { apply fine_setv { assumption } { intro; apply wdealt_fine; assumption } } { intro; apply wdealt_fine; assumption } } { simp
  cases "g = 3" { simp; apply fine_setv { apply fine_setv { apply fine_setv { assumption } { intro; apply wdealt_fine; assumption } } { intro; apply wdealt_fine; assumption } } { intro; apply wdealt_fine; assumption } }
  { simp; apply fine_setv { apply fine_setv { apply fine_setv { apply fine_setv { assumption } { intro; apply wdealt_fine; assumption } } { intro; apply wdealt_fine; assumption } } { intro; apply wdealt_fine; assumption } } { intro; apply wdealt_fine; assumption } } } }
qed

theorem wmore_fine: !l b g k y t n a v R W r z c p h nf vf. v < WORD ==> fine r h ==> fines (wmore l b g k y t n a v R W r z c p h nf vf)
proof
  intro; have b "!q. h q < 256" { unfold_at h2 [fine_def]; assumption }
  unfold [wmore_def]; cases "l = 1"
  { simp; cases "aok R r n a (y * g)"
    { simp [fines_def]; apply fine_update { apply wdeal_fine { intro; cases "i < y * g" { simp; note t b "a + i"; arith [WORD_def] } { simp; arith [WORD_def] } } { assumption } } { assumption } }
    { simp; assumption } }
  { simp; cases "aok W r n a (y * g)"
    { simp [fines_def]; apply fine_update { apply fine_store; assumption } { assumption } }
    { simp; assumption } }
qed

theorem wpaired_fine: !l k t u n a v R W r z c p h nf vf. v < WORD ==> fine r h ==> fines (wpaired l k t u n a v R W r z c p h nf vf)
proof
  intro; have b "!q. h q < 256" { unfold_at h2 [fine_def]; assumption }
  unfold [wpaired_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)"
    { simp [fines_def]; apply fine_update { apply fine_setv
      { apply fine_setv { assumption } { intro; apply wbyte_word; assumption } }
      { intro; cases "i < (k:num)" { simp; note t b "a + (k + i)"; arith [WORD_def] } { simp; arith [WORD_def] } } } { assumption } }
    { simp; assumption } }
  { simp; cases "aok W r n a (2 * k)"
    { simp [fines_def]; apply fine_update { apply fine_store; apply fine_store; assumption } { assumption } }
    { simp; assumption } }
qed

theorem wpick_small: !g k h a j i. (!q. h q < 256) ==> wpick g k h a j i < WORD
proof intro; unfold [wpick_def]; note t h1 "a + ((DIV i k * g + j) * k + MOD i k)"; arith [WORD_def] qed

theorem wfill_fine: !g k t a h r. fine r h ==> fine (wfill g k t a h r) h
proof
  intro; have b "!q. h q < 256" { unfold_at h1 [fine_def]; assumption }
  have s "!e j i. wpick e k h a j i < WORD" { intro; apply wpick_small; assumption }
  have one "!r e d j. fine r h ==> fine (setv r d (wpick e k h a j)) h" { intro; apply fine_setv { assumption } { intro; apply s } }
  unfold [wfill_def]; cases "g = 2"
  { simp; apply one; apply one; assumption }
  { simp; cases "g = 3"
    { simp; apply one; apply one; apply one; assumption }
    { simp; apply one; apply one; apply one; apply one; assumption } }
qed

theorem wmany_fine: !l g k t n a R W r z c p h nf vf. fine r h ==> fines (wmany l g k t n a R W r z c p h nf vf)
proof
  intro; unfold [wmany_def]; cases "l = 1"
  { simp; cases "aok R r n a (16 * g)"
    { simp; apply wfill_fine; assumption }
    { simp; assumption } }
  { simp; cases "aok W r n a (16 * g)"
    { simp; apply fine_store; assumption }
    { simp; assumption } }
qed

theorem wgo_fine: !x R W r z c p h nf vf. fine r h ==> fines (wgo x R W r z c p h nf vf)
proof
  apply winstr_induct
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def, fines_def]; apply fine_aput; assumption }
  { intro; rewrite [wgo_def, fines_def]; apply fine_aput; assumption }
  { intro; rewrite [wgo_def]; apply fines_if { apply wset_fine; assumption } { rewrite [fines_def]; assumption } }
  { intro; rewrite [wgo_def]; apply fines_if { apply wset_fine; assumption } { rewrite [fines_def]; assumption } }
  { intro; rewrite [wgo_def]; apply fines_if { apply wset_fine; assumption } { rewrite [fines_def]; assumption } }
  { intro; rewrite [wgo_def]; apply fines_if { rewrite [fines_def]; assumption } { rewrite [fines_def]; assumption } }
  { intro; rewrite [wgo_def]; apply fines_if { apply wset_fine; assumption } { rewrite [fines_def]; assumption } }
  { intro; rewrite [wgo_def]; apply fines_if { rewrite [fines_def]; apply fine_aput; assumption } { rewrite [fines_def]; assumption } }
  { intro; rewrite [wgo_def]; apply wmem_fine; assumption }
  { intro; rewrite [wgo_def]; apply wmem_fine; assumption }
  { intro; rewrite [wgo_def]; apply wmem_fine; assumption }
  { intro; rewrite [wgo_def]; apply wmem_fine; assumption }
  { intro; rewrite [wgo_def]; apply wmem_fine; assumption }
  { intro; rewrite [wgo_def]; apply wmem_fine; assumption }
  { intro; rewrite [wgo_def]; apply wpair_fine; assumption }
  { intro; rewrite [wgo_def]; apply wmany_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wmoved_fine { unfold [WADD_def]; apply mod_less } { assumption } }
  { intro; rewrite [wgo_def]; apply wmoved_fine { unfold [WADD_def]; apply mod_less } { assumption } }
  { intro; rewrite [wgo_def]; apply wpaired_fine { unfold [WADD_def]; apply mod_less } { assumption } }
  { intro; rewrite [wgo_def]; apply wmore_fine { unfold [WADD_def]; apply mod_less } { assumption } }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
  { intro; rewrite [wgo_def]; apply wset_fine; assumption }
qed

theorem go_fine: !i R W r z c p h nf vf. tame i /\ fine r h ==> fines (go i R W r z c p h nf vf)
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
  { intro; unfold [go_def, fines_def]; assumption }  { intro; unfold [go_def]; apply ago_fine; assumption }
  { intro; rewrite [go_def]; apply wgo_fine; assumption }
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

primrec blen: blen End = 0 /\ (!b x. blen (Byte b x) = blen x + 1);

theorem blen_block: !b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 xs.
  blen (Byte b0 (Byte b1 (Byte b2 (Byte b3 (Byte b4 (Byte b5 (Byte b6 (Byte b7 (Byte b8 (Byte b9 (Byte b10 (Byte b11 (Byte b12 (Byte b13 (Byte b14 (Byte b15 xs)))))))))))))))) = blen xs + 16
proof intro; simp [add_assoc]; arith qed

theorem reach_here: !f R W s (P:mach -> bool). P s ==> ?u. reaches f R W s u /\ P u
proof intro; exists "s"; split { apply reaches_rule1 } { assumption } qed

primrec regs: (!r z c p h nf vf. regs (Mach r z c p h nf vf) = r);

primrec mheap: (!r z c p h nf vf. mheap (Mach r z c p h nf vf) = h);

primrec at: (!r z c p h (F:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) nf vf. at (Mach r z c p h nf vf) F <=> F r z c p h);

theorem at_reach: !f R W s v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool). reaches f R W s v /\ at v G ==> ?k z1 c1 p1 h1 nf1 vf1. reaches f R W s (Mach k z1 c1 p1 h1 nf1 vf1) /\ G k z1 c1 p1 h1
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  have g "!v. reaches f R W s v /\ at v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?k z1 c1 p1 h1 nf1 vf1. reaches f R W s (Mach k z1 c1 p1 h1 nf1 vf1) /\ G k z1 c1 p1 h1"
    { apply mach_induct; simp [at_def]; intro; exists "x0" "x1" "x2" "x3" "x4" "x5" "x6"; split >> assumption }
  apply g
qed

theorem diff_cancel: !a b. DIFF (a + b) a = b
proof intro; apply arith_diff; arith qed

theorem fwd_step: !f R W s r z c p h nf vf t.
  reaches f R W s (Mach r z c p h nf vf) ==> go (f p) R W r z c p h nf vf = t ==> reaches f R W s t
proof
  intro
  have e "go (f p) R W r z c p h nf vf = t" { assumption }
  apply reaches_trans "f" "R" "W" "s" "Mach r z c p h nf vf" { assumption }
  apply reaches_rule2
  simp [step_def, e]
  apply reaches_rule1
qed

theorem reach_from: !f R W s t (P:mach -> bool).
  reaches f R W s t ==> (?u. reaches f R W t u /\ P u) ==> ?u. reaches f R W s u /\ P u
proof
  intro
  exists "u"
  split
  { apply reaches_trans "f" "R" "W" "s" "t" >> assumption }
  { assumption }
qed

theorem room_pos: !n. 0 < room n
proof
  apply num_induct
  { rewrite [room_def]; arith }
  { intro; rewrite [room_def]; arith }
qed

theorem load_store_mod: !n h a v. load n (store n h a v) a = MOD v (room n)
proof
  apply num_induct
  { intro; rewrite [load_def, room_def]
    have pos "0 < 1" { arith }
    note d div_mod "v" "1"
    arith }
  { intro; rewrite [load_def, store_def, room_def]
    have pos "0 < 256" { simp }
    note d div_mod "v" "256"
    have rp "0 < room n" { apply room_pos }
    note d2 div_mod "DIV v 256" "room n"
    note rest h1 "UPDATE h a (MOD v 256)" "a + 1" "DIV v 256"
    have first "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = MOD v 256"
      { have o "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = UPDATE h a (MOD v 256) a"
          { apply store_outside; left; arith }
        rewrite [o, update_at] }
    rewrite [first, rest]
    have c1 "DIV (DIV v 256) (room n) * (256 * room n) = (256 * room n) * DIV (DIV v 256) (room n)" { apply arith_mult_comm }
    have c2 "256 * (room n * DIV (DIV v 256) (room n)) = (256 * room n) * DIV (DIV v 256) (room n)" { apply arith_mult_assoc }
    have e "DIV (DIV v 256) (room n) * (256 * room n) = 256 * (room n * DIV (DIV v 256) (room n))" { rewrite [c1, c2] }
    have m "MOD v (256 * room n) = MOD v 256 + 256 * MOD (DIV v 256) (room n)"
      { apply arith_mod "v" "256 * room n" "DIV (DIV v 256) (room n)" "MOD v 256 + 256 * MOD (DIV v 256) (room n)"
        { rewrite [e]; arith }
        { arith } }
    rewrite [m] }
qed

theorem storeq_hit: !h a v. v < WORD ==> load 8 (store 8 h a v) a = v
proof
  intro; rewrite [load_store_mod, room_word]; apply arith_mod "v" "WORD" "0" "v" { arith } { assumption }
qed

theorem storeq_away: !h a v p. p + 8 <= a \/ a + 8 <= p ==> load 8 (store 8 h a v) p = load 8 h p
proof
  intro; apply load_same; intro; apply store_outside
  cases h1 { left; arith } { right; arith }
qed

theorem loadq_skip: !(h:num -> num) a v p. ~(p <= a /\ a < p + 8) ==> load 8 (UPDATE h a v) p = load 8 h p
proof
  intro; apply load_same; intro; apply update_same; intro
  have both "p <= a /\ a < p + 8" { split >> arith }
  absurd
qed

theorem loadq_skip_fn: !(h:num -> num) a v p. ~(p <= a /\ a < p + 8) ==> load 8 (\y. if y = a then v else h y) p = load 8 h p
proof
  intro
  have e "(\y. if y = a then v else h y) = UPDATE h a v" { unfold [UPDATE_def]; simp }
  rewrite [e]; apply loadq_skip; assumption
qed

theorem flag_not: !c. ((if c then 0 else 1) = 0) <=> c
proof intro; cases "c" { auto } { auto } qed

theorem flag_zero: !c. ((if c then 1 else 0) = 0) <=> ~c
proof intro; cases "c" { auto } { auto } qed

theorem flag_sum: !c d. (if c then 1 else 0) + (if d then 1 else 0) < WORD
proof intro; unfold [WORD_def]; cases "c" { cases "d" { auto } { auto } } { cases "d" { auto } { auto } } qed

theorem flag_sum_lo: !c d. (if c then 1 else 0) + (if d then 0 else 1) < WORD
proof intro; unfold [WORD_def]; cases "c" { cases "d" { auto } { auto } } { cases "d" { auto } { auto } } qed

theorem flag_lo_sum: !c d. (if c then 0 else 1) + (if d then 1 else 0) < WORD
proof intro; unfold [WORD_def]; cases "c" { cases "d" { auto } { auto } } { cases "d" { auto } { auto } } qed

theorem flag_lo_lo: !c d. (if c then 0 else 1) + (if d then 0 else 1) < WORD
proof intro; unfold [WORD_def]; cases "c" { cases "d" { auto } { auto } } { cases "d" { auto } { auto } } qed

theorem flag_add_lo: !a c. a < 2 ==> a + (if c then 0 else 1) < WORD
proof intro; unfold [WORD_def]; cases "c" { auto } { auto } qed

theorem flag_add_hi: !a c. a < 2 ==> a + (if c then 1 else 0) < WORD
proof intro; unfold [WORD_def]; cases "c" { auto } { auto } qed

theorem flag_lo_add: !a c. a < 2 ==> (if c then 0 else 1) + a < WORD
proof intro; unfold [WORD_def]; cases "c" { auto } { auto } qed

theorem flag_hi_add: !a c. a < 2 ==> (if c then 1 else 0) + a < WORD
proof intro; unfold [WORD_def]; cases "c" { auto } { auto } qed

theorem flag_and: !c d. ((if c then 1 else 0) + (if d then 1 else 0) = 2) <=> (c /\ d)
proof intro; cases "c" { cases "d" { auto } { auto } } { cases "d" { auto } { auto } } qed

theorem byte_small: !r h a. fine r h ==> h a < 256
proof
  intro; unfold_at h1 [fine_def]
  have b "!q. h q < 256" { assumption }
  apply b
qed

theorem wsub_small: !a b s. a = s + b ==> a < WORD ==> WSUB a b = s
proof
  intro; unfold [WSUB_def]
  have le "b <= WORD" { arith [arith_zero_le] }
  note d diff_spec "WORD" "b"
  apply arith_mod "a + DIFF WORD b" "WORD" "1" "s" { arith } { arith }
qed

theorem wsub_diff: !a b. b <= a ==> a < WORD ==> WSUB a b = DIFF a b
proof
  intro
  apply wsub_small
  { have d "a = b + DIFF a b" { apply diff_spec; assumption }; arith }
  { assumption }
qed

theorem wadd_plus: !a b. a + b < WORD ==> WADD a b = a + b
proof intro; apply wadd_small >> { arith | assumption } qed
