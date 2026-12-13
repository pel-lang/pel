datatype xinst = XPlain xinstr | XFrame num | XSave num num | XFill num num | XCall num;

define xoff a b c d =
  (if d < 128 then 0 else 18446744069414584320) + a + 256 * b + 65536 * c + 16777216 * d;

define xextra a b c d e =
  if a = 232 /\ b < 256 /\ c < 256 /\ d < 256 /\ e < 256 then XCall (xoff b c d e) else
  if a = 72 /\ b = 131 /\ c = 236 /\ d < 128 then XFrame d else
  if (a = 72 \/ a = 76) /\ 64 <= c /\ c < 128 /\ MOD c 8 = 4 /\ d = 36 /\ e < 128 then
    (if b = 137 then XSave (8 * MOD (DIV a 4) 2 + MOD (DIV c 8) 8) e else
     if b = 139 then XFill (8 * MOD (DIV a 4) 2 + MOD (DIV c 8) 8) e else XPlain XBad) else XPlain XBad;

define xread h p =
  if xfetch h p = XBad then xextra (h p) (h (p + 1)) (h (p + 2)) (h (p + 3)) (h (p + 4))
  else XPlain (xfetch h p);

primrec xact:
  (!i R W r z c p h nf vf. xact (XPlain i) R W r z c p h nf vf = xgo i R W r z c p h nf vf) /\
  (!n R W r z c p h nf vf. xact (XFrame n) R W r z c p h nf vf =
    Mach (UPDATE r 4 (WSUB (r 4) n)) (r 4 = n) (r 4 < n) (WADD p 4) h nf vf) /\
  (!s n R W r z c p h nf vf. xact (XSave s n) R W r z c p h nf vf =
    if r 4 + n + 8 < WORD /\ (!j. j < 8 ==> W (r 4 + n + j))
    then Mach r z c (WADD p 5) (store 8 h (r 4 + n) (r s)) nf vf
    else Mach r z c p h nf vf) /\
  (!d n R W r z c p h nf vf. xact (XFill d n) R W r z c p h nf vf =
    if r 4 + n + 8 < WORD /\ (!j. j < 8 ==> R (r 4 + n + j))
    then Mach (UPDATE r d (load 8 h (r 4 + n))) z c (WADD p 5) h nf vf
    else Mach r z c p h nf vf) /\
  (!k R W r z c p h nf vf. xact (XCall k) R W r z c p h nf vf =
    if 8 <= r 4 /\ (!j. j < 8 ==> W (DIFF (r 4) 8 + j))
    then Mach (UPDATE r 4 (DIFF (r 4) 8)) z c (WADD (WADD p 5) k)
      (store 8 h (DIFF (r 4) 8) (WADD p 5)) nf vf
    else Mach r z c p h nf vf);

primrec xnext:
  (!r z c p h nf vf R W. xnext (Mach r z c p h nf vf) R W = xact (xread h p) R W r z c p h nf vf);

inductive xtrail:
  (!(R:num -> bool) (W:num -> bool) (s:mach). xtrail R W s s) /\
  (!R W s t. xtrail R W (xnext s R W) t ==> xtrail R W s t);

theorem xtrail_trans: !R W s t. xtrail R W s t ==> !u. xtrail R W t u ==> xtrail R W s u
proof
  apply xtrail_induct
  { intro; assumption }
  { intro; apply xtrail_rule2; apply h1; assumption }
qed

theorem xreaches_lift: !R W s t. xreaches R W s t ==> xtrail R W s t
proof
  apply xreaches_induct
  { intro; apply xtrail_rule1 }
  { intro; use mach_cases "s"
    unfold_at h1 [h2, xstep_def]
    rewrite [h2]
    cases "xfetch x4 x3 = XBad"
    { simp_at h1 [xgo_def]; assumption }
    { apply xtrail_rule2; simp [xnext_def, xread_def, xact_def] } }
qed

primrec xtame:
  (!d n. xtame (XMov d n) <=> T) /\
  (!d n. xtame (XAdd d n) <=> T) /\
  (xtame XRet <=> T) /\
  (xtame XBad <=> T) /\
  (!d n. xtame (XMovi d n) <=> n < WORD) /\
  (!d n. xtame (XMov64 d n) <=> n < WORD) /\
  (!d n. xtame (XCmp d n) <=> T) /\
  (!d. xtame (XJae d) <=> T) /\
  (!d. xtame (XJne d) <=> T) /\
  (!d. xtame (XJmp d) <=> T) /\
  (!d n m. xtame (XLoadb d n m) <=> T) /\
  (!d n m. xtame (XStoreb d n m) <=> T) /\
  (!d n. xtame (XAddi d n) <=> T) /\
  (!d n m. xtame (XLoadq d n m) <=> T) /\
  (!d n m. xtame (XLoad8 d n m) <=> T) /\
  (!d n m. xtame (XStore8 d n m) <=> T) /\
  (!d n. xtame (XSub d n) <=> T) /\
  (!d n. xtame (XByte d n) <=> T) /\
  (!d n. xtame (XHalf d n) <=> T) /\
  (!d n. xtame (XMov32 d n) <=> T) /\
  (!d n. xtame (XShl d n) <=> T) /\
  (!d n. xtame (XShr d n) <=> T) /\
  (!d n. xtame (XAnd d n) <=> T) /\
  (!d n. xtame (XOr d n) <=> T) /\
  (!d n. xtame (XXor d n) <=> T) /\
  (!d n. xtame (XNear d n) <=> T);

theorem xtame_if: !c x y. xtame x ==> xtame y ==> xtame (if c then x else y)
proof intro; cases "c:bool" >> simp qed

theorem xtame_decode: !a b c d e. b < 256 /\ c < 256 /\ d < 256 /\ e < 256 ==>
  xtame (xdecode a b c d e)
proof
  intro; unfold [xdecode_def]
  repeat { apply xtame_if { simp [xtame_def] } }
  apply xtame_if { unfold [xtame_def]; arith [WORD_def] }
  repeat { apply xtame_if { simp [xtame_def] } }
  apply xtame_if { apply xtame_if >> simp [xtame_def] }
  apply xtame_if { repeat { apply xtame_if { simp [xtame_def] } }; simp [xtame_def] }
  repeat { apply xtame_if { simp [xtame_def] } }
  simp [xtame_def]
qed

theorem xtame_fetch: !h p. (!q. h q < 256) ==> xtame (xfetch h p)
proof
  intro; unfold [xfetch_def]
  apply xtame_if { simp [xtame_def] }
  apply xtame_if { simp [xtame_def] }
  apply xtame_if
  { unfold [xtame_def]
    note a h1 "p + 2"; note b h1 "p + 3"; note c h1 "p + 4"; note d h1 "p + 5"
    note e h1 "p + 6"; note f h1 "p + 7"; note g h1 "p + 8"; note j h1 "p + 9"
    arith [WORD_def] }
  { apply xtame_decode >> apply h1 }
qed

theorem xread_bound: !r h a. fine r h ==> load 8 h a < WORD
proof
  intro
  have rw "load 8 h a < room 8" { apply load_less; unfold_at h1 [fine_def]; assumption }
  unfold_at rw [room_word]; assumption
qed

theorem xgo_fine: !i R W r z c p h nf vf. xtame i /\ fine r h ==> fines (xgo i R W r z c p h nf vf)
proof
  apply xinstr_induct
  { intro; have b "!y. r y < WORD" { unfold_at h2 [fine_def]; assumption }
    unfold [xgo_def, fines_def]; apply fine_update { assumption } { apply b } }
  { intro; unfold [xgo_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [xgo_def]
    cases "r 4 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 4 + j))"
    { simp; apply fine_update >> assumption }
    { simp } }
  { intro; unfold [xgo_def, fines_def]; assumption }
  { intro; unfold_at h1 [xtame_def]; unfold [xgo_def, fines_def]; apply fine_update >> assumption }
  { intro; unfold_at h1 [xtame_def]; unfold [xgo_def, fines_def]; apply fine_update >> assumption }
  { intro; unfold [xgo_def, fines_def]; assumption }
  { intro; unfold [xgo_def, fines_def]; assumption }
  { intro; unfold [xgo_def, fines_def]; assumption }
  { intro; unfold [xgo_def, fines_def]; assumption }
  { intro; have b "!q. h q < 256" { unfold_at h2 [fine_def]; assumption }
    unfold [xgo_def]; cases "(R:num -> bool) (WADD (r x1) (r x2))"
    { simp; apply fine_update { assumption } { note t b "WADD (r x1) (r x2)"; arith [WORD_def] } }
    { simp } }
  { intro; unfold [xgo_def]; cases "(W:num -> bool) (WADD (r x1) (r x2))"
    { simp; apply fine_byte { assumption } { apply mod_byte } }
    { simp } }
  { intro; unfold [xgo_def, fines_def, WADD_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [xgo_def]
    cases "WADD (r x1) (r x2) + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (WADD (r x1) (r x2) + j))"
    { simp; apply fine_update { assumption } { apply xread_bound "r"; assumption } }
    { simp } }
  { intro; unfold [xgo_def]
    cases "WADD (r x1) (8 * r x2) + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (WADD (r x1) (8 * r x2) + j))"
    { simp; apply fine_update { assumption } { apply xread_bound "r"; assumption } }
    { simp } }
  { intro; unfold [xgo_def]
    cases "WADD (r x1) (8 * r x2) + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (WADD (r x1) (8 * r x2) + j))"
    { simp; apply fine_store; assumption }
    { simp } }
  { intro; unfold [xgo_def, fines_def, WSUB_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; unfold [xgo_def, fines_def]; apply fine_update { assumption }
    { note a mod_byte "r x1"; arith [WORD_def] } }
  { intro; unfold [xgo_def, fines_def]; apply fine_update { assumption }
    { have pos "0 < 65536" { simp }; note d div_mod "r x1" "65536"; arith [WORD_def] } }
  { intro; unfold [xgo_def, fines_def]; apply fine_update { assumption }
    { have pos "0 < 4294967296" { simp }; note d div_mod "r x1" "4294967296"; arith [WORD_def] } }
  { intro; unfold [xgo_def, fines_def, WMUL_def]; apply fine_update { assumption } { apply mod_less } }
  { intro; have b "!y. r y < WORD" { unfold_at h2 [fine_def]; assumption }
    unfold [xgo_def, fines_def]; apply fine_update { assumption }
    { note pp pow2_pos "x1"; note d div_le "r x0" "pow2 x1"; note t b "x0"; arith } }
  { intro; unfold [xgo_def, fines_def]; apply fine_update { assumption } { apply band_word } }
  { intro; unfold [xgo_def, fines_def]; apply fine_update { assumption } { apply bor_word } }
  { intro; unfold [xgo_def, fines_def]; apply fine_update { assumption } { apply bxor_word } }
  { intro; unfold [xgo_def, fines_def]; assumption }
qed

theorem xreaches_fine: !R W s t. xreaches R W s t ==> fines s ==> fines t
proof
  apply xreaches_induct
  { intro; assumption }
  { intro; apply h1
    use mach_cases "s"
    unfold_at h2 [h3, fines_def]
    rewrite [h3, xstep_def]; apply xgo_fine
    { apply xtame_fetch; unfold_at h2 [fine_def]; assumption }
    { assumption } }
qed
