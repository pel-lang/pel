theorem bulk_repeat_mask: amask 1 0 0 48 = 72340172838076673
proof simp [amask_def, arep_def, alim_def, WORD_def, aesize_def, arot_def, pow2_num] qed

theorem bulk_repeat_unit: BOR 0 72340172838076673 = 72340172838076673
proof
  have rep "BOR (72340172838076673 * pow2 0) 0 = 72340172838076673 * pow2 0 + 0" {
    apply bor_disjoint; simp [pow2_num]
  }
  have sym "BOR 0 72340172838076673 = BOR 72340172838076673 0" { apply bor_comm }
  unfold_at rep [pow2_zero]
  arith
qed

theorem bulk_repeat_load [simp]: !r d z c p h nf vf.
  alogic 1 1 T d (aget 1 r 31) (amask 1 0 0 48) r z c p h nf vf =
  Mach (UPDATE r d 72340172838076673) z c (WADD p 4) h nf vf
proof
  intro; simp [alogic_def, aget_def, aputsp_def, alim_def, bulk_repeat_mask, alog_def, bulk_repeat_unit, WORD_def]
qed

theorem bulk_repeat_byte: !v. MOD (MOD v WORD) 256 = MOD v 256
proof
  intro
  have first "v = WORD * DIV v WORD + MOD v WORD /\ MOD v WORD < WORD" {
    apply div_mod; arith [WORD_def] }
  have second "MOD v WORD = 256 * DIV (MOD v WORD) 256 + MOD (MOD v WORD) 256 /\ MOD (MOD v WORD) 256 < 256" {
    apply div_mod; arith }
  have tail "!q. WORD * q = 18446744073709551616 * q" { intro; unfold [WORD_def]; arith }
  have x "MOD v 256 = MOD (MOD v WORD) 256" {
    apply arith_mod "v" "256" "72057594037927936 * DIV v WORD + DIV (MOD v WORD) 256" "MOD (MOD v WORD) 256" {
      note sz tail "DIV v WORD"; cases first; cases second; arith } { cases second; assumption } }
  arith
qed

theorem bulk_repeat_div: !a. DIV a 1 = a
proof intro; apply arith_div "a" "1" "a" "0" >> arith qed

theorem bulk_repeat_low [simp]: !r d n R W z c p h nf vf. d < 31 ==> n < 31 ==>
  go (Low d n 8) R W r z c p h nf vf =
  Mach (UPDATE r d (MOD (r n) 256)) z c (WADD p 4) h nf vf
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have lo "MOD (MOD (r n) 256) WORD = MOD (r n) 256" {
    have pair "r n = 256 * DIV (r n) 256 + MOD (r n) 256 /\ MOD (r n) 256 < 256" {
      apply div_mod; arith }
    apply arith_mod "MOD (r n) 256" "WORD" "0" "MOD (r n) 256" >> { cases pair; arith [WORD_def] } }
  have one "!x. x * 1 = x" { intro; arith }
  simp [one, Low_def, go_def, ago_def, aput_def, aget_def, abfm_def, abfk_def, abfpos_def, abfsrc_def, afield_def,
        alim_def, dn, nn, pow2_num, bulk_repeat_div, bulk_repeat_byte, lo]
qed

theorem bulk_repeat_value: !v. v < 256 ==>
  v * 72340172838076673 = v + 256 * (v + 256 * (v + 256 * (v + 256 * (v + 256 * (v + 256 * (v + 256 * v))))))
proof intro; arith qed
