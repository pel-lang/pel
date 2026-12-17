theorem a64_word_inverse: !sf r d v m. d < 31 ==> alim sf = m + 1 ==> v <= m ==>
  aput sf r d (anot sf v) = UPDATE r d (DIFF m v)
proof
  intro
  have dn "~(d = 31)" { arith }
  have iv "MOD v (m + 1) = v" { apply arith_mod "v" "m + 1" "0" "v" >> arith }
  have inv "m = v + DIFF m v" { apply diff_spec; assumption }
  have ov "MOD (DIFF m v) (m + 1) = DIFF m v" {
    apply arith_mod "DIFF m v" "m + 1" "0" "DIFF m v" >> arith }
  simp [aput_def, anot_def, dn, h2, diff_cancel2, iv, ov]
qed
