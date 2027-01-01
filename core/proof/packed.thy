theorem packed_bytes: !w b0 b1 b2 b3 b4 b5 b6 b7.
  w = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))))) ==>
  b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  !i. i < 8 ==> vbyte w i = (if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else if i = 3 then b3
    else if i = 4 then b4 else if i = 5 then b5 else if i = 6 then b6 else b7)
proof
  intro
  have read "!g. w = load 8 g 0 ==> (!j. j < 8 ==> g j < 256) ==> vbyte w i = g i"
  { intro
    have e "MOD (DIV (load 8 g 0) (octet_limit i)) 256 = g (0 + i)"
    { apply load_digit { assumption } { intro; rewrite [arith_add_0l]; apply h12; assumption } }
    unfold_at e [arith_add_0l]; unfold [vbyte_def]; rewrite [h11]; assumption }
  apply read "\j. if j = 0 then b0 else if j = 1 then b1 else if j = 2 then b2 else if j = 3 then b3 else if j = 4 then b4 else if j = 5 then b5 else if j = 6 then b6 else b7"
  { rewrite [h1, spread8]; simp }
  { intro
    have at "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { apply below_eight; assumption }
    cases at >> { simp [h12]; assumption } }
qed

theorem packed_high: !w. w < 18446744073709551616 ==> lane_at 3 (lane_spread 3 w 0 0) 1 0 = w
proof
  intro
  have e "lane_at 3 (lane_spread 3 w 0 0) 1 0 = MOD w 18446744073709551616"
  { apply at_spread "3" "8" "18446744073709551616" { apply pow2_three } { simp [pow2_64] } { arith } }
  rewrite [e]; arith
qed
