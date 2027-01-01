theorem pack_gate_eq_zero: !off f R W post p skip emit x chosen.
  f p = Ext (Cbr 1 1 8 off) ==> WADD p off = skip ==> WADD p 4 = emit ==>
  x < 256 ==> (chosen = (x = 0)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; unfold [pack_gate_def]; intro
  apply filled_test "8" "x" "if chosen then emit else skip" "off"
    { assumption } { arith } { assumption } { unfold [WORD_def]; arith }
    { rewrite [h5, h2, h3] }
  cases "chosen:bool"
  { simp [h9]; apply h7; assumption }
  { simp [h9]; apply h8; assumption }
qed

theorem pack_gate_cmp: !k off q op f R W post p skip emit x chosen.
  f p = Ext (AddI 1 1 1 31 8 k) ==> WADD p 4 = q ==>
  f q = op ==> WADD q off = skip ==> WADD q 4 = emit ==>
  x < 256 ==> k < 256 ==>
  (!v m nf vf. go op R W v (x = k) (k <= x) q m nf vf =
    Mach v (x = k) (k <= x) (if chosen then WADD q 4 else WADD q off) m nf vf) ==>
  pack_gate f R W post p skip emit x chosen
proof
  intro; unfold [pack_gate_def]; intro
  apply compare_small "k" "8" "x" "q"
    { assumption } { assumption } { unfold [WORD_def]; arith } { arith } { assumption }
  intro; apply enter "op" { assumption }; rewrite [h8, h4, h5]
  cases "chosen:bool"
  { simp [h12]; apply h10; assumption }
  { simp [h12]; apply h11; assumption }
qed

theorem pack_gate_eq: !k off q f R W post p skip emit x chosen.
  f p = Ext (AddI 1 1 1 31 8 k) ==> WADD p 4 = q ==>
  f q = Bne off ==> WADD q off = skip ==> WADD q 4 = emit ==>
  x < 256 ==> k < 256 ==> (chosen = (x = k)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; apply pack_gate_cmp "k" "off" "q" "Bne off" >> { assumption | { intro; rewrite [go_def, h8] } }
qed

theorem pack_gate_ne: !k off q f R W post p skip emit x chosen.
  f p = Ext (AddI 1 1 1 31 8 k) ==> WADD p 4 = q ==>
  f q = Ext (Bcond 0 off) ==> WADD q off = skip ==> WADD q 4 = emit ==>
  x < 256 ==> k < 256 ==> (chosen = ~(x = k)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; apply pack_gate_cmp "k" "off" "q" "Ext (Bcond 0 off)" >> { assumption | { intro; cases "x = k" >> simp [go_def, ago_def, aholds_def, h8, h9] } }
qed

theorem pack_gate_lo: !k off q f R W post p skip emit x chosen.
  f p = Ext (AddI 1 1 1 31 8 k) ==> WADD p 4 = q ==>
  f q = Bhs off ==> WADD q off = skip ==> WADD q 4 = emit ==>
  x < 256 ==> k < 256 ==> (chosen = (x < k)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; apply pack_gate_cmp "k" "off" "q" "Bhs off"
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  cases "x < k"
  { have lt "~(k <= x)" { arith }; simp [go_def, h8, h9, lt] }
  { have ge "k <= x" { arith }; simp [go_def, h8, h9, ge] }
qed

theorem pack_gate_above: !x k. (k <= x /\ ~(x = k)) = (k < x)
proof
  intro; split
  { intro; cases h1; arith }
  { intro; split >> arith }
qed

theorem pack_gate_ls: !k off q f R W post p skip emit x chosen.
  f p = Ext (AddI 1 1 1 31 8 k) ==> WADD p 4 = q ==>
  f q = Ext (Bcond 8 off) ==> WADD q off = skip ==> WADD q 4 = emit ==>
  x < 256 ==> k < 256 ==> (chosen = (x <= k)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; apply pack_gate_cmp "k" "off" "q" "Ext (Bcond 8 off)"
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  cases "k < x"
  { have no "~(x <= k)" { arith }; simp [go_def, ago_def, aholds_def, h8, pack_gate_above, h9, no] }
  { have yes "x <= k" { arith }; simp [go_def, ago_def, aholds_def, h8, pack_gate_above, h9, yes] }
qed

theorem pack_gate_hi: !k off q f R W post p skip emit x chosen.
  f p = Ext (AddI 1 1 1 31 8 k) ==> WADD p 4 = q ==>
  f q = Ext (Bcond 9 off) ==> WADD q off = skip ==> WADD q 4 = emit ==>
  x < 256 ==> k < 256 ==> (chosen = (k < x)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; apply pack_gate_cmp "k" "off" "q" "Ext (Bcond 9 off)"
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  cases "k < x" >> simp [go_def, ago_def, aholds_def, h8, pack_gate_above, h9]
qed

theorem pack_gate_hs: !k off q f R W post p skip emit x chosen.
  f p = Ext (AddI 1 1 1 31 8 k) ==> WADD p 4 = q ==>
  f q = Blo off ==> WADD q off = skip ==> WADD q 4 = emit ==>
  x < 256 ==> k < 256 ==> (chosen = (k <= x)) ==> pack_gate f R W post p skip emit x chosen
proof
  intro; apply pack_gate_cmp "k" "off" "q" "Blo off" >> { assumption | { intro; rewrite [go_def, h8] } }
qed
