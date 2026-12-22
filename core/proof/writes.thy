theorem frame_packed: !writable h m n a v.
  (!q. a <= q ==> q < a + n ==> writable q) ==>
  framed writable h m ==> framed writable h (store n m a v)
proof
  intro; unfold [framed_def]; unfold_at h2 [framed_def]; intro
  have away "x < a \/ a + n <= x"
  { cases "x < a" { left; assumption }
    cases "x < a + n"
    { have yes "writable x" { apply h1 >> arith }; absurd }
    right; arith }
  have same "store n m a v x = m x" { apply store_outside; assumption }
  rewrite [same]; apply h2; assumption
qed

theorem live_packed: !n writable h m a v.
  live writable h m ==> (!q. a <= q ==> q < a + n ==> writable q) ==>
  live writable h (store n m a v)
proof
  apply num_induct
  { intro; rewrite [store_def]; assumption }
  { intro; rewrite [store_def]; apply h1
    { apply live_store
      { assumption }
      { apply h3 >> arith }
      { use div_mod "v" "256" { arith }; assumption } }
    { intro; apply h3 >> arith } }
qed

theorem packed_roundtrip: !n h a v.
  v < octet_limit n ==> load n (store n h a v) a = v
proof
  apply num_induct
  { intro; unfold_at h1 [octet_limit_def]; rewrite [load_def]; arith }
  { intro; unfold_at h2 [octet_limit_def]; rewrite [load_def, store_def]
    have pos "0 < 256" { arith }
    note d div_mod "v" "256"
    have rest "load n (store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)) (a + 1) = DIV v 256"
    { apply h1; arith }
    have low "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = UPDATE h a (MOD v 256) a"
    { apply store_outside; left; arith }
    rewrite [rest, low]; rewrite [UPDATE_def, reflexive, select_yes]; arith }
qed

theorem separate_ranges: !p n q m a x b y.
  separate p n q m ==> p <= a ==> a + x <= p + n ==> q <= b ==> b + y <= q + m ==>
  0 < x ==> 0 < y ==> a + x <= b \/ b + y <= a
proof
  intro; unfold_at h1 [separate_def]; cases h1
  { arith } { arith } { left; arith } { right; arith }
qed

theorem packed_disjoint: !n count h a v b.
  b + n <= a \/ a + count <= b ==>
  load n (store count h a v) b = load n h b
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have head "store count h a v b = h b" { apply store_outside; cases h2 { left; arith } { right; arith } }
    have tail "load n (store count h a v) (b + 1) = load n h (b + 1)"
    { apply h1; cases h2 { left; arith } { right; arith } }
    rewrite [head, tail] }
qed

theorem packed_point: !n h a v b.
  b + n <= a \/ a < b ==> load n (UPDATE h a v) b = load n h b
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have head "~(b = a)" { intro; cases h2 >> arith }
    have tail "load n (UPDATE h a v) (b + 1) = load n h (b + 1)"
    { apply h1; cases h2 { left; arith } { right; arith } }
    rewrite [tail]; rewrite [UPDATE_def, head, select_no] }
qed

theorem live_span: !writable base count h m.
  ordinary base count h ==> live writable h m ==> ordinary base count m
proof
  intro; unfold_at h1 [ordinary_def]; unfold [ordinary_def]; split { assumption }
  intro; apply live_byte "writable" "h" { assumption }
  apply h3; assumption
qed

theorem live_packed_read: !n writable h m a.
  live writable h m ==> (!x. a <= x ==> x < a + n ==> ~writable x) ==>
  load n m a = load n h a
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have same "m a = h a" { apply live_read "writable" { assumption } { apply h3 >> arith } }
    have tail "load n m (a + 1) = load n h (a + 1)"
    { apply h1 "writable" { assumption } { intro; have no "~writable x" { apply h3 >> arith }; absurd } }
    rewrite [same, tail] }
qed

theorem ordinary_packed: !base count h n a value.
  ordinary base count h ==> ordinary base count (store n h a value)
proof
  intro; apply live_span "\x. T" "base" "count" "h" { assumption }
  apply live_packed { apply live_entry } { simp }
qed

theorem ordinary_point: !base count h a value.
  ordinary base count h ==> value < 256 ==> ordinary base count (UPDATE h a value)
proof
  intro; apply live_span "\x. T" "base" "count" "h" { assumption }
  apply live_store { apply live_entry } { simp } { assumption }
qed
