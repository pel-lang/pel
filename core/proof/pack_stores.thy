theorem pack_unread: !edit h p n keep f m i k j.
  pack_state edit h p n keep f m i k ==> i <= j ==> j < n ==> m (p + j) = h (p + j)
proof intro; unfold_at h1 [pack_state_def]; apply h6 { assumption } { left; assumption } qed

theorem pack_lane_digit: !v c d.
  d < 8 ==> vbyte (vlane 8 v c) d = vbyte v (8 * c + d)
proof
  intro
  have digit "MOD (DIV (load 8 (vbyte v) (8 * c)) (octet_limit d)) 256 = vbyte v (8 * c + d)"
  { apply load_digit { assumption } { intro; apply vbyte_small } }
  unfold [vlane_def]; rewrite [vbyte_def, digit]
qed

theorem pack_advance8: !f keep n i j.
  pack_rank f keep n ==> i + 8 <= n ==> j <= 8 ==>
  f i + DIFF (f (i + j)) (f i) = f (i + j) /\ DIFF (f (i + j)) (f i) <= j
proof
  intro
  have span "f i <= f (i + j) /\ f (i + j) + i <= f i + (i + j)"
  { apply pack_bounds "i + j" "f" "keep" "n" { assumption } { arith } { arith } }
  cases span; split >> { diffs; arith }
qed

theorem pack_store8: !edit h p n keep f m i b w.
  pack_rank f keep n ==> pack_state edit h p n keep f m i (f i) ==>
  i + 8 <= b ==> b <= n ==> f b + 8 <= f n ==>
  (!j. j < 8 ==> keep (i + j) ==> vbyte w (DIFF (f (i + j)) (f i)) = edit (h (p + i + j))) ==>
  pack_state edit h p n keep f (store 8 m (p + f i) w) (i + 8) (f (i + 8))
proof
  intro
  apply pack_rounded "edit" "h" "p" "n" "keep" "f" "m" "i" "f i" "8" "b"
  { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro
    have pos "i + DIFF j i = j" { diffs; arith }
    have at "p + i + DIFF j i = p + j" { diffs; arith }
    have sel "vbyte w (DIFF (f (i + DIFF j i)) (f i)) = edit (h (p + i + DIFF j i))"
    { apply h6 { diffs; arith } { rewrite [pos]; assumption } }
    have span "f i + DIFF (f (i + DIFF j i)) (f i) = f (i + DIFF j i) /\ DIFF (f (i + DIFF j i)) (f i) <= DIFF j i"
    { apply pack_advance8 "f" "keep" "n" "i" "DIFF j i" { assumption } { arith } { diffs; arith } }
    unfold_at span [pos]
    have address "p + f j = p + f i + DIFF (f j) (f i)" { arith }
    have digit "store 8 m (p + f i) w (p + f i + DIFF (f j) (f i)) = MOD (DIV w (octet_limit (DIFF (f j) (f i)))) 256"
    { apply store_byte; diffs; arith }
    have old "m (p + j) = h (p + j)" { apply pack_unread "edit" "h" "p" "n" "keep" "f" "m" "i" "f i" { assumption } { assumption } { arith } }
    unfold_at sel [pos, at, vbyte_def]; rewrite [old, address, digit]; assumption }
  { intro; apply store_outside; assumption }
qed

theorem pack_stores_exists: ?g.
  (!(m:num -> num) (p:num) (i:num) (f:num -> num) (w:num -> num). g 0 m p i f w = m) /\
  (!t m p i f w. g (SUC t) m p i f w = store 8 (g t m p i f w) (p + f (i + 8 * t)) (w t))
proof
  use num_rec "\(m:num -> num) (p:num) (i:num) (f:num -> num) (w:num -> num). m" "\(g:(num -> num) -> num -> num -> (num -> num) -> (num -> num) -> num -> num) (t:num) m p i f w. store 8 (g m p i f w) (p + f (i + 8 * t)) (w t)"
  exists "g"; split >> intro >> simp
qed

specify pack_stores_def pack_stores pack_stores_exists;

theorem pack_stores_state: !edit count h p len keep f m i b w.
  pack_rank f keep len ==> pack_state edit h p len keep f m i (f i) ==>
  i + 8 * count <= b ==> b <= len ==> f b + 8 <= f len ==>
  (!t j. t < count ==> j < 8 ==> keep (i + 8 * t + j) ==>
    vbyte (w t) (DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = edit (h (p + i + 8 * t + j))) ==>
  pack_state edit h p len keep f (pack_stores count m p i f w) (i + 8 * count) (f (i + 8 * count))
proof
  intro1; apply num_induct
  { intro; rewrite [pack_stores_def, add_zero]; assumption }
  { intro
    have before "pack_state edit h p len keep f (pack_stores n m p i f w) (i + 8 * n) (f (i + 8 * n))"
    { apply h1 "h" "p" "len" "keep" "f" "m" "i" "b" "w"
      { assumption } { assumption } { arith } { assumption } { assumption }
      { intro; apply h7 >> { assumption | arith } } }
    have next "i + 8 * SUC n = i + 8 * n + 8" { arith }
    rewrite [pack_stores_def, next]
    apply pack_store8 "edit" "h" "p" "len" "keep" "f" "pack_stores n m p i f w" "i + 8 * n" "b"
    { assumption } { assumption } { arith } { assumption } { assumption }
    { intro; have src "p + (i + 8 * n) + j = p + i + 8 * n + j" { arith }
      rewrite [src]; apply h7 >> { assumption | arith } } }
qed

theorem pack_stores_outside: !count m p i f w q.
  (!t. t < count ==> q < p + f (i + 8 * t) \/ p + f (i + 8 * t) + 8 <= q) ==>
  pack_stores count m p i f w q = m q
proof
  apply num_induct
  { intro; rewrite [pack_stores_def] }
  { intro
    have prior "pack_stores n m p i f w q = m q"
    { apply h1; intro; apply h2; arith }
    have last "store 8 (pack_stores n m p i f w) (p + f (i + 8 * n)) (w n) q = pack_stores n m p i f w q"
    { apply store_outside; apply h2; arith }
    rewrite [pack_stores_def, last, prior] }
qed

theorem pack_store64: !edit h p n keep f m i k w.
  pack_rank f keep n ==> pack_state edit h p n keep f m i k ==>
  i + 64 <= n ==> f (i + 64) + 8 <= f n ==>
  (!t j. t < 8 ==> j < 8 ==> keep (i + 8 * t + j) ==>
    vbyte (w t) (DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = edit (h (p + i + 8 * t + j))) ==>
  pack_state edit h p n keep f (pack_stores 8 m p i f w) (i + 64) (f (i + 64)) /\
  (!q. q < p + k \/ p + f (i + 56) + 8 <= q ==> pack_stores 8 m p i f w q = m q)
proof
  intro; have start "k = f i" { unfold_at h2 [pack_state_def]; assumption }
  split
  { unfold_at h2 [start]
    have done "pack_state edit h p n keep f (pack_stores 8 m p i f w) (i + 8 * 8) (f (i + 8 * 8))"
    { apply pack_stores_state "edit" "8" "h" "p" "n" "keep" "f" "m" "i" "i + 64" "w"
      { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }
    simp_at done []; assumption }
  { intro; apply pack_stores_outside; intro
    have lower "f i <= f (i + 8 * t) /\ f (i + 8 * t) + i <= f i + (i + 8 * t)"
    { apply pack_bounds "i + 8 * t" "f" "keep" "n" { assumption } { arith } { arith } }
    have upper "f (i + 8 * t) <= f (i + 56) /\ f (i + 56) + (i + 8 * t) <= f (i + 8 * t) + (i + 56)"
    { apply pack_bounds "i + 56" "f" "keep" "n" { assumption } { arith } { arith } }
    cases lower; cases upper; cases h6 { left; arith } { right; arith } }
qed

define pack_words (v:num -> num) t = vlane 8 (v (DIV t 2)) (MOD t 2);

theorem pack_vectors64: !edit h p n keep f m i k v.
  pack_rank f keep n ==> pack_state edit h p n keep f m i k ==>
  i + 64 <= n ==> f (i + 64) + 8 <= f n ==>
  (!t j. t < 8 ==> j < 8 ==> keep (i + 8 * t + j) ==>
    vbyte (v (DIV t 2)) (8 * MOD t 2 + DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = edit (h (p + i + 8 * t + j))) ==>
  pack_state edit h p n keep f (pack_stores 8 m p i f (pack_words v)) (i + 64) (f (i + 64)) /\
  (!q. q < p + k \/ p + f (i + 56) + 8 <= q ==> pack_stores 8 m p i f (pack_words v) q = m q)
proof
  intro; apply pack_store64 { assumption } { assumption } { assumption } { assumption }
  intro
  have bound "f (i + 8 * t) + DIFF (f (i + 8 * t + j)) (f (i + 8 * t)) = f (i + 8 * t + j) /\ DIFF (f (i + 8 * t + j)) (f (i + 8 * t)) <= j"
  { apply pack_advance8 "f" "keep" "n" { assumption } { arith } { arith } }
  cases bound
  have digit "vbyte (vlane 8 (v (DIV t 2)) (MOD t 2)) (DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = vbyte (v (DIV t 2)) (8 * MOD t 2 + DIFF (f (i + 8 * t + j)) (f (i + 8 * t)))"
  { apply pack_lane_digit; arith }
  rewrite [pack_words_def, digit]; apply h5 >> assumption
qed

theorem pack_stores_step: !t m p i f w.
  pack_stores (t + 1) m p i f w = store 8 (pack_stores t m p i f w) (p + f (i + 8 * t)) (w t)
proof intro; have next "t + 1 = SUC t" { arith }; rewrite [next, pack_stores_def] qed

theorem pack_stores_eight: !m p i f w.
  pack_stores 8 m p i f w =
  store 8 (store 8 (store 8 (store 8
    (store 8 (store 8 (store 8 (store 8 m (p + f i) (w 0))
      (p + f (i + 8)) (w 1)) (p + f (i + 16)) (w 2)) (p + f (i + 24)) (w 3))
    (p + f (i + 32)) (w 4)) (p + f (i + 40)) (w 5)) (p + f (i + 48)) (w 6)) (p + f (i + 56)) (w 7)
proof
  intro
  note s0 pack_stores_step "0"; simp_at s0 []
  note s1 pack_stores_step "1"; simp_at s1 []
  note s2 pack_stores_step "2"; simp_at s2 []
  note s3 pack_stores_step "3"; simp_at s3 []
  note s4 pack_stores_step "4"; simp_at s4 []
  note s5 pack_stores_step "5"; simp_at s5 []
  note s6 pack_stores_step "6"; simp_at s6 []
  note s7 pack_stores_step "7"; simp_at s7 []
  simp [pack_stores_def]
qed

define pack_store_pair (m:num -> num) a (v:num -> num) t =
  store 16 (store 16 m a (v t)) (a + 16) (v (t + 1));

define pack_store_pairs (m:num -> num) a v =
  pack_store_pair (pack_store_pair m a v 0) (a + 32) v 2;

theorem pack_pair_outside: !m a v t q.
  q < a \/ a + 32 <= q ==> pack_store_pair m a v t q = m q
proof
  intro
  have first "store 16 m a (v t) q = m q" { apply store_outside; cases h1 { left; arith } { right; arith } }
  have second "store 16 (store 16 m a (v t)) (a + 16) (v (t + 1)) q = store 16 m a (v t) q"
  { apply store_outside; cases h1 { left; arith } { right; arith } }
  rewrite [pack_store_pair_def, second, first]
qed

theorem pack_pairs_outside: !m a v q.
  q < a \/ a + 64 <= q ==> pack_store_pairs m a v q = m q
proof
  intro
  have first "pack_store_pair m a v 0 q = m q" { apply pack_pair_outside; cases h1 { left; arith } { right; arith } }
  have second "pack_store_pair (pack_store_pair m a v 0) (a + 32) v 2 q = pack_store_pair m a v 0 q"
  { apply pack_pair_outside; cases h1 { left; arith } { right; arith } }
  rewrite [pack_store_pairs_def, second, first]
qed

theorem pack_pair_digit: !m a v b t j.
  t < 2 ==> j < 16 ==> pack_store_pair m a v b (a + 16 * t + j) = vbyte (v (b + t)) j
proof
  intro; unfold [pack_store_pair_def, vbyte_def]
  cases "t = 0"
  { have at "a + 16 * t + j = a + j" { arith }
    have which "b + t = b" { arith }
    have second "store 16 (store 16 m a (v b)) (a + 16) (v (b + 1)) (a + j) = store 16 m a (v b) (a + j)"
    { apply store_outside; left; arith }
    rewrite [at, which, second]; apply store_byte; assumption }
  { have at "a + 16 * t + j = a + 16 + j" { arith }
    have which "b + t = b + 1" { arith }
    rewrite [at, which]; apply store_byte; assumption }
qed

theorem pack_pairs_digit: !m a v t j.
  t < 4 ==> j < 16 ==> pack_store_pairs m a v (a + 16 * t + j) = vbyte (v t) j
proof
  intro; unfold [pack_store_pairs_def]
  cases "t < 2"
  { have second "pack_store_pair (pack_store_pair m a v 0) (a + 32) v 2 (a + 16 * t + j) = pack_store_pair m a v 0 (a + 16 * t + j)"
    { apply pack_pair_outside; left; arith }
    have first "pack_store_pair m a v 0 (a + 16 * t + j) = vbyte (v (0 + t)) j"
    { apply pack_pair_digit >> assumption }
    have which "0 + t = t" { arith }
    rewrite [second, first, which] }
  { have at "a + 16 * t + j = a + 32 + 16 * DIFF t 2 + j" { diffs; arith }
    have which "2 + DIFF t 2 = t" { diffs; arith }
    have second "pack_store_pair (pack_store_pair m a v 0) (a + 32) v 2 (a + 32 + 16 * DIFF t 2 + j) = vbyte (v (2 + DIFF t 2)) j"
    { apply pack_pair_digit { diffs; arith } { assumption } }
    rewrite [at, second, which] }
qed

theorem pack_full_rank: !f keep n i k j.
  pack_rank f keep n ==> k = f i ==> i + 64 <= n ==> f (i + 64) = k + 64 ==>
  i <= j ==> j < i + 64 ==> f j + i = k + j
proof
  intro
  have left "f i <= f j /\ f j + i <= f i + j" { apply pack_bounds "j" "f" "keep" "n" >> { assumption | arith } }
  have right "f j <= f (i + 64) /\ f (i + 64) + j <= f j + (i + 64)"
  { apply pack_bounds "i + 64" "f" "keep" "n" >> { assumption | arith } }
  cases left; cases right; arith
qed

theorem pack_full64: !edit h p n keep f m i k v.
  pack_rank f keep n ==> pack_state edit h p n keep f m i k ==>
  i + 64 <= n ==> f (i + 64) = k + 64 ==>
  (!t j. t < 4 ==> j < 16 ==> vbyte (v t) j = edit (h (p + i + 16 * t + j))) ==>
  pack_state edit h p n keep f (pack_store_pairs m (p + k) v) (i + 64) (k + 64) /\
  (!q. q < p + k \/ p + k + 64 <= q ==> pack_store_pairs m (p + k) v q = m q)
proof
  intro
  have start "k = f i" { unfold_at h2 [pack_state_def]; assumption }
  have less "f i <= i" { apply pack_limit "f" "keep" "n" { assumption } { arith } }
  have end "f (i + 64) <= f n /\ f n + (i + 64) <= f (i + 64) + n"
  { apply pack_bounds "n" "f" "keep" "n" >> { assumption | arith } }
  have outside "!q. q < p + k \/ p + k + 64 <= q ==> pack_store_pairs m (p + k) v q = m q"
  { intro; apply pack_pairs_outside; assumption }
  split
  { have next "k + 64 = f (i + 64)" { arith }; rewrite [next]; cases end
    apply pack_tile "edit" "h" "p" "n" "keep" "f" "m" "i" "k" "64" "64"
    { assumption } { assumption } { assumption } { arith } { arith } { arith }
    { intro
      have rank "f j + i = k + j" { apply pack_full_rank "f" "keep" "n" >> assumption }
      have dst "p + f j = p + k + 16 * DIV (DIFF j i) 16 + MOD (DIFF j i) 16" { diffs; arith }
      have src "p + i + 16 * DIV (DIFF j i) 16 + MOD (DIFF j i) 16 = p + j" { diffs; arith }
      have byte "pack_store_pairs m (p + k) v (p + k + 16 * DIV (DIFF j i) 16 + MOD (DIFF j i) 16) = vbyte (v (DIV (DIFF j i) 16)) (MOD (DIFF j i) 16)"
      { apply pack_pairs_digit >> { diffs; arith } }
      have value "vbyte (v (DIV (DIFF j i) 16)) (MOD (DIFF j i) 16) = edit (h (p + i + 16 * DIV (DIFF j i) 16 + MOD (DIFF j i) 16))"
      { apply h5 >> { diffs; arith } }
      have old "m (p + j) = h (p + j)" { apply pack_unread "edit" "h" "p" "n" "keep" "f" "m" "i" "k" >> { assumption | arith } }
      rewrite [old, dst, byte, value, src] }
    { assumption } }
  { assumption }
qed

theorem pack_window16: !a h p i t j.
  (!r. r < 64 ==> a (p + i + r) = h (p + i + r)) ==>
  (!r. r < 64 ==> h (p + i + r) < 256) ==> t < 4 ==> j < 16 ==>
  vbyte (load 16 a (p + i + 16 * t)) j = h (p + i + 16 * t + j)
proof
  intro
  have digit "MOD (DIV (load 16 a (p + i + 16 * t)) (octet_limit j)) 256 = a (p + i + 16 * t + j)"
  { apply load_digit { assumption }
    { intro
      have at "p + i + 16 * t + i' = p + i + (16 * t + i')" { arith }
      have same "a (p + i + (16 * t + i')) = h (p + i + (16 * t + i'))" { apply h1; arith }
      rewrite [at, same]; apply h2; arith } }
  have at "p + i + 16 * t + j = p + i + (16 * t + j)" { arith }
  rewrite [vbyte_def, digit, at]; apply h1; arith
qed

theorem pack_unread64: !edit h p n keep f m i k.
  pack_state edit h p n keep f m i k ==> i + 64 <= n ==>
  !r. r < 64 ==> m (p + i + r) = h (p + i + r)
proof
  intro; have at "p + i + r = p + (i + r)" { arith }; rewrite [at]
  apply pack_unread "edit" "h" "p" "n" "keep" "f" "m" "i" "k" { assumption } { arith } { arith }
qed

theorem pack_read16: !edit h p n keep f m i k t j.
  pack_state edit h p n keep f m i k ==> i + 64 <= n ==>
  (!r. r < 64 ==> h (p + i + r) < 256) ==> t < 4 ==> j < 16 ==>
  vbyte (load 16 m (p + i + 16 * t)) j = h (p + i + 16 * t + j)
proof
  intro; apply pack_window16
  { apply pack_unread64 "edit" "h" "p" "n" "keep" "f" "m" "i" "k" >> assumption }
  { assumption } { assumption } { assumption }
qed

theorem pack_full64_loads: !edit h p n keep f m i k v.
  pack_rank f keep n ==> pack_state edit h p n keep f m i k ==>
  i + 64 <= n ==> f (i + 64) = k + 64 ==>
  (!r. r < 64 ==> h (p + i + r) < 256) ==>
  (!t. t < 4 ==> v t = load 16 (\j. edit (m j)) (p + i + 16 * t)) ==>
  (!x. x < 256 ==> edit x < 256) ==>
  pack_state edit h p n keep f (pack_store_pairs m (p + k) v) (i + 64) (k + 64) /\
  (!q. q < p + k \/ p + k + 64 <= q ==> pack_store_pairs m (p + k) v q = m q)
proof
  intro; apply pack_full64 { assumption } { assumption } { assumption } { assumption }
  intro; have word "v t = load 16 (\j. edit (m j)) (p + i + 16 * t)" { apply h6; assumption }
  rewrite [word]; apply pack_window16 "\j. edit (m j)" "\j. edit (h j)"
  { intro
    have same "m (p + i + r) = h (p + i + r)"
    { apply pack_unread64 "edit" "h" "p" "n" "keep" "f" "m" "i" "k" >> assumption }
    rewrite [same] }
  { intro; apply h7; apply h5; assumption }
  { assumption } { assumption }
qed
