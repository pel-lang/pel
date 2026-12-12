theorem xword_loaded: !x (mem:num -> num) (mem1:num -> num) p.
  loaded x mem p /\ (!q. p <= q /\ q < p + blen x ==> mem1 q = mem q) ==> loaded x mem1 p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  { intro
    have ld "loaded (Byte x0 x1) mem p" { assumption }
    unfold_at ld [loaded_def]
    have same "!q. p <= q /\ q < p + blen (Byte x0 x1) ==> (mem1:num -> num) q = mem q" { assumption }
    unfold_at same [blen_def]
    have same2 "!q. p <= q /\ q < p + (blen x1 + 1) ==> (mem1:num -> num) q = mem q" { assumption }
    unfold [loaded_def]; split
    { have e "(mem1:num -> num) p = mem p" { apply same2 >> arith }; rewrite [e]; assumption }
    { apply h1 "mem" "mem1" "p + 1" { assumption } { intro; apply same2 >> arith } } }
qed

theorem xword_preserve: !h a v b n.
  (!j. j < 8 ==> ~(b <= a + j /\ a + j < b + n)) ==>
  !q. b <= q /\ q < b + n ==> store 8 h a v q = h q
proof
  intro
  apply store_outside
  cases "q < a"
  { left; assumption }
  { right; cases "a + 8 <= q"
    { assumption }
    { have neq "~(b <= a + DIFF q a /\ a + DIFF q a < b + n)" { apply h1; diffs; arith }
      have bad "b <= a + DIFF q a /\ a + DIFF q a < b + n" { split >> { diffs; arith } }
      absurd } }
qed

theorem xword_bytes: !(g:num -> num) a v m.
  (!j. g j < 256) /\ store 8 g a v = m ==> !j. m j < 256
proof
  intro
  have initial "fine (\i. 0) g" { unfold [fine_def]; split { intro; arith [WORD_def] } { assumption } }
  have final "fine (\i. 0) (store 8 g a v)" { apply fine_store; assumption }
  have change "store 8 g a v = m" { assumption }
  unfold_at final [change, fine_def]
  have good "!i. (m:num -> num) i < 256" { assumption }
  apply good
qed

theorem xword_view: !g b n i v. v < WORD ==>
  sq_of n (\j. load 8 (store 8 g (b + 8 * i) v) (b + 8 * j)) =
  sq_put (sq_of n (\j. load 8 g (b + 8 * j))) i v
proof
  intro; apply sq_ext
  { simp }
  { have eq "word_fit v = v" { apply word_fit_small; assumption }
    simp [sq_put_def, storeq_read, eq] }
qed

theorem xword_read: !g b i v m.
  v < WORD /\ store 8 g (b + 8 * i) v = m ==>
  !j. load 8 m (b + 8 * j) = (if j = i then v else load 8 g (b + 8 * j))
proof
  intro
  have same "m = store 8 g (b + 8 * i) v" { rewrite [h2]; simp }
  have eq "word_fit v = v" { apply word_fit_small; assumption }
  rewrite [same, storeq_read, eq]
qed

theorem xword_update: !bytes p h g r b n i v.
  loaded bytes g p /\ load 8 g (r 4) = load 8 h (r 4) /\
  (!j. ~(r b <= j /\ j < r b + 8 * n) ==> g j = h j) /\
  i < n /\ v < WORD /\
  (!j. j < 8 ==> ~(p <= r b + 8 * i + j /\ r b + 8 * i + j < p + blen bytes)) /\
  (!j. j < 8 ==> ~(r 4 <= r b + 8 * i + j /\ r b + 8 * i + j < r 4 + 8)) ==>
  ?m. store 8 g (r b + 8 * i) v = m /\ loaded bytes m p /\
      load 8 m (r 4) = load 8 h (r 4) /\
      (!j. ~(r b <= j /\ j < r b + 8 * n) ==> m j = h j) /\
      sq_of n (\j. load 8 m (r b + 8 * j)) =
      sq_put (sq_of n (\j. load 8 g (r b + 8 * j))) i v
proof
  intro
  exists "store 8 g (r b + 8 * i) v"
  conjs
  { simp }
  { apply xword_loaded "bytes" "g" { assumption } { apply xword_preserve; assumption } }
  { have eq "load 8 (store 8 g (r b + 8 * i) v) (r 4) = load 8 g (r 4)"
      { apply load_same; apply xword_preserve; assumption }
    rewrite [eq]; assumption }
  { intro
    have eq "store 8 g (r b + 8 * i) v j = g j" { apply storeq_frame "g" "r b" "n" >> assumption }
    rewrite [eq]; apply h3; assumption }
  { apply xword_view; assumption }
qed

theorem xword_bound: !(g:num -> num) a. (!j. g j < 256) ==> load 8 g a < WORD
proof
  intro
  have bound "load 8 g a < room 8" { apply load_less; assumption }
  unfold_at bound [room_word]; assumption
qed

theorem xword_access: !b n i p k s (W:num -> bool).
  (!q. b <= q /\ q < b + 8 * n ==> W q /\ ~(p <= q /\ q < p + k) /\ ~(s <= q /\ q < s + 8)) /\
  i < n ==>
  (!j. j < 8 ==> W (b + 8 * i + j)) /\
  (!j. j < 8 ==> ~(p <= b + 8 * i + j /\ b + 8 * i + j < p + k)) /\
  (!j. j < 8 ==> ~(s <= b + 8 * i + j /\ b + 8 * i + j < s + 8))
proof
  intro
  have writes "!j. j < 8 ==> W (b + 8 * i + j) /\ ~(p <= b + 8 * i + j /\ b + 8 * i + j < p + k) /\ ~(s <= b + 8 * i + j /\ b + 8 * i + j < s + 8)"
    { intro; apply h1 >> arith }
  conjs >> { intro1; take "small"; use writes "j"; assumption }
qed
