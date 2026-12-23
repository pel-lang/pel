define put (h:num -> num) a v = UPDATE h a v;

theorem store_form: !t n m R W (r:num -> num) z c p (h:num -> num) nf vf.
  go (Strb t n m) R W r z c p h nf vf =
    (if W (WADD (r n) (r m))
     then Mach r z c (WADD p 4) (put h (WADD (r n) (r m)) (MOD (r t) 256)) nf vf
     else Mach r z c p h nf vf)
proof intro; rewrite [go_def, put_def] qed

theorem live_put: !allowed h m i v.
  live allowed h m ==> allowed i ==> v < 256 ==> live allowed h (put m i v)
proof intro; rewrite [put_def]; apply live_store >> assumption qed

theorem put_put_same: !p h i j v. i = j ==> put h (p + i) v (p + j) = v
proof intro; rewrite [put_def, UPDATE_def, h1, reflexive, select_yes] qed

theorem put_put_else: !p h i j v. ~(i = j) ==> put h (p + i) v (p + j) = h (p + j)
proof
  intro; have away "~(p + j = p + i)" { intro; have no "i = j" { arith }; absurd }
  rewrite [put_def, UPDATE_def, away, select_no]
qed

theorem put_put_below: !p h i j v. j + 1 <= i ==> put h (p + i) v (p + j) = h (p + j)
proof intro; apply put_put_else; arith qed
theorem put_put_above: !p h i j v. i + 1 <= j ==> put h (p + i) v (p + j) = h (p + j)
proof intro; apply put_put_else; arith qed

theorem put_put_left: !p n q m h i j v.
  separate p n q m ==> i + 1 <= n ==> j + 1 <= m ==> put h (p + i) v (q + j) = h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "1" "q + j" "1"
  have sides "p + i + 1 <= q + j \/ q + j + 1 <= p + i" { apply gap >> { assumption | arith } }
  have away "~(q + j = p + i)" { cases sides >> arith }
  rewrite [put_def, UPDATE_def, away, select_no]
qed
theorem put_put_right: !p n q m h i j v.
  separate q m p n ==> i + 1 <= n ==> j + 1 <= m ==> put h (p + i) v (q + j) = h (q + j)
proof
  intro; apply put_put_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption }
qed

theorem put_load_below: !p h i j v k. j + k <= i ==> load k (put h (p + i) v) (p + j) = load k h (p + j)
proof intro; rewrite [put_def]; apply packed_point; left; arith qed
theorem put_load_above: !p h i j v k. i + 1 <= j ==> load k (put h (p + i) v) (p + j) = load k h (p + j)
proof intro; rewrite [put_def]; apply packed_point; right; arith qed
theorem put_load_left: !p n q m h i j v k.
  separate p n q m ==> i + 1 <= n ==> j + k <= m ==> 0 < k ==>
  load k (put h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "1" "q + j" "k"
  have sides "p + i + 1 <= q + j \/ q + j + k <= p + i" { apply gap >> { assumption | arith } }
  rewrite [put_def]; apply packed_point; cases sides { right; arith } { left; arith }
qed
theorem put_load_right: !p n q m h i j v k.
  separate q m p n ==> i + 1 <= n ==> j + k <= m ==> 0 < k ==>
  load k (put h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; apply put_load_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption } { assumption }
qed

theorem store_load_same: !p h i j v k. i = j ==> v < octet_limit k ==> load k (store k h (p + i) v) (p + j) = v
proof intro; rewrite [h1]; apply packed_roundtrip; assumption qed
theorem store_load_below: !p h i j v n k. j + k <= i ==> load k (store n h (p + i) v) (p + j) = load k h (p + j)
proof intro; apply packed_disjoint; left; arith qed
theorem store_load_above: !p h i j v n k. i + n <= j ==> load k (store n h (p + i) v) (p + j) = load k h (p + j)
proof intro; apply packed_disjoint; right; arith qed
theorem store_load_left: !p n q m h i j v s k.
  separate p n q m ==> i + s <= n ==> j + k <= m ==> 0 < s ==> 0 < k ==>
  load k (store s h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "s" "q + j" "k"
  have sides "p + i + s <= q + j \/ q + j + k <= p + i" { apply gap >> { assumption | arith } }
  apply packed_disjoint; cases sides { right; arith } { left; arith }
qed
theorem store_load_right: !p n q m h i j v s k.
  separate q m p n ==> i + s <= n ==> j + k <= m ==> 0 < s ==> 0 < k ==>
  load k (store s h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; apply store_load_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption } { assumption } { assumption }
qed

theorem store_put_below: !p h i j v n. j + 1 <= i ==> store n h (p + i) v (p + j) = h (p + j)
proof intro; apply store_outside; left; arith qed
theorem store_put_above: !p h i j v n. i + n <= j ==> store n h (p + i) v (p + j) = h (p + j)
proof intro; apply store_outside; right; arith qed
theorem store_put_left: !p n q m h i j v s.
  separate p n q m ==> i + s <= n ==> j + 1 <= m ==> 0 < s ==>
  store s h (p + i) v (q + j) = h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "s" "q + j" "1"
  have sides "p + i + s <= q + j \/ q + j + 1 <= p + i" { apply gap >> { assumption | arith } }
  apply store_outside; cases sides { right; arith } { left; arith }
qed
theorem store_put_right: !p n q m h i j v s.
  separate q m p n ==> i + s <= n ==> j + 1 <= m ==> 0 < s ==>
  store s h (p + i) v (q + j) = h (q + j)
proof
  intro; apply store_put_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption } { assumption }
qed

theorem load_match: !n m w a b.
  (!j. j < n ==> m (a + j) = w (b + j)) ==> load n m a = load n w b
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have first "m a = w b" { have raw "m (a + 0) = w (b + 0)" { apply h2; arith }; unfold_at raw [add_zero]; assumption }
    have rest "load n m (a + 1) = load n w (b + 1)"
    { apply h1; intro
      have step "m (a + (j + 1)) = w (b + (j + 1))" { apply h2; arith }
      have left "a + 1 + j = a + (j + 1)" { arith }
      have right "b + 1 + j = b + (j + 1)" { arith }
      rewrite [left, right]; assumption }
    rewrite [first, rest] }
qed

theorem count_up: !P. P 0 ==> (!n. P n ==> P (n + 1)) ==> !n. P n
proof
  intro1; intro1; intro1; apply num_induct { assumption }
  { intro; have next "SUC n = n + 1" { arith }; rewrite [next]; apply h2; assumption }
qed

theorem strong_up: !P. P 0 ==> (!n. (!m. m <= n ==> P m) ==> P (n + 1)) ==> !n. P n
proof
  intro1; intro1; intro1
  have all "!n m. m <= n ==> P m"
  { apply num_induct
    { intro; have none "m = 0" { arith }; rewrite [none]; assumption }
    { intro; cases "m <= n" { apply h3; assumption }
      { have next "m = n + 1" { arith }; rewrite [next]; apply h2; intro; apply h3; assumption } } }
  intro; apply all "n"; arith
qed
