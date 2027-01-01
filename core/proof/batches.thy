theorem chunk_clear: !a bits upper k limit q mask.
  pow2 bits = k ==> pow2 upper = limit ==> bits + upper = 64 ==>
  q + 1 = limit ==> k * q = mask ==> 0 < k ==> DIV a k < limit ==>
  BAND a mask = DIV a k * k
proof
  intro
  have top "q < pow2 upper" { arith }
  have high "BAND a (k * q) = k * BAND (DIV a k) q" { apply mask_skip "a" "bits" "upper" >> assumption }
  have rest "BAND (DIV a k) q = MOD (DIV a k) limit" { apply mask_low "DIV a k" "upper" >> arith }
  have fit "MOD (DIV a k) limit = DIV a k" { apply arith_mod "DIV a k" "limit" "0" >> arith }
  have part "BAND a mask = k * DIV a k" { unfold_at high [h5, rest, fit]; assumption }; rewrite [part]; apply arith_mult_comm
qed

theorem chunk_zero: WSUB 0 0 = 0
proof simp [WSUB_def, WORD_def] qed

theorem chunk_neg: !x. 0 < x ==> x < WORD ==> WSUB 0 x + x = WORD
proof
  intro
  have pos "DIFF WORD x < WORD" { diffs; arith }
  have value "WSUB 0 x = DIFF WORD x" { unfold [WSUB_def]; apply arith_mod "0 + DIFF WORD x" "WORD" "0" >> arith }
  rewrite [value]; diffs; arith
qed

theorem chunk_reflect: !x. x < WORD ==> WSUB 0 (WSUB 0 x) = x
proof
  intro; by_cases "x = 0" { rewrite [h2, chunk_zero] }
  { have a "WSUB 0 x + x = WORD" { apply chunk_neg >> arith }
    have b "WSUB 0 (WSUB 0 x) + WSUB 0 x = WORD" { apply chunk_neg >> arith }
    arith }
qed


theorem chunk_subtract: !x k. x + k < WORD ==> WSUB (WSUB 0 x) k = WSUB 0 (x + k)
proof
  intro; by_cases "x = 0" { rewrite [h2, chunk_zero]; simp }
  { have a "WSUB 0 x + x = WORD" { apply chunk_neg >> arith }
    have b "WSUB 0 (x + k) + (x + k) = WORD" { apply chunk_neg >> arith }
    have c "!z. WSUB z k = MOD (z + DIFF WORD k) WORD" { intro; rewrite [WSUB_def] }
    note d c "WSUB 0 x"
    rewrite [d]; apply arith_mod "WSUB 0 x + DIFF WORD k" "WORD" "1" >> { diffs; arith } }
qed

theorem chunk_decrease: !x k y. x + k = y ==> y < WORD ==> WSUB (WSUB 0 x) k = WSUB 0 y
proof
  intro; have step "WSUB (WSUB 0 x) k = WSUB 0 (x + k)" { apply chunk_subtract; arith }
  unfold_at step [h1]; assumption
qed

theorem chunk_equal: !x y. x < WORD ==> y < WORD ==> ((WSUB 0 x = WSUB 0 y) <=> (x = y))
proof
  intro; split
  { intro
    have a "WSUB 0 (WSUB 0 x) = x" { apply chunk_reflect; assumption }
    have b "WSUB 0 (WSUB 0 y) = y" { apply chunk_reflect; assumption }
    unfold_at a [h3, b]; arith }
  { intro; rewrite [h3] }
qed

define chunk (at_cell:(num -> num) -> num -> num) (value:num -> num) low high before after =
  low <= high /\
  (!j. j < low ==> at_cell after j = at_cell before j) /\
  (!j. low <= j ==> j < high ==> at_cell after j = value j) /\
  (!j. high <= j ==> at_cell after j = at_cell before j);

theorem chunk_start: !get value i h. chunk get value i i h h
proof intro; unfold [chunk_def]; conjs >> { arith | { intro; arith } } qed

theorem chunk_join: !get value low middle high h m q.
  chunk get value low middle h m ==> chunk get value middle high m q ==>
  chunk get value low high h q
proof
  intro; unfold_at h1 [chunk_def]; unfold_at h2 [chunk_def]
  have left "!j. j < low ==> get m j = get h j" { assumption }
  have first "!j. low <= j ==> j < middle ==> get m j = value j" { assumption }
  have far "!j. middle <= j ==> get m j = get h j" { assumption }
  have near "!j. j < middle ==> get q j = get m j" { assumption }
  have last "!j. middle <= j ==> j < high ==> get q j = value j" { assumption }
  have right "!j. high <= j ==> get q j = get m j" { assumption }
  unfold [chunk_def]; conjs
  { arith }
  { intro; have a "get q j = get m j" { apply near; arith }; rewrite [a]; apply left; arith }
  { intro; by_cases "j < middle"
    { have a "get q j = get m j" { apply near; arith }; rewrite [a]; apply first >> arith }
    { apply last >> arith } }
  { intro; have a "get q j = get m j" { apply right; arith }; rewrite [a]; apply far; arith }
qed

theorem chunk_front: !get value low high h m start.
  chunk get value low high h m ==>
  (!j. start <= j ==> j < low ==> get h j = value j) ==>
  !j. start <= j ==> j < high ==> get m j = value j
proof
  intro; unfold_at h1 [chunk_def]
  have before "!i. i < low ==> get m i = get h i" { assumption }
  have inside "!i. low <= i ==> i < high ==> get m i = value i" { assumption }
  by_cases "j < low"
  { have a "get m j = get h j" { apply before; arith }; rewrite [a]; apply h2 >> arith }
  { apply inside >> arith }
qed

theorem chunk_tail: !get value low high h m n old.
  chunk get value low high h m ==>
  (!j. low <= j ==> j < n ==> get h j = get old j) ==>
  !j. high <= j ==> j < n ==> get m j = get old j
proof
  intro; unfold_at h1 [chunk_def]
  have after "!i. high <= i ==> get m i = get h i" { assumption }
  have a "get m j = get h j" { apply after; arith }; rewrite [a]; apply h2 >> arith
qed

theorem chunk_spacing: !k i j. i < j ==> i * k + k <= j * k
proof
  intro
  have a "k * (i + 1) <= k * j" { apply arith_le_mul; arith }
  have b "k * i = i * k" { apply arith_mult_comm }
  have c "k * j = j * k" { apply arith_mult_comm }
  have d "k * 1 = k" { rewrite [arith_mult_comm]; arith }
  unfold_at a [arith_mult_add, b, c, d]; assumption
qed

define chunk_word k p (h:num -> num) j = load k h (p + j * k);

theorem chunk_store: !k p value low i j x v h m.
  x = i * k ==> j = i + 1 ==> v = value i ==> v < octet_limit k ==>
  chunk (chunk_word k p) value low i h m ==>
  chunk (chunk_word k p) value low j h (store k m (p + x) v)
proof
  intro
  apply chunk_join "chunk_word k p" "value" "low" "i" "j" "h" "m" { assumption }
  rewrite [h1]; unfold [chunk_def, chunk_word_def]; conjs
  { arith }
  { intro; apply store_load_below; apply chunk_spacing; arith }
  { intro; have same "j' = i" { arith }; rewrite [same, h3]; apply store_load_same { arith } { arith } }
  { intro; apply store_load_above; apply chunk_spacing; arith }
qed

define chunk_octet p (h:num -> num) j = h (p + j);

theorem chunk_put: !p value low i j x v h m.
  x = i ==> j = i + 1 ==> v = value i ==>
  chunk (chunk_octet p) value low i h m ==>
  chunk (chunk_octet p) value low j h (put m (p + x) v)
proof
  intro
  apply chunk_join "chunk_octet p" "value" "low" "i" "j" "h" "m" { assumption }
  rewrite [h1]; unfold [chunk_def, chunk_octet_def]; conjs
  { arith }
  { intro; apply put_put_below; arith }
  { intro; have same "j' = i" { arith }; rewrite [same, h3]; apply put_put_same; arith }
  { intro; apply put_put_above; arith }
qed

theorem chunk_store_byte: !k d x w m a v out.
  w = SUC k ==> a = d ==> MOD v 256 = x ==>
  store k (put m d x) (a + 1) (DIV v 256) = out ==>
  store w m a v = out
proof
  intro
  unfold_at h4 [put_def, h2]
  rewrite [h1, h2, store_def, h3]; assumption
qed

theorem chunk_store_half: !k d x w m a v out.
  w = SUC (SUC k) ==> a = d ==> MOD v 65536 = x ==>
  store k (store 2 m d x) (a + 2) (DIV v 65536) = out ==>
  store w m a v = out
proof
  intro
  have low "store 2 m d v = store 2 m d x" { apply store_low_2; arith }
  have step "store w m a v = store k (store 2 m d v) (a + 2) (DIV (DIV v 256) 256)"
  { have two "store 2 m d v = put (put m d (MOD v 256)) (d + 1) (MOD (DIV v 256) 256)"
    { apply chunk_store_byte "1" "d" "MOD v 256" { arith } { arith } { arith }
      apply chunk_store_byte "0" "d + 1" "MOD (DIV v 256) 256" { arith } { arith } { arith }
      rewrite [store_def] }
    have there "d + 1 + 1 = d + 2" { arith }
    rewrite [h1, h2, two, store_def, put_def, there] }
  have rest "DIV (DIV v 256) 256 = DIV v 65536" { arith }
  rewrite [step, low, rest]; assumption
qed

theorem transfer_octet: !k d s w m a h b out.
  w = SUC k ==> a = d ==> b = s ==> h s < 256 ==>
  store k (put m d (h s)) (a + 1) (load k h (b + 1)) = out ==>
  store w m a (load w h b) = out
proof
  intro
  have low "MOD (h s + 256 * load k h (s + 1)) 256 = h s"
  { apply arith_mod "h s + 256 * load k h (s + 1)" "256" "load k h (s + 1)" "h s" >> arith }
  have rest "DIV (h s + 256 * load k h (s + 1)) 256 = load k h (s + 1)"
  { apply arith_div "h s + 256 * load k h (s + 1)" "256" "load k h (s + 1)" "h s" >> arith }
  unfold_at h5 [put_def, h2, h3]
  rewrite [h1, h2, h3, store_def, load_def, low, rest]; assumption
qed

theorem chunk_map: !base count i op c h mask.
  (!x y. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==>
     op (fan x) (fan y) = fan (\j. op (x j) (y j))) ==>
  ordinary base count h ==> i + 8 <= count ==> c < 256 ==> mask = fan (\j. c) ==>
  op (load 8 h (base + i)) mask = load 8 (\a. op (h a) c) (base + i)
proof
  intro
  have small "!j. j < 8 ==> h (base + i + j) < 256"
  { intro; have place "base + i + j = base + (i + j)" { arith }
    rewrite [place]; apply typed_at "base" "count" >> { assumption | arith } }
  note step h1 "\j. h (base + i + j)" "\j. c"
  rewrite [fan_load, h5]; apply step; intro; assumption
qed
