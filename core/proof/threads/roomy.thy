theorem span8_exists: ?g. g 0 = 1 /\ (!n. g (SUC n) = 256 * g n)
proof
  use num_rec "1" "\(m:num) (n:num). 256 * m"
  exists "g"; simp
qed

specify span8_def span8 span8_exists;

theorem span8_word: span8 8 = WORD
proof
  have step "!n m. n = SUC m ==> span8 n = 256 * span8 m" { intro; rewrite [h1, span8_def] }
  have a0 "span8 0 = 1" { rewrite [span8_def] }
  have a1 "span8 1 = 256 * span8 0" { apply step; arith }
  have a2 "span8 2 = 256 * span8 1" { apply step; arith }
  have a3 "span8 3 = 256 * span8 2" { apply step; arith }
  have a4 "span8 4 = 256 * span8 3" { apply step; arith }
  have a5 "span8 5 = 256 * span8 4" { apply step; arith }
  have a6 "span8 6 = 256 * span8 5" { apply step; arith }
  have a7 "span8 7 = 256 * span8 6" { apply step; arith }
  have a8 "span8 8 = 256 * span8 7" { apply step; arith }
  rewrite [a8, a7, a6, a5, a4, a3, a2, a1, a0, WORD_def]; simp
qed

theorem load_stored: !n h a v. v < span8 n ==> load n (store n h a v) a = v
proof
  apply num_induct
  { intro; unfold_at h1 [span8_def]; rewrite [load_def]; arith }
  { intro; unfold_at h2 [span8_def]; rewrite [load_def, store_def]
    have pos "0 < 256" { simp }
    note d div_mod "v" "256"
    have small "DIV v 256 < span8 n" { arith }
    note rest h1 "UPDATE h a (MOD v 256)" "a + 1" "DIV v 256"
    have first "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = MOD v 256"
      { have o "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = UPDATE h a (MOD v 256) a"
          { apply store_outside; left; arith }
        rewrite [o, update_at] }
    rewrite [first, rest]; arith }
qed
