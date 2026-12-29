theorem prefix_store: !n (t:num -> num) (m:num -> num) a v.
  load n t a = v ==>
  (!q. q < a ==> t q = m q) ==>
  (!q. a <= q ==> q < a + n ==> t q < 256) ==>
  !cell. cell < a + n ==> t cell = store n m a v cell
proof
  apply num_induct
  { intro; rewrite [store_def]; apply h2; arith }
  { intro
    have value "load (SUC n) t a = v" { assumption }
    unfold_at value [load_def]
    have small "t a < 256" { apply h4 >> arith }
    have low "MOD v 256 = t a" { apply arith_mod "v" "256" "load n t (a + 1)" "t a" >> arith }
    have rest "DIV v 256 = load n t (a + 1)" { apply arith_div "v" "256" "load n t (a + 1)" "t a" >> arith }
    rewrite [store_def, low, rest]
    apply h1 "t" "UPDATE m a (t a)" "a + 1" "load n t (a + 1)"
    { simp }
    { intro; rewrite [UPDATE_def]; cases "q = a"
      { have eq "q = a" { assumption }; simp [eq] }
      { have old "t q = m q" { apply h3; arith }; simp [old] } }
    { intro; apply h4 >> arith }
    { arith } }
qed
