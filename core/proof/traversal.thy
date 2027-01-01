
define realized (r:num -> num) (h:num -> num) answer after = !t. observed t 16 r answer after ==> expected r h t;

theorem window_fits: !n w i (x:num) y.
  (if w <= n then if i <= DIFF n w then x else y else y) = (if i + w <= n then x else y)
proof
  intro; cases "w <= n"
  { have rest "n = w + DIFF n w" { apply diff_spec; assumption }
    cases "i <= DIFF n w"
    { have good "i + w <= n" { arith }; simp }
    { have bad "~(i + w <= n)" { arith }; simp } }
  { have bad "~(i + w <= n)" { arith }; simp }
qed
