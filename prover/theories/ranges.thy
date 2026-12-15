theorem upd_pred_offset: !(P:num -> num -> bool) (h:num -> num) b a n v.
  (!j. 0 <= j /\ j < n ==> P j (h (b + (a + j)))) ==> P n v ==>
  !j. 0 <= j /\ j < n + 1 ==> P j (UPDATE h (b + (a + n)) v (b + (a + j)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  cases "j < n"
  { have ne "~(b + (a + j) = b + (a + n))" { intro; arith }
    simp [update_same]; apply h1; split >> assumption }
  { have e "j = n" { arith }
    rewrite [e, update_at]; assumption }
qed
