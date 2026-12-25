theorem after: !p k n m c. p = 4 * k ==> n <= k ==> m = n + 1 ==> c = 4 * n ==> ~(p = c) ==> m <= k
proof intro; arith qed

theorem late_end: !k n m. n <= k ==> k <= m ==> m < n ==> F
proof intro; arith qed

theorem text_here: !hi h p a b c d i w. aligned p ==> 4096 <= p ==> p + 4 <= hi ==> h p = a ==> h (p + 1) = b ==> h (p + 2) = c ==> h (p + 3) = d ==>
  understood (word a b c d) = i ==> order (word a b c d) = w ==>
  within 4096 hi (fetch h) p = i /\ text_act 4096 hi h one_door p = w
proof
  intro; unfold [within_def, text_act_def, fetch_def]
  have r "4096 <= p /\ p + 4 <= hi" { split >> assumption }; have e1 "aligned p" { assumption }; have e2 "h p = a" { assumption }; have e3 "h (p + 1) = b" { assumption }; have e4 "h (p + 2) = c" { assumption }; have e5 "h (p + 3) = d" { assumption }
  have e6 "understood (word a b c d) = i" { assumption }; have e7 "order (word a b c d) = w" { assumption }
  rewrite [r, e1, cond_true, e2, e3, e4, e5, e6, e7]; split >> simp
qed

