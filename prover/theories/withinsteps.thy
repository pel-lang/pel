theorem if_eq_cases: !c a b (r:num). (c ==> a = r) ==> (~c ==> b = r) ==> (if c then a else b) = r
proof
  intro
  cases "c"
  { have y "c" { assumption }; have e "c ==> a = r" { assumption }; simp [y]; apply e; assumption }
  { have y "~c" { assumption }; have e "~c ==> b = r" { assumption }; simp [y]; apply e; assumption }
qed

theorem put8_off: !t d e i j. sq_at (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put t (d + i) (sq_at t (e + i))) (d + i + 1) (sq_at t (e + i + 1))) (d + i + 2) (sq_at t (e + i + 2))) (d + i + 3) (sq_at t (e + i + 3))) (d + i + 4) (sq_at t (e + i + 4))) (d + i + 5) (sq_at t (e + i + 5))) (d + i + 6) (sq_at t (e + i + 6))) (d + i + 7) (sq_at t (e + i + 7))) (d + j) = (if j < i then sq_at t (d + j) else if i + 8 <= j then sq_at t (d + j) else if d + j < sq_len t then sq_at t (e + j) else sq_at t (d + j))
proof
  intro
  cases "j < i"
  { simp [sq_at_put_if, sq_len_put]; ifs >> { arith | simp | assumption } }
  { cases "i + 8 <= j"
    { simp [sq_at_put_if, sq_len_put]; ifs >> { arith | simp | assumption } }
    { cases "d + j < sq_len t"
      { have c3 "d + j < sq_len t" { assumption }
        simp [sq_at_put_if, sq_len_put, c3]
        cases "j = i"
      { have ek "e + j = e + i" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "j = i + 1"
      { have ek "e + j = e + i + 1" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "j = i + 2"
      { have ek "e + j = e + i + 2" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "j = i + 3"
      { have ek "e + j = e + i + 3" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "j = i + 4"
      { have ek "e + j = e + i + 4" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "j = i + 5"
      { have ek "e + j = e + i + 5" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "j = i + 6"
      { have ek "e + j = e + i + 6" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { { have ek "e + j = e + i + 7" { arith }; rewrite [ek]; ifs >> { arith | simp | assumption } } } } } } } } } }
      { simp [sq_at_put_if, sq_len_put]; ifs >> { arith | simp | assumption } } } }
qed

theorem put8_at: !t D E x. sq_at (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put t D (sq_at t E)) (D + 1) (sq_at t (E + 1))) (D + 2) (sq_at t (E + 2))) (D + 3) (sq_at t (E + 3))) (D + 4) (sq_at t (E + 4))) (D + 5) (sq_at t (E + 5))) (D + 6) (sq_at t (E + 6))) (D + 7) (sq_at t (E + 7))) x = (if x < D then sq_at t x else if D + 8 <= x then sq_at t x else if x < sq_len t then sq_at t (E + DIFF x D) else sq_at t x)
proof
  intro
  cases "x < D"
  { simp [sq_at_put_if, sq_len_put]; ifs >> { arith | simp | assumption } }
  { cases "D + 8 <= x"
    { simp [sq_at_put_if, sq_len_put]; ifs >> { arith | simp | assumption } }
    { cases "x < sq_len t"
      { have c3 "x < sq_len t" { assumption }
        simp [sq_at_put_if, sq_len_put, c3]
        cases "x = D"
      { have ek "E + DIFF x D = E" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "x = D + 1"
      { have ek "E + DIFF x D = E + 1" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "x = D + 2"
      { have ek "E + DIFF x D = E + 2" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "x = D + 3"
      { have ek "E + DIFF x D = E + 3" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "x = D + 4"
      { have ek "E + DIFF x D = E + 4" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "x = D + 5"
      { have ek "E + DIFF x D = E + 5" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { cases "x = D + 6"
      { have ek "E + DIFF x D = E + 6" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } }
      { { have ek "E + DIFF x D = E + 7" { diffs; arith }; rewrite [ek]; ifs >> { arith | simp | assumption } } } } } } } } } }
      { simp [sq_at_put_if, sq_len_put]; ifs >> { arith | simp | assumption } } } }
qed
