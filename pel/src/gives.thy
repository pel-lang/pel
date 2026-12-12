define program_requires n (a:num -> num) m (b:num -> num) l (s:num -> num) = pel_main_requires (sq_of n a) (sq_of m b) (sq_of l s);

define program_ensures n (a:num -> num) m (b:num -> num) l (s:num -> num) (u:num -> num) (u2:num -> num) k =
  (?t t2. sq_len t = m /\ (!i. i < m ==> u i = sq_at t i) /\ sq_len t2 = l /\ (!i. i < l ==> u2 i = sq_at t2 i) /\ n < 1048576 /\ pel_main_ensures (sq_of n a) (sq_of m b) (sq_of l s) t t2 k);

theorem program_first: !a (b:num -> num) (o:num -> num) (s:num -> num).
  a < 1048576 /\ (!i. i < 1048576 ==> s i = 0) ==> program_requires a b 1048576 o 1048576 s
proof
  intro; unfold [program_requires_def, pel_main_requires_def]
  { { arith } | { simp } | { simp []; arith } | { auto 100 [] } }
qed

theorem program_next: !a (b:num -> num) (o:num -> num) (s:num -> num) (u:num -> num) (u2:num -> num) k (s2:num -> num) a2 (b2:num -> num) (o2:num -> num).
  program_requires a b 1048576 o 1048576 s /\ program_ensures a b 1048576 o 1048576 s u u2 k /\
  (!i. i < 1048576 ==> s2 i = u2 i) /\ a2 < 1048576 ==> program_requires a2 b2 1048576 o2 1048576 s2
proof
  intro
  have big "0 < 1048576" { arith }
  have rq "program_requires a b 1048576 o 1048576 s" { assumption }
  have en "program_ensures a b 1048576 o 1048576 s u u2 k" { assumption }
  unfold_at rq [program_requires_def, pel_main_requires_def]
  unfold_at en [program_ensures_def]
  have en2 "pel_main_ensures (sq_of a b) (sq_of 1048576 o) (sq_of 1048576 s) t t2 k" { assumption }
  unfold_at en2 [pel_main_ensures_def]
  unfold [program_requires_def, pel_main_requires_def]
  { { arith } | { simp } | { simp []; arith } | { auto 200 [] } }
qed
