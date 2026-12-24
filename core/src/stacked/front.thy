theorem words_true: !a. a ==> (a = T)
proof intro; simp qed

theorem fronted_words: !n (low:(num -> num) -> (num -> num) -> num -> num) (bound:(num -> bool) -> (num -> num) -> (num -> num) -> bool) code lead entry effect outer after rest.
  extent lead = n ==> size code = n ==>
  (!p. aligned p ==> aligned (p + n)) ==>
  (!h p. aligned p /\ loaded lead h p ==> installed code (fetch h) p) ==>
  (!r h. low r h 30 = r 30) ==>
  (!f R W r z c p h nf vf P. installed code f p ==> p + n < WORD ==> bound R r h ==>
    returns f R W (Mach (low r h) z c (p + n) h nf vf) P ==>
    returns f R W (Mach r z c p h nf vf) P) ==>
  CONFORMS entry effect rest ==>
  (!R W r h. outer R W r h ==> bound R r h /\ entry R W (low r h) h) ==>
  (!r h t. effect (low r h) h t ==> after r h t) ==>
  CONFORMS outer after (join lead rest)
proof
  intro; unfold_at h7 [CONFORMS_def]; unfold [CONFORMS_def]; rewrite [grouped_size, h1]; intro
  have parts "loaded lead h p /\ loaded rest h (p + extent lead)" { apply grouped_load; assumption }
  unfold_at parts [h1]; apply from_returns { assumption }
  have both "bound R r h /\ entry R W (low r h) h" { apply h8; assumption }
  cases both
  apply h6
  { apply installed_within { apply h4 >> assumption } { arith } { arith } }
  { arith }
  { assumption }
  have unchanged "untouched W (p + n) (p + n + extent rest)"
  { unfold [untouched_def]; intro; unfold_at h13 [untouched_def]; apply h13 "q" >> { arith | assumption } }
OPEN  have link "low r h 30 = r 30" { apply h5 }
  have outside "low r h 30 < p + n \/ p + n + extent rest <= low r h 30"
  { rewrite [link]; cases LAST { left; arith } { right; arith } }
  obtain "?t. reaches (within (p + n) (p + n + extent rest) (fetch h)) R W (Mach (low r h) z c (p + n) h nf vf) t /\ runs R W (Mach (low r h) z c (p + n) h nf vf) t /\ effect (low r h) h t"
  { apply h7 >> { assumption | arith | { apply h3; assumption } } }
  unfold [returns_def]; exists "t"; split
  { apply widen_range "p" "p + (n + extent rest)" "p + n" "p + n + extent rest" >> { assumption | arith } }
  { apply h9; assumption }
qed
