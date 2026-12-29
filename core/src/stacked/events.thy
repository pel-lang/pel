theorem words_true: !a. a ==> (a = T)
proof intro; simp qed

theorem before_events: !lo hi P ring ask reply answer R W r z c p h nf vf Q.
  untouched W lo hi ==>
  (!t. P t ==> Q t) ==>
  returns (within lo hi (fetch h)) R W (Mach r z c p h nf vf) (\t. obeys ring ask reply answer R W t P) ==>
  obeys ring ask reply answer R W (Mach r z c p h nf vf) Q
proof
  intro; unfold_at h3 [returns_def]
  have ran "runs R W (Mach r z c p h nf vf) t"
  { note dyn reaches_runs "within lo hi (fetch h)" "R" "W" "Mach r z c p h nf vf" "t"
    apply dyn "h" { intro; simp [memory_def] } { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
  unfold [obeys_def]; intro
  apply h6 "Mach r z c p h nf vf" "t" { assumption }
  unfold_at h4 [obeys_def]
  apply h4 { intro; apply h5; apply h2; assumption } { assumption } { assumption }
qed

theorem fronted_words: !n (low:(num -> num) -> (num -> num) -> num -> num) (bound:(num -> bool) -> (num -> num) -> (num -> num) -> bool) code lead entry effect outer after rest ring ask reply answer.
  extent lead = n ==> size code = n ==>
  (!p. aligned p ==> aligned (p + n)) ==>
  (!h p. aligned p /\ loaded lead h p ==> installed code (fetch h) p) ==>
  (!r h. low r h 30 = r 30) ==>
  (!f R W r z c p h nf vf P. installed code f p ==> p + n < WORD ==> bound R r h ==>
    returns f R W (Mach (low r h) z c (p + n) h nf vf) P ==>
    returns f R W (Mach r z c p h nf vf) P) ==>
  CONFORMS ring ask reply answer entry effect rest ==>
  (!R W r h. outer R W r h ==> bound R r h /\ entry R W (low r h) h) ==>
  (!r h t. effect (low r h) h t ==> after r h t) ==>
  CONFORMS ring ask reply answer outer after (join lead rest)
proof
  intro; unfold_at h7 [CONFORMS_def]; unfold [CONFORMS_def]; rewrite [grouped_size, h1]; intro
  have parts "loaded lead h p /\ loaded rest h (p + extent lead)" { apply grouped_load; assumption }
  unfold_at parts [h1]
  have both "bound R r h /\ entry R W (low r h) h" { apply h8; assumption }
  cases both
  apply before_events "p" "p + (n + extent rest)" "effect (low r h) h"
  { assumption }
  { intro; apply h9; assumption }
  apply h6
  { apply installed_within { apply h4 >> assumption } { arith } { arith } }
  { arith }
  { assumption }
  have unchanged "untouched W (p + n) (p + n + extent rest)"
  { unfold [untouched_def]; intro; unfold_at h14 [untouched_def]; apply h14 "q" >> { arith | assumption } }
OPEN  have link "low r h 30 = r 30" { apply h5 }
  have outside "low r h 30 < p + n \/ p + n + extent rest <= low r h 30"
  { rewrite [link]; cases LAST { left; arith } { right; arith } }
  apply leave
  apply h7 >> { assumption | arith | { apply h3; assumption } }
qed
