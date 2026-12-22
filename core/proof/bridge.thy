define returns f R W s (P:mach -> bool) =
  ?t. reaches f R W s t /\ P t;

theorem enter: !i f R W r z c p h nf vf P.
  f p = i ==>
  returns f R W (go i R W r z c p h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; unfold_at h2 [returns_def]; unfold [returns_def]
  exists "t"; split
  { apply reaches_rule2; rewrite [step_def, h1]; assumption }
  { assumption }
qed

theorem leave: !f R W s P. P s ==> returns f R W s P
proof
  intro; unfold [returns_def]; exists "s"; split { apply reaches_rule1 } { assumption }
qed

primrec observed:
  (!r z c p h nf vf (entry:num -> num) v (result:num -> num).
    observed (Mach r z c p h nf vf) entry v result <=>
      p = entry 30 /\ r 0 = v /\ h = result /\ (!i. 16 <= i ==> r i = entry i));

primrec extent: extent End = 0 /\ (!n xs. extent (Byte n xs) = extent xs + 1);

define conforms (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    ?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\
        runs R W (Mach r z c p h nf vf) t /\ effect r h t;

theorem from_returns: !lo hi R W r z c p h nf vf P.
  untouched W lo hi ==>
  returns (within lo hi (fetch h)) R W (Mach r z c p h nf vf) P ==>
  ?t. reaches (within lo hi (fetch h)) R W (Mach r z c p h nf vf) t /\
      runs R W (Mach r z c p h nf vf) t /\ P t
proof
  intro; unfold_at h2 [returns_def]
  exists "t"; split { assumption }
  split
  { note dyn reaches_runs "within lo hi (fetch h)" "R" "W" "Mach r z c p h nf vf" "t"
    apply dyn "h"
    { intro; simp [memory_def] }
    { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
  { assumption }
qed

define permits R (r:num -> num) = !i. i < r 1 ==> R (r 0 + i);

define ordinary (r:num -> num) (h:num -> num) =
  r 0 + r 1 < WORD /\ (!i. i < r 1 ==> h (r 0 + i) < 256);

theorem byte_value: !v. v < 256 ==> MOD v 256 = v
proof intro; apply arith_mod "v" "256" "0" "v" >> arith qed

theorem typed_at: !r h i. ordinary r h ==> i < r 1 ==> h (r 0 + i) < 256
proof
  intro; unfold_at h1 [ordinary_def]
  apply h3; assumption
qed

theorem at_offset: !r h i. ordinary r h ==> i < r 1 ==> WADD (r 0) i = r 0 + i
proof
  intro; unfold_at h1 [ordinary_def]; apply wadd_small >> arith
qed

theorem may_access: !R r i. permits R r ==> i < r 1 ==> R (r 0 + i)
proof
  intro; unfold_at h1 [permits_def]; apply h1; assumption
qed

theorem select_yes: !(x:'a) y. (if T then x else y) = x
proof intro; simp qed
theorem select_no: !(x:'a) y. (if F then x else y) = y
proof intro; simp qed
theorem reflexive: !(x:'a). (x = x) <=> T
proof intro; simp qed

theorem take_yes: !b (x:num) y z. b ==> x = z ==> (if b then x else y) = z
proof intro; simp qed

theorem take_no: !b (x:num) y z. ~b ==> y = z ==> (if b then x else y) = z
proof intro; simp qed

theorem conditional_byte: !p x y. x < 256 ==> y < 256 ==> (if p then x else y) < 256
proof intro; cases "p" >> simp qed

theorem checked_sub: !a b. b <= a ==> a < WORD ==> WSUB a b = DIFF a b
proof
  intro
  have ab "a = b + DIFF a b" { apply diff_spec; assumption }
  have bw "b <= WORD" { arith }
  have rest "WORD = b + DIFF WORD b" { apply diff_spec; assumption }
  unfold [WSUB_def]
  apply arith_mod "a + DIFF WORD b" "WORD" "1" "DIFF a b" >> arith
qed

theorem length_bound: !r h. ordinary r h ==> r 1 < WORD
proof intro; unfold_at h1 [ordinary_def]; arith [arith_zero_le] qed

theorem forward_induct: !n (ok:num -> bool).
  (!i. (!j. i < n ==> i < j ==> ok j) ==> ok i) ==> !i. ok i
proof
  intro
  have all "!k j. n <= j + k ==> ok j"
  { apply num_induct
    { intro; apply h1; intro; arith }
    { intro; apply h1; intro; apply h2; arith } }
  apply all "n" "i"; arith [arith_zero_le]
qed

define earlier (lo:num) (passes:num -> bool) i = !j. lo <= j ==> j < i ==> passes j;

theorem vacant: !lo P. earlier lo P lo
proof intro; unfold [earlier_def]; intro; arith qed

theorem extend_earlier: !lo P i. earlier lo P i ==> P i ==> earlier lo P (i + 1)
proof
  intro; unfold_at h1 [earlier_def]; unfold [earlier_def]; intro
  cases "j = i" { simp } { apply h1 >> arith }
qed

define visited (seed:num -> (num -> num) -> bool)
    (edge:num -> (num -> num) -> num -> (num -> num) -> bool) i a =
  !P. (!k u. seed k u ==> P k u) ==>
    (!k u j b. P k u ==> edge k u j b ==> P j b) ==> P i a;

define tracked seed edge inv i a = visited seed edge i a /\ inv i a;

theorem first_visit: !seed edge inv i a.
  seed i a ==> inv i a ==> tracked seed edge inv i a
proof
  intro; unfold [tracked_def]; split
  { unfold [visited_def]; intro; apply h3; assumption }
  { assumption }
qed

theorem next_visit: !i a seed edge inv j b.
  tracked seed edge inv i a ==> edge i a j b ==> inv j b ==>
  tracked seed edge inv j b
proof
  intro; unfold_at h1 [tracked_def, visited_def]
  unfold [tracked_def]; split
  { unfold [visited_def]; intro
    apply h6 "i" "a" { apply h1 "P" >> assumption } { assumption } }
  { assumption }
qed

theorem at_visit: !seed edge inv i a.
  tracked seed edge inv i a ==> inv i a
proof intro; unfold_at h1 [tracked_def]; assumption qed

theorem before_visit: !seed edge inv lo P i a.
  (!k u. seed k u ==> k = lo) ==>
  (!k u j b. edge k u j b ==> j = k + 1 /\ P k) ==>
  tracked seed edge inv i a ==> earlier lo P i
proof
  intro; unfold_at h3 [tracked_def, visited_def]
  apply h3 "\k u. earlier lo P k"
  { intro; have eq "k = lo" { apply h1 "k" "u"; assumption }
    rewrite [eq]; apply vacant }
  { intro; have pair "j = k + 1 /\ P k" { apply h2 "k" "u" "j" "b"; assumption }
    cases pair; rewrite [h7]; apply extend_earlier >> assumption }
qed

define kept (r:num -> num) (q:num -> num) =
  (!j. j < 8 ==> q j = r j) /\ (!j. 16 <= j ==> q j = r j);

theorem pc_back: !base offset k dest.
  offset + k = WORD + dest ==> base + dest < WORD ==>
  WADD (base + offset) k = base + dest
proof
  intro; unfold [WADD_def]; apply arith_mod "base + offset + k" "WORD" "1" "base + dest" >> arith
qed

define locals (v:num -> num) j = v (9 + j);

define ready f R W r p h (head:num -> (num -> num) -> bool) post i =
  !v z c nf vf. kept r v ==> v 8 = i ==> head i (locals v) ==>
  returns f R W (Mach v z c p h nf vf) post;

theorem resume_at: !head i f R W r p h post v z c nf vf.
  ready f R W r p h head post i ==>
  kept r v ==> v 8 = i ==> head i (locals v) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro; unfold_at h1 [ready_def]
  apply h1 >> assumption
qed

theorem preserve: !r v. kept r v ==> !j. 16 <= j ==> v j = r j
proof intro; unfold_at h1 [kept_def]; apply h3; assumption qed

theorem preserved_arg: !r v. kept r v ==> !j. j < 8 ==> v j = r j
proof intro; unfold_at h1 [kept_def]; apply h1; assumption qed

theorem earlier_at: !lo P i j. earlier lo P i ==> lo <= j ==> j < i ==> P j
proof intro; unfold_at h1 [earlier_def]; apply h1 >> assumption qed

define entails (a:bool) (b:bool) = (a ==> b);

define promises laws r h t =
  ?v m. observed t r v m /\ laws r h v m;

theorem on_branch: !g a b c.
  (g ==> entails a c) ==> (~g ==> entails b c) ==>
  entails (if g then a else b) c
proof
  intro; unfold_at h1 [entails_def]; unfold_at h2 [entails_def]
  unfold [entails_def]; cases "g" >> simp >> { intro; { apply h1 >> assumption | apply h2 >> assumption } }
qed

theorem on_return: !t r x m laws h.
  laws r h x m ==> entails (observed t r x m) (promises laws r h t)
proof
  intro; unfold [entails_def]; intro; unfold [promises_def]
  exists "x"; exists "m"; split >> assumption
qed

theorem on_continue: !p. entails F p
proof intro; simp [entails_def] qed

theorem on_range: !(head:num -> (num -> num) -> bool) stop
    (early:num -> (num -> num) -> bool) (last:num -> (num -> num) -> bool) q.
  (!i a. head i a ==> i < stop ==> entails (early i a) q) ==>
  (!i a. head i a ==> stop <= i ==> entails (last i a) q) ==>
  entails (?i a. head i a /\ (if i < stop then early i a else last i a)) q
proof
  intro; unfold [entails_def]; intro
  have step "entails (if i < stop then early i a else last i a) q"
  { apply on_branch
    { intro; apply h1 >> assumption }
    { intro; apply h2 >> { assumption | arith } } }
  unfold_at step [entails_def]; apply h5; assumption
qed

theorem publish_laws: !inputs effects laws image.
  (!R W r h t. inputs R W r h ==> entails (effects r h t) (promises laws r h t)) ==>
  conforms inputs effects image ==>
  conforms inputs (\r h t. effects r h t /\ promises laws r h t) image
proof
  intro; unfold_at h1 [entails_def]
  unfold_at h2 [conforms_def]; unfold [conforms_def]; intro
  obtain "?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\ runs R W (Mach r z c p h nf vf) t /\ effects r h t"
  { apply h2 >> assumption }
  exists "t"; conjs >> { assumption | { apply h1 "R" "W" >> assumption } }
qed

theorem affirmative: !p. ~~p ==> p
proof intro; simp_at h1 [not_not]; assumption qed

theorem transfer_fact: !p q. (p <=> q) ==> q ==> p
proof intro; simp qed

theorem peel_reaches: !f R W s t. reaches f R W s t ==> s = t \/ reaches f R W (step s f R W) t
proof
  apply reaches_induct
  { intro; left; simp }
  { intro; right; cases h1
    { have eq "step s f R W = t" { assumption }; rewrite [eq]; apply reaches_rule1 }
    { apply reaches_rule2; assumption } }
qed

theorem fixed_reaches: !f R W s t.
  reaches f R W s t ==> step s f R W = s ==> t = s
proof
  apply reaches_induct
  { intro; simp }
  { intro; have eq "step s f R W = s" { assumption }; unfold_at h1 [eq]; apply h1; simp }
qed

theorem unique_stop: !f R W s t.
  reaches f R W s t ==> step t f R W = t ==>
  !u. reaches f R W s u ==> step u f R W = u ==> u = t
proof
  apply reaches_induct
  { intro; apply fixed_reaches "f" "R" "W" >> assumption }
  { intro
    have progress "s = u \/ reaches f R W (step s f R W) u" { apply peel_reaches; assumption }
    cases progress
    { have eq "s = u" { assumption }
      apply h1 >> { assumption | { rewrite [eq, h4]; apply reaches_rule1 } } }
    { apply h1 >> assumption } }
qed

theorem return_stops: !t r v m lo hi f R W.
  observed t r v m ==> (r 30 < lo \/ hi <= r 30) ==>
  step t (within lo hi f) R W = t
proof
  apply mach_induct; intro; unfold_at h1 [observed_def]
  have outside "~(lo <= r 30 /\ r 30 + 4 <= hi)" { intro; cases h2 >> arith }
  simp [step_def, within_def, outside, go_def]
qed

define invocation image R W (r:num -> num) z c p (h:num -> num) nf vf t =
  aligned p /\ loaded image h p /\ p + extent image < WORD /\
  untouched W p (p + extent image) /\ (r 30 < p \/ p + extent image <= r 30) /\
  reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\
  step t (within p (p + extent image) (fetch h)) R W = t;

define certified inputs effects laws image =
  conforms inputs (\r h t. effects r h t /\ promises laws r h t) image /\
  (!R W r z c p h nf vf t.
    invocation image R W r z c p h nf vf t ==> inputs R W r h ==>
    runs R W (Mach r z c p h nf vf) t /\ effects r h t /\ promises laws r h t);

theorem certify: !inputs effects laws image.
  (!R W r h t. inputs R W r h ==> entails (effects r h t) (promises laws r h t)) ==>
  conforms inputs effects image ==>
  certified inputs effects laws image
proof
  intro
  have ok "conforms inputs (\r h t. effects r h t /\ promises laws r h t) image" { apply publish_laws >> assumption }
  unfold [certified_def]; split { assumption }
  intro; unfold_at h3 [invocation_def]; unfold_at ok [conforms_def]
  obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ effects r h u /\ promises laws r h u"
  { apply h11 >> assumption }
  have done "step u (within p (p + extent image) (fetch h)) R W = u"
  { have observed_result "promises laws r h u" { assumption }
    unfold_at observed_result [promises_def]
    apply return_stops "u" "r" "v" "m" >> assumption }
  have same "t = u" { apply unique_stop "within p (p + extent image) (fetch h)" "R" "W" "Mach r z c p h nf vf" >> assumption }
  rewrite [same]; conjs >> assumption
qed

theorem on_guard: !g a b. (g ==> entails a b) ==> entails (g /\ a) b
proof
  intro; unfold_at h1 [entails_def]; unfold [entails_def]; intro
  apply h1 >> assumption
qed

theorem visit_rule: !seed edge inv P.
  (!i a. seed i a ==> P i a) ==>
  (!i a k b. P i a ==> edge i a k b ==> P k b) ==>
  !i a. tracked seed edge inv i a ==> P i a
proof
  intro; unfold_at h3 [tracked_def, visited_def]
  apply h3 "P" >> assumption
qed

theorem project_call: !inputs effects laws asked post image.
  certified inputs effects laws image ==>
  (!R W r h. asked R W r h ==> inputs R W r h) ==>
  (!R W r h t. asked R W r h ==> entails (effects r h t) (promises post r h t)) ==>
  conforms asked (promises post) image
proof
  intro; unfold_at h1 [certified_def, conforms_def]
  unfold [conforms_def]; intro
  obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ effects r h u /\ promises laws r h u"
  { apply h1 >> { assumption | { apply h2; assumption } } }
  exists "u"; split { assumption }; split { assumption }
  have law "entails (effects r h u) (promises post r h u)" { apply h3 "R" "W" >> assumption }
  unfold_at law [entails_def]; apply h15; assumption
qed
