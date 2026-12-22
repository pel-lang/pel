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
  (!r z c p h nf vf preserve_from (entry:num -> num) v (result:num -> num).
    observed (Mach r z c p h nf vf) preserve_from entry v result <=>
      p = entry 30 /\ r 0 = v /\ h = result /\ (!i. preserve_from <= i ==> r i = entry i));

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

define permits R base count = !i. i < count ==> R (base + i);

define ordinary base count (h:num -> num) =
  base + count < WORD /\ (!i. i < count ==> h (base + i) < 256);

define separate p n q m = n = 0 \/ m = 0 \/ p + n <= q \/ q + m <= p;

theorem byte_value: !v. v < 256 ==> MOD v 256 = v
proof intro; apply arith_mod "v" "256" "0" "v" >> arith qed

theorem typed_at: !base count h i. ordinary base count h ==> i < count ==> h (base + i) < 256
proof
  intro; unfold_at h1 [ordinary_def]
  apply h3; assumption
qed

theorem at_offset: !base count h i. ordinary base count h ==> i < count ==> WADD base i = base + i
proof
  intro; unfold_at h1 [ordinary_def]; apply wadd_small >> arith
qed

theorem may_access: !R base count i. permits R base count ==> i < count ==> R (base + i)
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

theorem length_bound: !base count h. ordinary base count h ==> count < WORD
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

define visited (seed:num -> (num -> num) -> (num -> num) -> bool)
    (edge:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) i a m =
  !P. (!k u h. seed k u h ==> P k u h) ==>
    (!k u h j b n. P k u h ==> edge k u h j b n ==> P j b n) ==> P i a m;

define tracked seed edge inv i a m = visited seed edge i a m /\ inv i a m;

theorem first_visit: !seed edge inv i a m.
  seed i a m ==> inv i a m ==> tracked seed edge inv i a m
proof
  intro; unfold [tracked_def]; split
  { unfold [visited_def]; intro; apply h3; assumption }
  { assumption }
qed

theorem next_visit: !i a m seed edge inv j b n.
  tracked seed edge inv i a m ==> edge i a m j b n ==> inv j b n ==>
  tracked seed edge inv j b n
proof
  intro; unfold_at h1 [tracked_def, visited_def]
  unfold [tracked_def]; split
  { unfold [visited_def]; intro
    apply h6 "i" "a" "m" { apply h1 "P" >> assumption } { assumption } }
  { assumption }
qed

theorem at_visit: !seed edge inv i a m.
  tracked seed edge inv i a m ==> inv i a m
proof intro; unfold_at h1 [tracked_def]; assumption qed

define kept (r:num -> num) (q:num -> num) =
  (!j. j < 8 ==> q j = r j) /\ (!j. 16 <= j ==> q j = r j);

theorem pc_back: !base offset k dest.
  offset + k = WORD + dest ==> base + dest < WORD ==>
  WADD (base + offset) k = base + dest
proof
  intro; unfold [WADD_def]; apply arith_mod "base + offset + k" "WORD" "1" "base + dest" >> arith
qed

define locals (v:num -> num) j = v (9 + j);

define ready f R W r p (head:num -> (num -> num) -> (num -> num) -> bool) post i =
  !v z c m nf vf. kept r v ==> v 8 = i ==> head i (locals v) m ==>
  returns f R W (Mach v z c p m nf vf) post;

theorem resume_at: !head i f R W r p m post v z c nf vf.
  ready f R W r p head post i ==>
  kept r v ==> v 8 = i ==> head i (locals v) m ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro; unfold_at h1 [ready_def]
  apply h1 >> assumption
qed

theorem preserve: !r v. kept r v ==> !j. 16 <= j ==> v j = r j
proof intro; unfold_at h1 [kept_def]; apply h3; assumption qed

theorem preserved_arg: !r v. kept r v ==> !j. j < 8 ==> v j = r j
proof intro; unfold_at h1 [kept_def]; apply h1; assumption qed

define entails (a:bool) (b:bool) = (a ==> b);

define promises preserve_from laws r h t =
  ?v m. observed t preserve_from r v m /\ laws r h v m;

theorem on_branch: !g a b c.
  (g ==> entails a c) ==> (~g ==> entails b c) ==>
  entails (if g then a else b) c
proof
  intro; unfold_at h1 [entails_def]; unfold_at h2 [entails_def]
  unfold [entails_def]; cases "g" >> simp >> { intro; { apply h1 >> assumption | apply h2 >> assumption } }
qed

theorem on_return: !t r x m laws h preserve_from.
  laws r h x m ==> entails (observed t preserve_from r x m) (promises preserve_from laws r h t)
proof
  intro; unfold [entails_def]; intro; unfold [promises_def]
  exists "x"; exists "m"; split >> assumption
qed

theorem on_continue: !p. entails F p
proof intro; simp [entails_def] qed

theorem on_range: !(head:num -> (num -> num) -> (num -> num) -> bool) stop
    (early:num -> (num -> num) -> (num -> num) -> bool)
    (last:num -> (num -> num) -> (num -> num) -> bool) q.
  (!i a m. head i a m ==> i < stop ==> entails (early i a m) q) ==>
  (!i a m. head i a m ==> stop <= i ==> entails (last i a m) q) ==>
  entails (?i a m. head i a m /\ (if i < stop then early i a m else last i a m)) q
proof
  intro; unfold [entails_def]; intro
  have step "entails (if i < stop then early i a m else last i a m) q"
  { apply on_branch
    { intro; apply h1 >> assumption }
    { intro; apply h2 >> { assumption | arith } } }
  unfold_at step [entails_def]; apply h5; assumption
qed

theorem publish_laws: !inputs effects laws image preserve_from.
  (!R W r h t. inputs R W r h ==> entails (effects r h t) (promises preserve_from laws r h t)) ==>
  conforms inputs effects image ==>
  conforms inputs (\r h t. effects r h t /\ promises preserve_from laws r h t) image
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

theorem return_stops: !t r v m preserve_from lo hi f R W.
  observed t preserve_from r v m ==> (r 30 < lo \/ hi <= r 30) ==>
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

define certified preserve_from inputs effects laws image =
  conforms inputs (\r h t. effects r h t /\ promises preserve_from laws r h t) image /\
  (!R W r z c p h nf vf t.
    invocation image R W r z c p h nf vf t ==> inputs R W r h ==>
    runs R W (Mach r z c p h nf vf) t /\ effects r h t /\ promises preserve_from laws r h t);

theorem certify: !inputs effects laws image preserve_from.
  (!R W r h t. inputs R W r h ==> entails (effects r h t) (promises preserve_from laws r h t)) ==>
  conforms inputs effects image ==>
  certified preserve_from inputs effects laws image
proof
  intro
  have ok "conforms inputs (\r h t. effects r h t /\ promises preserve_from laws r h t) image" { apply publish_laws >> assumption }
  unfold [certified_def]; split { assumption }
  intro; unfold_at h3 [invocation_def]; unfold_at ok [conforms_def]
  obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ effects r h u /\ promises preserve_from laws r h u"
  { apply h11 >> assumption }
  have done "step u (within p (p + extent image) (fetch h)) R W = u"
  { have observed_result "promises preserve_from laws r h u" { assumption }
    unfold_at observed_result [promises_def]
    apply return_stops "u" "r" "v" "m" "preserve_from" >> assumption }
  have same "t = u" { apply unique_stop "within p (p + extent image) (fetch h)" "R" "W" "Mach r z c p h nf vf" >> assumption }
  rewrite [same]; conjs >> assumption
qed

theorem on_guard: !g a b. (g ==> entails a b) ==> entails (g /\ a) b
proof
  intro; unfold_at h1 [entails_def]; unfold [entails_def]; intro
  apply h1 >> assumption
qed

theorem visit_rule: !seed edge inv P.
  (!i a m. seed i a m ==> P i a m) ==>
  (!i a m k b n. P i a m ==> edge i a m k b n ==> P k b n) ==>
  !i a m. tracked seed edge inv i a m ==> P i a m
proof
  intro; unfold_at h3 [tracked_def, visited_def]
  apply h3 "P" >> assumption
qed

theorem project_call: !inputs effects laws asked post image preserve_from.
  certified preserve_from inputs effects laws image ==>
  (!R W r h. asked R W r h ==> inputs R W r h) ==>
  (!R W r h t. asked R W r h ==> entails (effects r h t) (promises preserve_from post r h t)) ==>
  conforms asked (promises preserve_from post) image
proof
  intro; unfold_at h1 [certified_def, conforms_def]
  unfold [conforms_def]; intro
  obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ effects r h u /\ promises preserve_from laws r h u"
  { apply h1 >> { assumption | { apply h2; assumption } } }
  exists "u"; split { assumption }; split { assumption }
  have law "entails (effects r h u) (promises preserve_from post r h u)" { apply h3 "R" "W" >> assumption }
  unfold_at law [entails_def]; apply h15; assumption
qed

define framed (writable:num -> bool) (before:num -> num) (after:num -> num) =
  !x. ~writable x ==> after x = before x;

theorem frame_empty: !permitted h. framed permitted h h
proof simp [framed_def] qed

theorem frame_store: !permitted h m i value.
  permitted i ==> framed permitted h m ==> framed permitted h (UPDATE m i value)
proof
  intro; unfold [framed_def]; intro
  have away "~(x = i)" { intro; unfold_at h3 [h4]; absurd }
  unfold_at h2 [framed_def]; rewrite [UPDATE_def, away, select_no]
  apply h2; assumption
qed

define viable (inputs:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) =
  ?r h. inputs (\i. T) (\i. T) r h;

define complete preserve_from inputs laws image =
  viable inputs /\
  certified preserve_from inputs (\r h t. T) laws image;

define byte_in base length x = base <= x /\ x < base + length;

theorem replace_contract: !accepted effect laws requested claim image preserve_from.
  certified preserve_from accepted effect laws image ==>
  viable requested ==>
  (!R W r h. requested R W r h ==> accepted R W r h) ==>
  (!R W r h x y. requested R W r h ==> laws r h x y ==> claim r h x y) ==>
  complete preserve_from requested claim image
proof
  intro; unfold_at h1 [certified_def]
  have lift "!R W r h t. requested R W r h ==> promises preserve_from laws r h t ==> promises preserve_from claim r h t"
  { intro; unfold_at h7 [promises_def]; unfold [promises_def]
    exists "v"; exists "m"; split { assumption }
    apply h4 "R" "W" >> assumption }
  unfold [complete_def]; split { assumption }
  unfold [certified_def]; split
  { unfold_at h1 [conforms_def]
    unfold [conforms_def]; intro
    obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ effect r h u /\ promises preserve_from laws r h u"
    { apply h1 >> { assumption | { apply h3; assumption } } }
    exists "u"; conjs >> { assumption | simp | { apply lift "R" "W"; assumption } } }
  intro
  have valid "runs R W (Mach r z c p h nf vf) t /\ effect r h t /\ promises preserve_from laws r h t"
  { apply h5 >> { assumption | { apply h3; assumption } } }
  cases valid; conjs >> { assumption | simp | { apply lift "R" "W" >> assumption } }
qed

theorem separate_points: !p n q m a b.
  separate p n q m ==> byte_in p n a ==> byte_in q m b ==> ~(a = b)
proof
  intro; unfold_at h2 [byte_in_def]; unfold_at h3 [byte_in_def]
  unfold_at h1 [separate_def]
  cases h1 >> arith
qed

theorem separate_reverse: !p n q m.
  separate p n q m ==> separate q m p n
proof
  intro; unfold_at h1 [separate_def]; unfold [separate_def]
  cases h1
  { right; left; assumption }
  { left; assumption }
  { right; right; right; assumption }
  { right; right; left; assumption }
qed

define live allowed h m =
  framed allowed h m /\ (!x. m x = h x \/ m x < 256);

theorem live_entry: !allowed h. live allowed h h
proof intro; unfold [live_def]; split { apply frame_empty }; intro; left; simp qed

theorem live_store: !allowed h m i v.
  live allowed h m ==> allowed i ==> v < 256 ==> live allowed h (UPDATE m i v)
proof
  intro; unfold_at h1 [live_def]; unfold [live_def]
  split { apply frame_store >> assumption }
  intro; cases "x = i"
  { right; simp [UPDATE_def] }
  rewrite [UPDATE_def, h5, select_no]; apply h4
qed

theorem live_frame: !allowed h m. live allowed h m ==> framed allowed h m
proof intro; unfold_at h1 [live_def]; assumption qed

theorem live_byte: !allowed h m x.
  live allowed h m ==> h x < 256 ==> m x < 256
proof
  intro; unfold_at h1 [live_def]
  have choice "m x = h x \/ m x < 256" { apply h3 }
  cases choice >> { assumption | arith }
qed

theorem live_read: !allowed h m x.
  live allowed h m ==> ~allowed x ==> m x = h x
proof intro; unfold_at h1 [live_def, framed_def]; apply h1; assumption qed

theorem apart_from: !p n q m a.
  separate p n q m ==> byte_in p n a ==> ~byte_in q m a
proof intro; have other "~(a = a)" { apply separate_points "p" "n" "q" "m" >> assumption }; arith qed

theorem neither: !p q. ~p ==> ~q ==> ~(p \/ q)
proof intro; cases h3 >> absurd qed

define interval_step (P:num -> (num -> num) -> num -> bool) i m k n =
  !j. P i m j ==> P k n j;

theorem advance_interval: !k i n after P m.
  (P i m i ==> P (i + 1) after i) ==> (!j. ~(j = i) ==> P i m j ==> P (i + 1) after j) ==>
  entails (k = i + 1 /\ n = after) (interval_step P i m k n)
proof
  intro; unfold [entails_def]; intro; unfold [interval_step_def]; rewrite [h3,h4]
  intro; cases "j = i"
  { rewrite [h6]; apply h1; simp_at h5 [h6]; assumption }
  { apply h2 >> assumption }
qed

theorem interval_invariant: !seed edge inv P.
  (!i a m j. seed i a m ==> P i m j) ==>
  (!i a m k b n. entails (edge i a m k b n) (interval_step P i m k n)) ==>
  !i a m pos. tracked seed edge inv i a m ==> P i m pos
proof
  intro; unfold_at h3 [tracked_def, visited_def]
  apply h3 "\x u w. P x w pos"
  { intro; apply h1 "k" "u" "h" "pos"; assumption }
  { intro; have step "interval_step P k h j n" {
      unfold_at h2 [entails_def]; apply h2 "k" "u" "h" "j" "b" "n"; assumption }
    unfold_at step [interval_step_def]; apply h7; assumption }
qed

define same_bytes (a:num -> num) x n (b:num -> num) y m =
  if n = m /\ (!k. k < n ==> a (x + k) = b (y + k)) then 1 else 0;

theorem equal_contents: !a x n b y m.
  n = m ==> (!k. 0 <= k ==> k < n ==> a (x + k) = b (y + k)) ==>
  same_bytes a x n b y m = 1
proof
  intro; unfold [same_bytes_def]
  apply take_yes { assumption } { intro; apply h2 >> { assumption | arith [arith_zero_le] } } { arith }
qed

theorem different_size: !a x n b y m.
  ~(n = m) ==> same_bytes a x n b y m = 0
proof
  intro; unfold [same_bytes_def]
  apply take_no { intro; absurd } { arith }
qed

theorem different_contents: !k a x n b y m.
  k < n ==> k < m ==> ~(a (x + k) = b (y + k)) ==>
  same_bytes a x n b y m = 0
proof
  intro; unfold [same_bytes_def]
  apply take_no { intro; have same "a (x + k) = b (y + k)" { apply h5; assumption }; absurd }
  { arith }
qed
