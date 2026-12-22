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

theorem affirmative: !p. ~~p ==> p
proof intro; simp_at h1 [not_not]; assumption qed

theorem transfer_fact: !p q. (p <=> q) ==> q ==> p
proof intro; simp qed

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
