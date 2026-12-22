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

theorem select_yes: !(x:'a) y. (if T then x else y) = x
proof intro; simp qed
theorem select_no: !(x:'a) y. (if F then x else y) = y
proof intro; simp qed

define entails (a:bool) (b:bool) = (a ==> b);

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
