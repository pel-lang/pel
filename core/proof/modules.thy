theorem widen: !f R W s t. reaches f R W s t ==>
  !g. (!p. f p = Undefined \/ g p = f p) ==> reaches g R W s t
proof
  apply reaches_induct
  { intro; apply reaches_rule1 }
  { intro; use mach_cases "s"
    have rest "reaches g R W (step s f R W) t" { apply h1; assumption }
    note here h2 "x3"
    cases here
    { have eq "step s f R W = s" { rewrite [h3, step_def, h4, go_def] }
      unfold_at rest [eq]; assumption }
    { apply reaches_rule2
      have eq "step s g R W = step s f R W" { rewrite [h3, step_def, h4] }
      rewrite [eq]; assumption } }
qed

theorem widen_range: !lo hi a b f R W s t.
  reaches (within a b f) R W s t ==>
  lo <= a ==> b <= hi ==> reaches (within lo hi f) R W s t
proof
  intro; apply widen "within a b f" "R" "W" "s" "t" { assumption }
  intro; unfold [within_def]; cases "a <= p /\ p + 4 <= b"
  { right; have ok "lo <= p /\ p + 4 <= hi" { split >> arith }
    simp }
  { left; simp }
qed

primrec join:
  (!y. join End y = y) /\
  (!b x y. join (Byte b x) y = Byte b (join x y));

theorem grouped_size: !xs ys. extent (join xs ys) = extent xs + extent ys
proof
  apply bytes_induct
  { intro; simp [join_def, extent_def] }
  { intro; simp [join_def, extent_def]; arith }
qed

theorem grouped_load: !xs ys h p. loaded (join xs ys) h p ==>
  loaded xs h p /\ loaded ys h (p + extent xs)
proof
  apply bytes_induct
  { intro; simp_at h1 [join_def]; simp [loaded_def,extent_def] }
  { intro; unfold_at h2 [join_def, loaded_def]
    note rest h1 "ys" "h" "p + 1"
    cases rest
    split { unfold [loaded_def]; split >> assumption }
    have shift "p + extent (Byte x0 x1) = p + 1 + extent x1" { unfold [extent_def]; arith }
    rewrite [shift]; assumption }
qed

theorem invoke_target: !input law target preserve_from R W r z c p h nf vf lo hi P.
  complete preserve_from input law target ==>
  aligned p ==> loaded target h p ==> lo <= p ==> p + extent target <= hi ==>
  hi < WORD ==> untouched W lo hi ==>
  (r 30 < p \/ hi <= r 30) ==> input R W r h ==>
  (!t. promises preserve_from law r h t ==> P t) ==>
  returns (within lo hi (fetch h)) R W (Mach r z c p h nf vf) P
proof
  intro; unfold_at h1 [complete_def, certified_def, conforms_def]
  have unchanged "untouched W p (p + extent target)" {
    unfold [untouched_def]; intro; unfold_at h7 [untouched_def]; apply h7 "q" >> { arith | assumption } }
  have outside "r 30 < p \/ p + extent target <= r 30" {
    cases h8 { left; arith } { right; arith } }
  obtain "?t. reaches (within p (p + extent target) (fetch h)) R W (Mach r z c p h nf vf) t /\ runs R W (Mach r z c p h nf vf) t /\ T /\ promises preserve_from law r h t"
  { apply h11 >> { assumption | arith } }
  unfold [returns_def]; exists "t"; split
  { apply widen_range "lo" "hi" "p" "p + extent target" >> assumption }
  { apply h10; assumption }
qed

theorem refine_result: !before after r h t preserve_from.
  (!v m. before r h v m ==> after r h v m) ==>
  entails (promises preserve_from before r h t) (promises preserve_from after r h t)
proof
  intro; unfold [entails_def]; intro; unfold_at h2 [promises_def]
  unfold [promises_def]; exists "v"; exists "m"; split { assumption } { apply h1; assumption }
qed

define callee preserve_from input law f R W p h ret =
  !q z c nf vf P. (q 30 = ret \/ q 30 < p) ==> input R W q h ==> (!t. promises preserve_from law q h t ==> P t) ==>
    returns f R W (Mach q z c p h nf vf) P;

theorem invoke: !input law ret preserve_from f R W p h r z c nf vf P.
  callee preserve_from input law f R W p h ret ==> r 30 = ret ==> input R W r h ==>
  (!t. promises preserve_from law r h t ==> P t) ==>
  returns f R W (Mach r z c p h nf vf) P
proof intro; unfold_at h1 [callee_def]; apply h1 { left; assumption } { assumption } { assumption } qed

theorem link_call: !entry effect code n front accepted claim target preserve_from.
  complete preserve_from accepted claim target ==>
  extent front = n ==>
  size code = n ==>
  (!p. aligned p ==> aligned (p + n)) ==>
  (!h p. aligned p /\ loaded front h p ==> installed code (fetch h) p) ==>
  (!f R W r z c p h nf vf.
    installed code f p ==> p + n < WORD ==> entry R W r h ==>
    callee preserve_from accepted claim f R W (p + n) h (r 30) ==>
    returns f R W (Mach r z c p h nf vf) (effect r h)) ==>
  conforms entry effect (join front target)
proof
  intro; unfold [conforms_def]; rewrite [grouped_size, h2]; intro
  have parts "loaded front h p /\ loaded target h (p + extent front)" { apply grouped_load; assumption }
  unfold_at parts [h2]; apply from_returns { assumption }
  apply h6
  { apply installed_within { apply h5 >> assumption } { arith } { arith } }
  { arith }
  { assumption }
  { unfold [callee_def]; intro
    apply invoke_target "accepted" "claim" "target" "preserve_from" >>
      { assumption | arith | { apply h4; assumption } |
        { cases h15
          { cases h11 >> { { left; arith } | { right; arith } } }
          { left; assumption } } } }
qed


theorem same_observation: !t q v m r preserve_from keep.
  observed t preserve_from q v m ==> preserve_from <= keep ==> keep <= 30 ==>
  (!j. keep <= j ==> q j = r j) ==> observed t keep r v m
proof
  apply mach_induct; intro; unfold_at h1 [observed_def]
  have link "q 30 = r 30" { apply h4; assumption }
  unfold [observed_def]; conjs >> { assumption | arith | { intro; have prior "x0 i = q i" { apply h7 >> { assumption | arith } }; have after "q i = r i" { apply h4; assumption }; arith } }
qed

theorem forward_result: !law q r preserve_from keep h t after.
  (!j. keep <= j ==> q j = r j) ==>
  (!v m. law q h v m ==> after r h v m) ==>
  promises preserve_from law q h t ==> preserve_from <= keep ==> keep <= 30 ==> promises keep after r h t
proof
  intro; unfold_at h3 [promises_def]; unfold [promises_def]
  exists "v"; exists "m"; split
  { apply same_observation "t" "q" "v" "m" "r" "preserve_from" "keep" >> assumption }
  { apply h2; assumption }
qed

theorem forward_call: !input law r preserve_from keep after f R W p h q z c nf vf P.
  callee preserve_from input law f R W p h (r 30) ==> q 30 = r 30 ==> input R W q h ==>
  (!j. keep <= j ==> q j = r j) ==>
  (!v m. law q h v m ==> after r h v m) ==>
  (!t. promises keep after r h t ==> P t) ==> preserve_from <= keep ==> keep <= 30 ==>
  returns f R W (Mach q z c p h nf vf) P
proof
  intro; apply invoke "input" "law" "r 30" "preserve_from" { assumption } { assumption } { assumption }
  intro; apply h6; apply forward_result "law" "q" "r" "preserve_from" "keep" >> assumption
qed

theorem returns_through: !f R W s t. reaches f R W s t ==>
  !P. returns f R W t P ==> returns f R W s P
proof
  apply reaches_induct
  { intro; assumption }
  { intro; have via "returns f R W (step s f R W) P" { apply h1; assumption }
    unfold_at via [returns_def]; unfold [returns_def]; exists "t'"; split
    { apply reaches_rule2; assumption } { assumption } }
qed

theorem bind_returns: !Q f R W s P.
  returns f R W s Q ==> (!t. Q t ==> returns f R W t P) ==>
  returns f R W s P
proof
  intro; unfold_at h1 [returns_def]
  apply returns_through "f" "R" "W" "s" "t" { assumption }
  apply h2; assumption
qed

theorem resume_target: !t q law f R W h P.
  promises 16 law q h t ==>
  (!v m u z c nf vf. u 0 = v ==> (!j. 16 <= j ==> ~scratch j ==> u j = q j) ==>
     law q h v m ==> returns f R W (Mach u z c (q 30) m nf vf) P) ==>
  returns f R W t P
proof
  apply mach_induct; intro; unfold_at h1 [promises_def, observed_def]
  rewrite [h1, h4]; apply h2 "v" >> assumption
qed

theorem invoke_then: !input law ret f R W p h q z c nf vf P.
  callee 16 input law f R W p h ret ==> q 30 < p ==> input R W q h ==>
  (!v m u z2 c2 nf2 vf2. u 0 = v ==> (!j. 16 <= j ==> ~scratch j ==> u j = q j) ==>
    law q h v m ==> returns f R W (Mach u z2 c2 (q 30) m nf2 vf2) P) ==>
  returns f R W (Mach q z c p h nf vf) P
proof
  intro; unfold_at h1 [callee_def]
  apply bind_returns "promises 16 law q h"
  { apply h1 { right; assumption } { assumption } { intro; assumption } }
  intro; apply resume_target "t" "q" "law" "f" "R" "W" "h" >> assumption
qed

define through law r h (next:num -> bool) =
  ?reply. law r h reply h /\ next reply;

theorem on_call: !law r h next goal.
  (!reply. law r h reply h ==> entails (next reply) goal) ==>
  entails (through law r h next) goal
proof
  intro; unfold [entails_def]; intro; unfold_at h2 [through_def]
  have use "entails (next reply) goal" { apply h1; assumption }
  unfold_at use [entails_def]; apply h4; assumption
qed

theorem read_call: !input law r after f R W p h q z c nf vf P.
  callee 16 input law f R W p h (r 30) ==> q 30 < p ==> input R W q h ==>
  (!reply m. law q h reply m ==> m = h /\ after r h reply h) ==>
  (!reply u z2 c2 nf2 vf2. u 0 = reply ==> (!j. 16 <= j ==> ~scratch j ==> u j = q j) ==>
    after r h reply h ==> returns f R W (Mach u z2 c2 (q 30) h nf2 vf2) P) ==>
  returns f R W (Mach q z c p h nf vf) P
proof
  intro; apply invoke_then "input" "law" "r 30" { assumption } { assumption } { assumption }
  intro; have fact "m = h /\ after r h v h" { apply h4; assumption }
  cases fact; rewrite [h9]; apply h5 "v" >> assumption
qed

theorem restored_call: !input law r arg after f R W p h q z c nf vf P.
  callee 16 input law f R W p h (r 30) ==> q 30 < p ==> input R W q h ==>
  q 16 = r 30 ==> q 17 = arg ==>
  (!j. 18 <= j ==> ~scratch j ==> ~(j = 30) ==> q j = r j) ==>
  (!reply m. law q h reply m ==> m = h /\ after r h reply h) ==>
  (!reply u z2 c2 nf2 vf2. u 0 = reply ==> u 16 = r 30 ==> u 17 = arg ==>
    (!j. 18 <= j ==> ~scratch j ==> ~(j = 30) ==> u j = r j) ==>
    after r h reply h ==> returns f R W (Mach u z2 c2 (q 30) h nf2 vf2) P) ==>
  returns f R W (Mach q z c p h nf vf) P
proof
  intro; apply read_call "input" "law" "r" "after" { assumption } { assumption } { assumption } { assumption }
  intro; apply h8 "reply"
  { assumption }
  { have same "u 16 = q 16" { apply h10 { arith } { simp [scratch_def] } }; arith }
  { have same "u 17 = q 17" { apply h10 { arith } { simp [scratch_def] } }; arith }
  { intro; have left "u j = q j" { apply h10 >> { assumption | arith } }
    have right "q j = r j" { apply h6 >> assumption }; arith }
  { assumption }
qed

theorem span_end: !base n h. ordinary base n h ==> base + n < WORD
proof intro; unfold_at h1 [ordinary_def]; assumption qed

theorem ordinary_view: !base limit h start n.
  ordinary base limit h ==> start + n <= limit ==> ordinary (base + start) n h
proof
  intro; unfold [ordinary_def]; split
  { have bound "base + limit < WORD" { apply span_end "base" "limit" "h"; assumption }
    arith }
  intro; have shift "base + start + i = base + (start + i)" { arith }
  rewrite [shift]; apply typed_at "base" "limit" "h" "start + i" >> { assumption | arith }
qed

theorem permits_view: !base limit R start n.
  permits R base limit ==> start + n <= limit ==> permits R (base + start) n
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def]; intro
  have shift "base + start + i = base + (start + i)" { arith }
  rewrite [shift]; apply h1; arith
qed

theorem separate_views: !p n q m a x b y.
  separate p n q m ==> p <= a ==> a + x <= p + n ==> q <= b ==> b + y <= q + m ==>
  separate a x b y
proof
  intro; unfold_at h1 [separate_def]; unfold [separate_def]
  cases h1 { left; arith }
  { right; left; arith }
  { right; right; left; arith } { right; right; right; arith }
qed

theorem frame_at: !w h m x. framed w h m ==> ~w x ==> m x = h x
proof intro; unfold_at h1 [framed_def]; apply h1; assumption qed

theorem frame_widen: !w big h m.
  framed w h m ==> (!x. w x ==> big x) ==> framed big h m
proof
  intro; unfold [framed_def]; intro; apply frame_at "w"
  { assumption }
  intro; apply h3; apply h2; assumption
qed

define rebind args post r h = post (args r h) h;

theorem ordinary_prefix: !base limit h n.
  ordinary base limit h ==> n <= limit ==> ordinary base n h
proof
  intro; have sub "ordinary (base + 0) n h" {
    apply ordinary_view "base" "limit" "h" "0" "n" >> { assumption | arith } }
  unfold_at sub [add_zero]; assumption
qed

theorem permits_prefix: !base limit R n.
  permits R base limit ==> n <= limit ==> permits R base n
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def]; intro; apply h1; arith
qed
