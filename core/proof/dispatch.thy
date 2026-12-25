theorem enter_component: !image input effect R W r z c p h nf vf lo hi.
  conforms input effect image ==>
  aligned p ==> loaded image h p ==> lo <= p ==> p + extent image <= hi ==>
  hi < WORD ==> untouched W lo hi ==>
  (r 30 < lo \/ hi <= r 30) ==> input R W r h ==>
  returns (within lo hi (fetch h)) R W (Mach r z c p h nf vf) (effect r h)
proof
  intro; unfold_at h1 [conforms_def]
  have unchanged "untouched W p (p + extent image)" {
    unfold [untouched_def]; intro; unfold_at h7 [untouched_def]; apply h7 "q" >> { arith | assumption } }
  have outside "r 30 < p \/ p + extent image <= r 30" {
    cases h8 { left; arith } { right; arith } }
  obtain "?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\ runs R W (Mach r z c p h nf vf) t /\ effect r h t"
  { apply h1 >> { assumption | arith } }
  unfold [returns_def]; exists "t"; split
  { apply widen_range "lo" "hi" "p" "p + extent image" >> assumption }
  { assumption }
qed

theorem select_component: !slot ia ea ib eb front left right n.
  conforms ia ea left ==> conforms ib eb right ==>
  extent front = 4 ==> extent left = n ==>
  (!p. aligned p ==> aligned (p + 4 + n)) ==>
  (!h p. aligned p /\ loaded front h p ==> installed (Cons (Cbz slot (4 + n)) Nil) (fetch h) p) ==>
  conforms (\R W r h. if r slot = 0 then ib R W r h else ia R W r h)
    (\r h t. if r slot = 0 then eb r h t else ea r h t)
    (join front (join left right))
proof
  intro; unfold [conforms_def]; rewrite [grouped_size, h3, h4]; intro
  have parts "loaded front h p /\ loaded (join left right) h (p + extent front)"
    { apply grouped_load; assumption }
  unfold_at parts [h3]
  have parts2 "loaded left h (p + 4) /\ loaded right h (p + 4 + extent left)"
    { apply grouped_load; assumption }
  unfold_at parts2 [h4]
  have op "installed (Cons (Cbz slot (4 + n)) Nil) (fetch h) p" { apply h6 >> assumption }
  unfold_at op [installed_def]
  have first "within p (p + (4 + (n + extent right))) (fetch h) p = Cbz slot (4 + n)"
  { have ok "p <= p /\ p + 4 <= p + (4 + (n + extent right))" { split >> arith }
    unfold [within_def]; rewrite [ok]; simp }
  apply from_returns { assumption }
  apply enter "Cbz slot (4 + n)" { assumption }
  have zero "WADD p (4 + n) = p + 4 + n" { apply wadd_small >> arith }
  have other "WADD p 4 = p + 4" { apply wadd_small >> arith }
  rewrite [go_def, zero, other]
  cases "r slot = 0"
  { simp_at h12; simp; apply enter_component "right" "ib" >> { assumption | arith | { apply h5; assumption } | simp } }
  { have a "aligned (p + 4)" { unfold_at h7 [aligned_def]; unfold [aligned_def]; exists "k + 1"; arith }
    simp_at h12; simp; apply enter_component "left" "ia" >> { assumption | arith | simp } }
qed

theorem route_choice: !slot front left right n zero other.
  extent front = 4 ==> extent left = n ==>
  (!p. aligned p ==> aligned (p + 4 + n)) ==>
  (!h p. aligned p /\ loaded front h p ==> installed (Cons (Cbz slot (4 + n)) Nil) (fetch h) p) ==>
  zero right ==> other left ==> routes slot zero other (join front (join left right))
proof
  intro; unfold [routes_def]
  split { exists "right"; assumption }
  split { exists "left"; assumption }
  intro
  apply select_component "slot" "ib" "eb" "ia" "ea" "front" "left" "right" "n"
  { apply h8; assumption } { apply h7; assumption }
  { assumption } { assumption } { assumption } { assumption }
qed

theorem dispatch_end: extent End = 0
proof simp [extent_def] qed

theorem dispatch_word: !a b c d rest.
  extent (Byte a (Byte b (Byte c (Byte d rest)))) = extent rest + 4
proof intro; unfold [extent_def]; arith qed

theorem dispatch_ready: !slot n count off a b c d right left zero other.
  4 * count = n ==> 4 + n = off ==> understood (word a b c d) = Cbz slot off ==>
  extent left = n ==> zero right ==> other left ==>
  routes slot zero other (join (Byte a (Byte b (Byte c (Byte d End)))) (join left right))
proof
  intro; apply route_choice "slot" "Byte a (Byte b (Byte c (Byte d End)))" "left" "right" "n"
  { simp [extent_def] }
  { assumption }
  { intro; unfold_at h7 [aligned_def]; unfold [aligned_def]; exists "k + count + 1"; arith }
  { rewrite [h2]; apply load_word { assumption }
    intro; apply load_nil >> assumption }
  { assumption } { assumption }
qed

theorem dispatch_join: !a b c. join (join a b) c = join a (join b c)
proof
  apply bytes_induct
  { intro; simp [join_def] }
  { intro; simp [join_def] }
qed

theorem dispatch_contract: !slot zero other ia ea ib eb image.
  routes slot zero other image ==>
  (!a. zero a ==> conforms ia ea a) ==>
  (!b. other b ==> conforms ib eb b) ==>
  conforms (\R W r h. if r slot = 0 then ia R W r h else ib R W r h)
    (\r h t. if r slot = 0 then ea r h t else eb r h t) image
proof
  intro; unfold_at h1 [routes_def]
  apply h5 >> assumption
qed

theorem dispatch_id: !b (x:bool). (if b then x else x) = x
proof intro; cases "b" >> simp qed

theorem dispatch_same: !slot choice input effect image.
  routes slot choice choice image ==>
  (!a. choice a ==> conforms input effect a) ==>
  conforms input effect image
proof
  intro
  have ok "conforms (\R W r h. if r slot = 0 then input R W r h else input R W r h) (\r h t. if r slot = 0 then effect r h t else effect r h t) image"
  { apply dispatch_contract "slot" "choice" "choice" "input" "effect" "input" "effect" >> assumption }
  unfold_at ok [conforms_def, dispatch_id]; unfold [conforms_def]; assumption
qed

theorem dispatch_restore: !slot choice image k input law.
  routes slot choice choice image ==>
  (!a. choice a ==> complete k input law a) ==>
  complete k input law image
proof
  intro
  have ok "conforms input (\r h t. T /\ promises k law r h t) image"
  { apply dispatch_same "slot" "choice" { assumption }
    intro; have full "complete k input law a" { apply h2; assumption }
    unfold_at full [complete_def, certified_def]; assumption }
  have cert "certified k input (\r h t. T /\ promises k law r h t) law image"
  { apply certify
    { unfold [entails_def]; intro; assumption }
    { assumption } }
  apply replace_contract "input" "\r h t. T /\ promises k law r h t" "law"
  { assumption }
  { unfold_at h1 [routes_def]
    have full "complete k input law a" { apply h2; assumption }
    unfold_at full [complete_def]; assumption }
  { intro; assumption }
  { intro; assumption }
qed

theorem dispatch_callable: !slot image k input law ready choice.
  choice = (\body. ready /\ complete k input law body) ==>
  routes slot choice choice image ==>
  choice image
proof
  intro; rewrite [h1]; split
  { unfold_at h2 [routes_def]; unfold_at h2 [h1]; assumption }
  { apply dispatch_restore "slot" "choice" { assumption }
    intro; unfold_at h3 [h1]; assumption }
qed

theorem dispatch_complete: !slot image k input law choice.
  choice = (\body. complete k input law body) ==>
  routes slot choice choice image ==>
  choice image
proof
  intro; rewrite [h1]
  apply dispatch_restore "slot" "choice" { assumption }
  intro; unfold_at h3 [h1]; assumption
qed

theorem dispatch_effect: !slot image input effect choice.
  choice = (\body. conforms input effect body) ==>
  routes slot choice choice image ==>
  choice image
proof
  intro; rewrite [h1]
  apply dispatch_same "slot" "choice" { assumption }
  intro; unfold_at h3 [h1]; assumption
qed
