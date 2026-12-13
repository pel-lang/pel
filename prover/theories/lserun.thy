theorem lse_via: !R W s q g (F:(num -> num) -> bool) lo hi.
  untouched W lo hi ==>
  (?u. reaches (within lo hi (fetch (memory s))) R W s u /\
       at u (\k z c p h. p = q /\ h = g /\ F k)) ==>
  ?k z c nf vf. runs R W s (Mach k z c q g nf vf) /\ F k
proof
  intro; use mach_cases "u"
  unfold_at h3 [h4, at_def]; unfold_at h2 [h4, h3, h5]
  exists "x0" "x1" "x2" "x5" "x6"; split
  { apply start_conv "R" "W" "lo" "hi" "memory s" >> { assumption | intro >> simp } }
  { assumption }
qed

theorem lse_more: !R W s t. runs R W s t ==> !u. runs R W t u ==> runs R W s u
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem lse_chain: !R W s t u v. runs R W s t /\ runs R W t u /\ runs R W u v ==> runs R W s v
proof
  intro; note first lse_more "R" "W" "s" "t"; note next lse_more "R" "W" "t" "u"
  apply first; apply next; assumption
qed

theorem lse_align: !sp. MOD (sp + 48) 16 = 0 ==> MOD sp 16 = 0
proof
  intro
  have pos "0 < 16" { simp }
  note d div_mod "sp + 48" "16"
  have three "3 <= DIV (sp + 48) 16" { arith }
  note e diff_spec "DIV (sp + 48) 16" "3"
  apply arith_mod "sp" "16" "DIFF (DIV (sp + 48) 16) 3" "0" { arith } { simp }
qed

theorem lse_aligned: !p. aligned p ==>
  aligned (p + 4) /\ aligned (p + 40) /\ aligned (p + 72) /\ aligned (p + 76) /\ aligned (p + 92)
proof
  intro
  have a "aligned (p + 4 * 10)" { apply aligned_far; assumption }
  have b "aligned (p + 4 * 18)" { apply aligned_far; assumption }
  have d "aligned (p + 4 * 19)" { apply aligned_far; assumption }
  have e "aligned (p + 4 * 23)" { apply aligned_far; assumption }
  simp_at a []; simp_at b []; simp_at d []; simp_at e []
  conjs >> { assumption | apply aligned_next; assumption }
qed

define lse_function image len need P E =
  (!R W h p r z c nf vf.
    loaded image h p /\ aligned p /\ p + len < WORD /\ untouched W p (p + len) /\
    fine r h /\ stack R W r need /\ P (r 0) (r 1) (r 2) ==>
    ?k z1 c1 g nf1 vf1. runs R W (Mach r z c p h nf vf) (Mach k z1 c1 (r 30) g nf1 vf1) /\
      E (r 0) (r 1) (r 2) (k 0) /\ abi k r /\ (!x. ~(r 31 <= x + need /\ x < r 31) ==> g x = h x));

define lse_total P = (!x a b. x < WORD /\ a < WORD /\ b < WORD ==> P x a b);

define lse_text image len h p =
  (aligned p /\ p + 92 + len < WORD /\
   loaded lse_ldar h p /\ loaded lse_prefix h (p + 4) /\ loaded lse_suffix h (p + 40) /\
   loaded lse_casal h (p + 72) /\ loaded lse_leave h (p + 76) /\
   loaded image h (p + 92) /\ blen image = len);

theorem lse_installed: !image len h p.
  loaded (lse_image image) h p /\ aligned p /\ p + (92 + len) < WORD /\ blen image = len ==>
  lse_text image len h p
proof
  intro
  have sz "blen lse_ldar = 4 /\ blen lse_prefix = 36 /\ blen lse_suffix = 32 /\ blen lse_casal = 4 /\ blen lse_leave = 16 /\ size lse_save = 36 /\ size lse_restore = 32 /\ size lse_return = 16"
    { apply lse_sizes }
  cases sz
  simp_at h1 [lse_image_def, loaded_join, add_assoc]
  unfold [lse_text_def]; conjs >> { assumption | arith | simp }
qed

theorem lse_text_same: !image len h p g.
  lse_text image len h p /\ (!q. p <= q /\ q < p + 92 + len ==> g q = h q) ==>
  lse_text image len g p
proof
  intro; unfold_at h1 [lse_text_def]; unfold [lse_text_def]
  conjs >> { assumption |
    apply_some loaded_kept { assumption } { intro; simp_at h12 [lse_sizes]; apply h2 >> arith } }
qed

theorem lse_frame_same: !R W h g (r:num -> num) need p e.
  untouched W p e /\ stack R W r need /\
  (!q. ~(r 31 <= q + need /\ q < r 31) ==> g q = h q) ==>
  !q. p <= q /\ q < e ==> g q = h q
proof
  intro; unfold_at h1 [untouched_def]; unfold_at h2 [stack_def]
  apply h3; intro
  have no "~W q" { apply h1 >> assumption }
  use h7 "q"; apply no; assumption
qed

theorem lse_space: !R W r sp need.
  stack R W r (48 + need) /\ r 31 = sp + 48 ==>
  MOD sp 16 = 0 /\ (!q. sp <= q /\ q < sp + 48 ==> R q) /\
  (!q. sp <= q /\ q < sp + 48 ==> W q) /\
  (!j. j 31 = sp ==> stack R W j need)
proof
  intro; unfold_at h1 [stack_def, h2]; conjs
  { apply lse_align; assumption }
  { intro; have rw "R q /\ W q" { apply h4 >> arith }; cases rw; assumption }
  { intro; have rw "R q /\ W q" { apply h4 >> arith }; cases rw; assumption }
  { intro; unfold [stack_def, h5]; conjs { apply lse_align; assumption } { arith } { intro; apply h4 >> arith } }
qed

theorem lse_first: !R W h p r z c nf vf sp.
  loaded lse_prefix h (p + 4) /\ aligned (p + 4) /\ untouched W p (p + 92) /\
  p + 92 < WORD /\ r 31 = sp + 48 /\ sp + 48 < WORD /\
  MOD sp 16 = 0 /\ (!q. sp <= q /\ q < sp + 48 ==> W q) ==>
  ?j z1 c1 nf1 vf1.
    runs R W (Mach r z c (p + 4) h nf vf) (Mach j z1 c1 (p + 92) (lse_push h sp r) nf1 vf1) /\
    lse_callee p sp r j
proof
  intro; apply lse_via "R" "W" "Mach r z c (p + 4) h nf vf" "p + 92" "lse_push h sp r" "lse_callee p sp r" "p" "p + 92"
  { assumption }
  { rewrite [memory_def]; apply lse_enter
    { apply installed_within { apply lse_prefix_decode >> assumption } { arith } { simp [lse_sizes]; arith } }
    { assumption } { assumption } { assumption } { assumption } { assumption } }
qed

theorem lse_last: !R W h p k z c nf vf sp j r.
  loaded lse_suffix h (p + 40) /\ aligned (p + 40) /\ untouched W p (p + 92) /\
  p + 92 < WORD /\ r 31 = sp + 48 /\ sp + 48 < WORD /\ MOD sp 16 = 0 /\
  (!q. sp <= q /\ q < sp + 48 ==> R q) /\ lse_callee p sp r j /\ abi k j /\ lse_slots h sp r ==>
  ?b z1 c1 nf1 vf1.
    runs R W (Mach k z c (p + 40) h nf vf) (Mach b z1 c1 (p + 72) h nf1 vf1) /\
    lse_prepared r (k 0) b
proof
  intro; apply lse_via "R" "W" "Mach k z c (p + 40) h nf vf" "p + 72" "h" "lse_prepared r (k 0)" "p" "p + 92"
  { assumption }
  { rewrite [memory_def]
    apply lse_pop "within p (p + 92) (fetch h)" "R" "W" "p" "k" "z" "c" "h" "nf" "vf" "sp" "j" "r" >>
      { assumption | apply installed_within { apply lse_suffix_decode >> assumption } { arith } { simp [lse_sizes]; arith } } }
qed

define lse_callback image len need E =
  (!R W h p r z c nf vf sp j.
    lse_text image len h p /\ untouched W p (p + 92 + len) /\
    fine j h /\ stack R W j need /\ lse_callee p sp r j ==>
    ?k z1 c1 g nf1 vf1. runs R W (Mach j z c (p + 92) h nf vf) (Mach k z1 c1 (p + 40) g nf1 vf1) /\
      E (r 8) (r 1) (r 2) (k 0) /\ abi k j /\ (!x. ~(sp <= x + need /\ x < sp) ==> g x = h x));

theorem lse_invoke: !image len need P E.
  lse_total P /\ lse_function image len need P E ==> lse_callback image len need E
proof
  intro; unfold_at h1 [lse_total_def]; unfold_at h2 [lse_function_def]
  unfold [lse_callback_def]; intro
  have arg "P (j 0) (j 1) (j 2)" { unfold_at h5 [fine_def]; apply h1 >> apply h5 }
  have ut "untouched W (p + 92) (p + 92 + len)"
    { unfold_at h4 [untouched_def]; unfold [untouched_def]; intro; apply h4 "q" >> { assumption | arith } }
  unfold_at h3 [lse_text_def]
  have al "aligned (p + 92)" { use lse_aligned "p"; assumption }
  use h2 "R" "W" "h" "p + 92" "j" "z" "c" "nf" "vf"
  unfold_at h7 [lse_callee_def]
  simp_at h16 []; simp_at h17 []; simp_at h19 []
  exists "k" "z1" "c1" "g" "nf1" "vf1"
  conjs >> { assumption | simp }
qed

theorem lse_ro: !W p len. untouched W p (p + 92 + len) ==> untouched W p (p + 92)
proof
  intro; unfold_at h1 [untouched_def]; unfold [untouched_def]; intro; apply h1 "q" >> { assumption | arith }
qed

theorem lse_keep: !image len W h p g sp need.
  lse_text image len h p /\ untouched W p (p + 92 + len) /\
  (!q. sp <= q + need /\ q < sp ==> W q) /\
  (!q. ~(sp <= q + need /\ q < sp) ==> g q = h q) ==>
  lse_text image len g p
proof
  intro; unfold_at h2 [untouched_def]
  apply lse_text_same "image" "len" "h" { assumption }
  { intro; apply h4; intro; use h2 "q"; apply h9; apply h3 >> assumption }
qed

theorem lse_push_fine: !R W r z c p h nf vf k z1 c1 q g nf1 vf1.
  runs R W (Mach r z c p h nf vf) (Mach k z1 c1 q g nf1 vf1) /\ fine r h ==> fine k g
proof
  intro; apply fines_fine "k" "z1" "c1" "q" "g" "nf1" "vf1"
  apply runs_fine "R" "W" "Mach r z c p h nf vf" >> { assumption | { rewrite [fines_def]; assumption } }
qed

theorem lse_both: !r sp need h g.
  r 31 = sp + 48 /\ fine r h /\
  (!q. ~(sp <= q + need /\ q < sp) ==> g q = lse_push h sp r q) ==>
  lse_slots g sp r /\ (!q. ~(r 31 <= q + (48 + need) /\ q < r 31) ==> g q = h q)
proof
  intro; use lse_stack "h" "sp" "r"
  split
  { apply lse_slots_kept "lse_push h sp r" { assumption } { intro; apply h3; intro; arith } }
  { intro
    have low "~(sp <= q + need /\ q < sp)" { intro; apply h6 >> arith }
    have high "~(sp <= q /\ q < sp + 48)" { intro; apply h6 >> arith }
    use h3 "q"; use h5 "q"; simp }
qed

theorem lse_compute: !image len need E R W h p r z c nf vf sp.
  lse_callback image len need E /\ lse_text image len h p /\ untouched W p (p + 92 + len) /\
  fine r h /\ stack R W r (48 + need) /\ r 31 = sp + 48 ==>
  ?b z2 c2 g nf2 vf2 v.
    runs R W (Mach r z c (p + 4) h nf vf) (Mach b z2 c2 (p + 72) g nf2 vf2) /\
    lse_prepared r v b /\ E (r 8) (r 1) (r 2) v /\
    (!q. ~(r 31 <= q + (48 + need) /\ q < r 31) ==> g q = h q)
proof
  intro
  have prefix "loaded lse_prefix h (p + 4)" { unfold_at h2 [lse_text_def]; assumption }
  have al "aligned p" { unfold_at h2 [lse_text_def]; assumption }
  have lim "p + 92 < WORD" { unfold_at h2 [lse_text_def]; arith }
  have top "sp + 48 < WORD" { unfold_at h4 [fine_def]; use h4 "31"; arith }
  use lse_aligned "p"
  use lse_ro "W" "p" "len"
  use lse_space "R" "W" "r" "sp" "need"
  use lse_first "R" "W" "h" "p" "r" "z" "c" "nf" "vf" "sp"
  have good "fine j (lse_push h sp r)" { apply_some lse_push_fine >> assumption }
  have rest "stack R W j need" { apply h16; unfold_at h18 [lse_callee_def]; assumption }
  have txt "lse_text image len (lse_push h sp r) p"
    { apply lse_keep "image" "len" "W" "h" "p" "lse_push h sp r" "sp + 48" "48"
      { assumption } { assumption }
      { intro; apply h15 >> arith }
      { intro; use lse_stack "h" "sp" "r"; apply h21; intro; apply h19 >> arith } }
  unfold_at h1 [lse_callback_def]
  use h1 "R" "W" "lse_push h sp r" "p" "r" "z1" "c1" "nf1" "vf1" "sp" "j"
  use lse_both "r" "sp" "need" "h" "g"
  have suffix "loaded lse_suffix g (p + 40)"
    { have saved "lse_text image len g p"
        { apply lse_text_same "image" "len" "h" { assumption } { apply lse_frame_same "R" "W" "h" "g" "r" "48 + need" >> assumption } }
      unfold_at saved [lse_text_def]; assumption }
  use lse_last "R" "W" "g" "p" "k" "z1'" "c1'" "nf1'" "vf1'" "sp" "j" "r"
  exists "b" "z1''" "c1''" "g" "nf1''" "vf1''" "k 0"
  conjs >> { assumption | { apply_some lse_chain >> assumption } }
qed
