define region_bounds s n m x =
  (sq_len s <= region_limit /\ 0 < sq_len s /\ n <= sq_len s /\ 0 < m /\ m <= sq_len s /\ x < WORD);

define region_interface P E =
  ((!s n m x. region_bounds s n m x ==> P s n m x) /\
   (!s n m x u v. region_bounds s n m x /\ sq_len u = sq_len s /\ E s n m x u v ==> v < 18446744073709551615));

define region_function image size need P E =
  (!R W h p r z w nf vf.
   loaded image h p /\ aligned p /\ p + size < WORD /\ untouched W p (p + size) /\
   fine r h /\ stack R W r need /\
   r 0 + r 1 < WORD /\ r 1 < 9223372036854775808 /\
   (!i. i < r 1 ==> R (r 0 + i) /\ W (r 0 + i) /\ ~(r 31 <= r 0 + i + need /\ r 0 + i < r 31)) /\
   P (sq_of (r 1) (view r h 0)) (r 2) (r 3) (r 4) ==>
   ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\
     (?u. (sq_len u = r 1 /\ (!i. i < r 1 ==> h1 (r 0 + i) = sq_at u i)) /\
          E (sq_of (r 1) (view r h 0)) (r 2) (r 3) (r 4) u (k 0)) /\
     abi k r /\ (!x. ~(r 31 <= x + need /\ x < r 31) /\ ~(r 0 <= x /\ x < r 0 + r 1) ==> h1 x = h x));

theorem region_safe: !R W j need. vm_live R W (j 0) (j 1) /\ stack R W j need ==>
  stack (vm_access R (j 0) (j 1)) (vm_access W (j 0) (j 1)) j need /\
  (!i. i < j 1 ==> vm_access R (j 0) (j 1) (j 0 + i) /\ vm_access W (j 0) (j 1) (j 0 + i) /\
   ~(j 31 <= j 0 + i + need /\ j 0 + i < j 31))
proof
  intro; unfold_at h1 [vm_live_def]; unfold_at h2 [stack_def]
  have area "!q. j 31 <= q + need /\ q < j 31 ==> R q /\ W q" { assumption }
  have sep "!q. vm_range (j 0) (j 1) q ==> ~R q /\ ~W q" { assumption }
  split
  { unfold [stack_def]; conjs >> { assumption |
    { intro; have rw "R q /\ W q" { apply area >> assumption }
      cases rw; unfold [vm_access_def]; split >> { left; assumption } } } }
  { intro
    have bit "vm_range (j 0) (j 1) (j 0 + i)" { unfold [vm_range_def]; split >> arith }
    conjs
    { unfold [vm_access_def]; right; assumption }
    { unfold [vm_access_def]; right; assumption }
    { intro; have no "~R (j 0 + i) /\ ~W (j 0 + i)" { apply sep; assumption }
      have rw "R (j 0 + i) /\ W (j 0 + i)" { apply area >> assumption }; auto } }
qed

theorem region_seq: !u l h b. sq_len u = l /\ (!i. i < l ==> h (b + i) = sq_at u i) ==>
  u = sq_of l (\i. h (b + i))
proof
  intro; apply sq_ext { rewrite [sq_len_of]; assumption }
  { intro; have eq "i < l" { arith }; simp [sq_at_of_if, eq, h2] }
qed

theorem region_apply: !R W p need E h P image nbytes.
  region_interface P E /\ region_function image nbytes need P E /\ loaded image h (p + 276) /\
  blen image = nbytes /\ aligned (p + 276) /\ p + 276 + nbytes < WORD /\
  (!q. p + 276 <= q /\ q < p + 276 + nbytes ==> R q /\ ~W q) ==> region_body R W p need E h
proof
  intro; unfold_at h1 [region_interface_def]; unfold_at h2 [region_function_def]
  unfold [region_body_def]; intro
  have f "fine j g" { assumption }; unfold_at f [fine_def]
  have all "!y. j y < WORD" { assumption }
  have live "vm_live R W (j 0) (j 1)" { assumption }; unfold_at live [vm_live_def]
  have sep "!q. vm_range (j 0) (j 1) q ==> ~R q /\ ~W q" { assumption }
  have guard "region_bounds (sq_of (j 1) (view j g 0)) (j 2) (j 3) (j 4)"
    { unfold [region_bounds_def, sq_len_of]; conjs >> { assumption | apply all } }
  have callee "P (sq_of (j 1) (view j g 0)) (j 2) (j 3) (j 4)" { apply h1; assumption }
  have ld "loaded image g (p + 276)"
    { apply loaded_kept "image" "h" >> { assumption | { intro; have top "q < p + 276 + blen image" { assumption }; unfold_at top [h4]; have rw "R q /\ ~W q" { apply h7 >> assumption }; cases rw; apply h9 >> assumption } } }
  have ut "untouched (vm_access W (j 0) (j 1)) (p + 276) (p + 276 + nbytes)"
    { unfold [untouched_def, vm_access_def]; intro
      have perms "R q /\ ~W q" { apply h7 >> assumption }
      cases "vm_range (j 0) (j 1) q"
      { have deny "~R q /\ ~W q" { apply sep; assumption }; auto }
      { auto } }
  use region_safe "R" "W" "j" "need"
  have half "j 1 < 9223372036854775808" { arith [region_limit_def] }
  use h2 "vm_access R (j 0) (j 1)" "vm_access W (j 0) (j 1)" "g" "p + 276" "j" "z" "c" "nf" "vf"
  have out "u = sq_of (j 1) (\i. h1 (j 0 + i))" { apply region_seq >> assumption }
  have val "k 0 < 18446744073709551615"
    { apply h8 "sq_of (j 1) (view j g 0)" "j 2" "j 3" "j 4" "u" >> { assumption | { rewrite [sq_len_of]; assumption } } }
  have sa "E (sq_of (j 1) (view j g 0)) (j 2) (j 3) (j 4) u (k 0)" { assumption }
  unfold_at sa [out, view_def]
  exists "k" "z1" "w1" "h1" "nf1" "vf1"
  conjs >> { assumption | { unfold [region_stack_def, vm_range_def]; assumption } }
qed

compute region_stub = lay region_code [region_code_def, split_word_def];

theorem region_placed: !h p. aligned p /\ loaded region_stub h p ==> placed region_code h p
proof
  unfold [region_stub_def, region_code_def]
  repeat { apply place_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } { simp } }
  intro; apply place_nil >> assumption
qed

theorem region_header_size: blen region_stub = 156 /\ blen vm_machine = 120
proof simp [region_stub_def, vm_machine_def, blen_def] qed

theorem region_linked: !image nbytes need P E.
  region_interface P E /\ region_function image nbytes need P E /\ blen image = nbytes ==>
  !R W h p r z c nf vf a n t.
    loaded (join region_stub (join vm_machine image)) h p /\ aligned p /\ p + (276 + nbytes) < WORD /\
    (!q. p <= q /\ q < p + (276 + nbytes) ==> R q /\ ~W q) /\
    fine r h /\ stack R W r need /\ region_owner R W (r 0) (r 31) need h a n ==>
    vm_ends R W (Mach r z c p h nf vf) (Mapping a n t) (region_post R W need E r h a n t)
proof
  intro
  have sizes "blen region_stub = 156 /\ blen vm_machine = 120" { apply region_header_size }
  cases sizes
  have hdr "blen region_stub = 156" { assumption }
  have sys "blen vm_machine = 120" { assumption }
  have off "p + 156 + 120 = p + 276" { arith }
  unfold_at h4 [loaded_join, hdr, sys, off]
  have a1 "aligned (p + 156)"
    { have a "aligned (p + 4 * 39)" { apply aligned_far; assumption }; simp_at a []; assumption }
  have a2 "aligned (p + 276)"
    { have a "aligned (p + 4 * 69)" { apply aligned_far; assumption }; simp_at a []; assumption }
  have text "region_text R W h p"
    { unfold [region_text_def]; conjs >> { arith |
      { apply region_placed >> assumption } |
      { intro; apply h7 >> arith } |
      { unfold [vm_text_def]; conjs >> { arith | { apply vm_placed >> assumption } | { intro; apply h7 >> arith } } } } }
  have body "region_body R W p need E h"
    { apply region_apply "R" "W" "p" "need" "E" "h" "P" "image" "nbytes" >> { assumption | arith | { intro; apply h7 >> arith } } }
  apply region_start >> { assumption | { unfold [region_plan_def]; conjs >> assumption } }
qed
