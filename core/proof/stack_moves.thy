define stack_next (R:num -> bool) (W:num -> bool) (r:num -> num) (p:num) (h:num -> num)
  (P:(num -> num) -> num -> (num -> num) -> bool) = P r p h;

define stack_sub n next R W (r:num -> num) p h P =
  n <= r 31 /\ r 31 < WORD /\ MOD (DIFF (r 31) n) 16 = 0 /\
  next R W (UPDATE r 31 (DIFF (r 31) n)) (p + 4) h P;

define stack_add n next R W (r:num -> num) p h P =
  r 31 + n < WORD /\ MOD (r 31 + n) 16 = 0 /\
  next R W (UPDATE r 31 (r 31 + n)) (p + 4) h P;

define stack_load d i next R W (r:num -> num) p h P =
  MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ permits R (r 31 + i) 8 /\
  next R W (UPDATE r d (load 8 h (r 31 + i))) (p + 4) h P;

define stack_store d i next R W (r:num -> num) p h P =
  MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ permits W (r 31 + i) 8 /\
  next R W r (p + 4) (store 8 h (r 31 + i) (r d)) P;

define stack_zero i next R W (r:num -> num) p h P =
  MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ permits W (r 31 + i) 8 /\
  next R W r (p + 4) (store 8 h (r 31 + i) 0) P;

define stack_discard i next R W (r:num -> num) p h P =
  MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ permits R (r 31 + i) 8 /\
  next R W r (p + 4) h P;

define stack_call off (R:num -> bool) (W:num -> bool) (r:num -> num) p (h:num -> num) P =
  p + off < WORD /\ P (UPDATE r 30 (p + 4)) (p + off) h;

define stack_return (R:num -> bool) (W:num -> bool) (r:num -> num) (p:num) (h:num -> num) P =
  r 30 < WORD /\ P r (r 30) h;

define stack_route code move =
  !f R W r z c p h a b (P:(num -> num) -> num -> (num -> num) -> bool).
    installed code f p ==> p + size code < WORD ==> move R W r p h P ==>
    ?u q m. reaches f R W (Mach r z c p h a b) (Mach u z c q m a b) /\ P u q m;

theorem stack_end: stack_route Nil stack_next
proof
  unfold [stack_route_def, stack_next_def]; intro
  exists "r" "p" "h"; split { apply reaches_rule1 } { assumption }
qed

theorem stack_prepend: !op layer code move.
  stack_route code move ==>
  (!R W r z c p h a b P. p + 4 < WORD ==> layer move R W r p h P ==>
    ?u m. go op R W r z c p h a b = Mach u z c (p + 4) m a b /\ move R W u (p + 4) m P) ==>
  stack_route (Cons op code) (layer move)
proof
  intro; unfold_at h1 [stack_route_def]; unfold [stack_route_def]; intro
  unfold_at h3 [installed_def]; unfold_at h4 [size_def]
  have bound "p + 4 < WORD" { arith }
  have rest "p + 4 + size code < WORD" { arith }
  use h2 "R" "W" "r" "z" "c" "p" "h" "a" "b" "P"
  use h1 "f" "R" "W" "u" "z" "c" "p + 4" "m" "a" "b" "P"
  exists "u'" "q" "m'"; split
  { apply reaches_rule2; rewrite [step_def, h3, h7]; assumption }
  { assumption }
qed

theorem stack_sub_step: !n code move.
  stack_route code move ==> stack_route (Cons (Subsp n) code) (stack_sub n move)
proof
  intro; apply stack_prepend "Subsp n" "stack_sub n" { assumption }
  intro; unfold_at h3 [stack_sub_def]
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have sp "WSUB (r 31) n = DIFF (r 31) n" { apply checked_sub >> assumption }
  exists "UPDATE r 31 (DIFF (r 31) n)" "h"; split { rewrite [go_def, pc, sp] } { assumption }
qed

theorem stack_add_step: !n code move.
  stack_route code move ==> stack_route (Cons (Addsp n) code) (stack_add n move)
proof
  intro; apply stack_prepend "Addsp n" "stack_add n" { assumption }
  intro; unfold_at h3 [stack_add_def]
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have sp "WADD (r 31) n = r 31 + n" { apply wadd_small >> arith }
  exists "UPDATE r 31 (r 31 + n)" "h"; split { rewrite [go_def, pc, sp] } { assumption }
qed

theorem stack_load_step: !d i code move.
  stack_route code move ==> stack_route (Cons (Ldrx d i) code) (stack_load d i move)
proof
  intro; apply stack_prepend "Ldrx d i" "stack_load d i" { assumption }
  intro; unfold_at h3 [stack_load_def, permits_def]
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  exists "UPDATE r d (load 8 h (r 31 + i))" "h"; split { simp [go_def, pc] } { assumption }
qed

theorem stack_store_step: !d i code move.
  stack_route code move ==> stack_route (Cons (Strx d i) code) (stack_store d i move)
proof
  intro; apply stack_prepend "Strx d i" "stack_store d i" { assumption }
  intro; unfold_at h3 [stack_store_def, permits_def]
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  exists "r" "store 8 h (r 31 + i) (r d)"; split { simp [go_def, pc] } { assumption }
qed

theorem stack_zero_step: !i code move.
  stack_route code move ==> stack_route (Cons (Ext (Ldst 3 0 31 31 0 i)) code) (stack_zero i move)
proof
  intro; apply stack_prepend "Ext (Ldst 3 0 31 31 0 i)" "stack_zero i" { assumption }
  intro; unfold_at h3 [stack_zero_def, permits_def]
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have addr "WADD (r 31) i = r 31 + i" { apply wadd_small >> arith }
  have ok "aok W r 31 (r 31 + i) 8 = T" { simp [aok_def]; arith }
  have zero "aget 1 r 31 = 0" { simp [aget_def, alim_def, WORD_def] }
  exists "r" "store 8 h (r 31 + i) 0"; split
  { rewrite [go_def, ago_def, amem_def, aaddr_def, awb_def, pc, addr, zero, pow2_three]; simp [ok] }
  { assumption }
qed

theorem stack_discard_step: !i code move.
  stack_route code move ==> stack_route (Cons (Ext (Ldst 3 1 31 31 0 i)) code) (stack_discard i move)
proof
  intro; apply stack_prepend "Ext (Ldst 3 1 31 31 0 i)" "stack_discard i" { assumption }
  intro; unfold_at h3 [stack_discard_def, permits_def]
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have addr "WADD (r 31) i = r 31 + i" { apply wadd_small >> arith }
  have ok "aok R r 31 (r 31 + i) 8 = T" { simp [aok_def]; arith }
  exists "r" "h"; split
  { rewrite [go_def, ago_def, amem_def, aaddr_def, awb_def, pc, addr, pow2_three]; simp [ok, aput_def] }
  { assumption }
qed

theorem stack_call_step: !off. stack_route (Cons (Ext (Bl off)) Nil) (stack_call off)
proof
  intro; unfold [stack_route_def]; intro
  unfold_at h1 [installed_def]; unfold_at h2 [size_def]; unfold_at h3 [stack_call_def]
  have pc "WADD p off = p + off" { apply wadd_small >> arith }
  have link "WADD p 4 = p + 4" { apply wadd_small >> arith }
  exists "UPDATE r 30 (p + 4)" "p + off" "h"; split
  { apply reaches_rule2; rewrite [step_def, h1, go_def, ago_def, link, pc]; apply reaches_rule1 }
  { assumption }
qed

theorem stack_return_step: stack_route (Cons Ret Nil) stack_return
proof
  unfold [stack_route_def, stack_return_def]; intro; unfold_at h1 [installed_def]
  exists "r" "r 30" "h"; split
  { apply reaches_rule2; rewrite [step_def, h1, go_def]; apply reaches_rule1 }
  { assumption }
qed

define stack_modify edit next R W r p h P = next R W (edit r) (p + 4) h P;

define stack_vfmovd d n (r:num -> num) = setv r d (dput (r n));

define stack_vfmovx d n r = UPDATE r d (dget r n);

define stack_vinsh d n (r:num -> num) =
  setv r d (\i. if i < 8 then lanes r d i else MOD (DIV (r n) (pow2 (8 * DIFF i 8))) 256);

define stack_vmovh d n r = UPDATE r d (hget r n);

theorem stack_vector_step: !op edit code move.
  (!R r z c p h a b. vgo op R r z c p h a b = Mach (edit r) z c (WADD p 4) h a b) ==>
  stack_route code move ==>
  stack_route (Cons (Vector op) code) (stack_modify edit move)
proof
  intro; apply stack_prepend "Vector op" "stack_modify edit" { assumption }
  intro; unfold_at h4 [stack_modify_def]
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  exists "edit r" "h"; split { rewrite [go_def, h1, pc] } { assumption }
qed

define stack_block span move image =
  extent image = span /\ (?h. loaded image h 4) /\
  (!base length R W r z c p h a b (P:(num -> num) -> num -> (num -> num) -> bool).
    aligned p ==> loaded image h p ==> base <= p ==> p + span <= base + length ==>
    base + length < WORD ==> untouched W base (base + length) ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==>
    move R W r p h P ==>
    at_state R W (Mach r z c p h a b)
      (\t. ?u q m. t = Mach u z c q m a b /\ P u q m /\ framed W h m /\
          (!x. byte_in base length x ==> m x = h x)));

theorem stack_certify: !code span move image.
  extent image = span ==> (?g. loaded image g 4) ==> size code = span ==>
  (!h p. aligned p /\ loaded image h p ==> installed code (fetch h) p) ==>
  stack_route code move ==> stack_block span move image
proof
  intro; unfold [stack_block_def]; conjs { assumption } { exists "g"; assumption }
  intro
  have loaded_code "installed code (within base (base + length) (fetch h)) p"
  { apply installed_within { apply h4 >> assumption } { assumption } { arith } }
  have bound "p + size code < WORD" { arith }
  unfold_at h5 [stack_route_def]
  use h5 "within base (base + length) (fetch h)" "R" "W" "r" "z" "c" "p" "h" "a" "b" "P"
  have run "runs R W (Mach r z c p h a b) (Mach u z c q m a b)"
  { note path reaches_runs "within base (base + length) (fetch h)" "R" "W" "Mach r z c p h a b" "Mach u z c q m a b"
    apply path "h" { intro; simp [memory_def] } { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
  have frame "framed W h m"
  { use runs_frame "R" "W" "Mach r z c p h a b" "Mach u z c q m a b"
    unfold_at h17 [memory_def]; assumption }
  unfold [at_state_def]; exists "Mach u z c q m a b"; split { assumption }
  exists "u" "q" "m"; conjs { simp } { assumption } { assumption }
  intro; apply frame_at "W" { assumption }
  unfold_at h11 [untouched_def]; unfold_at h17 [byte_in_def]; apply h11 >> assumption
qed

theorem stack_follow: !span move image base length R W r z c p h a b Q.
  stack_block span move image ==> aligned p ==> loaded image h p ==>
  base <= p ==> p + span <= base + length ==> base + length < WORD ==>
  untouched W base (base + length) ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==>
  move R W r p h (\u q m. framed W h m ==> (!x. byte_in base length x ==> m x = h x) ==>
    at_state R W (Mach u z c q m a b) Q) ==>
  at_state R W (Mach r z c p h a b) Q
proof
  intro; unfold_at h1 [stack_block_def]
  apply at_follow "\t. ?u q m. t = Mach u z c q m a b /\ (framed W h m ==> (!x. byte_in base length x ==> m x = h x) ==> at_state R W (Mach u z c q m a b) Q) /\ framed W h m /\ (!x. byte_in base length x ==> m x = h x)"
  { apply h12 "base" "length" >> assumption }
  intro; rewrite [h13]; apply h14 >> assumption
qed
