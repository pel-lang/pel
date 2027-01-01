define vbyte v j = MOD (DIV v (octet_limit j)) 256;

define vall v = \i. if i < 16 then vbyte v i else 0;

define vget (r:num -> num) n = \i. if i < 16 then lanes r n i else 0;

define vnum (g:num -> num) = load 16 (\i. MOD (g i) 256) 0;

define vlane k v i = load k (vbyte v) (k * i);

define lane_at s v i c = vlane (pow2 s) v i;

define vput k (g:num -> num) = vnum (wput k g);

define lane_two k (g:num -> num -> num) a b = vput k (\i. g (vlane k a i) (vlane k b i));

define lane_add s a b c = lane_two (pow2 s) (\x y. x + y) a b;

define lane_sub s a b c = lane_two (pow2 s) (\x y. x + DIFF (pow2 (8 * pow2 s)) y) a b;

define lane_mul s a b c = lane_two (pow2 s) (\x y. x * y) a b;

define lane_equal s a b c = lane_two (pow2 s) (\x y. if x = y then DIFF (pow2 (8 * pow2 s)) 1 else 0) a b;

define lane_above s a b c = lane_two (pow2 s) (\x y. if y < x then DIFF (pow2 (8 * pow2 s)) 1 else 0) a b;

define lane_least s a b c = lane_two (pow2 s) (\x y. if y <= x then DIFF (pow2 (8 * pow2 s)) 1 else 0) a b;

define lane_min s a b c = lane_two (pow2 s) (\x y. if x < y then x else y) a b;

define lane_max s a b c = lane_two (pow2 s) (\x y. if x < y then y else x) a b;

define lane_and s a b c = lane_two (pow2 s) BAND a b;

define lane_or s a b c = lane_two (pow2 s) BOR a b;

define lane_xor s a b c = lane_two (pow2 s) BXOR a b;

define lane_select s m a b = vnum (\j. wlogic 1 1 (vbyte m j) (vbyte a j) (vbyte b j));

define lane_largest s v b c = wall (pow2 s) (wthree 1 12 (8 * pow2 s) 0) (vlane (pow2 s) v);

define lane_sum s v b c = wall (pow2 s) (\x y. x + y) (vlane (pow2 s) v);

define lane_right k s a b c = vput (pow2 s) (\i. DIV (vlane (pow2 s) a i) (pow2 k));

define lane_left k s a b c = vput (pow2 s) (\i. vlane (pow2 s) a i * pow2 k);

define lane_join s a b c = vnum (\i. if i < 8 then vbyte a i else vbyte b (DIFF i 8));

define lane_spread s x b c = vput (pow2 s) (\i. x);

define lane_even s a b c = vput (pow2 s) (\i. if i < DIV 8 (pow2 s) then vlane (pow2 s) a (2 * i) else vlane (pow2 s) b (2 * DIFF i (DIV 8 (pow2 s))));

define lane_odd s a b c = vput (pow2 s) (\i. if i < DIV 8 (pow2 s) then vlane (pow2 s) a (2 * i + 1) else vlane (pow2 s) b (2 * DIFF i (DIV 8 (pow2 s)) + 1));

define lane_pairs s a b c = lane_add s (lane_even s a b 0) (lane_odd s a b 0) 0;

define lane_cnt s a b c = vnum (\i. wbits (vbyte a i));

define lane_ushl s a b c = lane_two (pow2 s) (wushl (8 * pow2 s)) a b;

define lane_ziplow s a b c = vput (pow2 s) (\i. if MOD i 2 = 0 then vlane (pow2 s) a (DIV i 2) else vlane (pow2 s) b (DIV i 2));

define lane_ziphigh s a b c = vput (pow2 s) (\i. if MOD i 2 = 0 then vlane (pow2 s) a (DIV 8 (pow2 s) + DIV i 2) else vlane (pow2 s) b (DIV 8 (pow2 s) + DIV i 2));

define lane_sumsigned s v b c = MOD (asx 32 (vlane 4 v 0) + asx 32 (vlane 4 v 1) + asx 32 (vlane 4 v 2) + asx 32 (vlane 4 v 3)) WORD;

define lane_bits s v b c = nibs 16 (\j. vbyte v j = 0);

define lane_first s v b c = run (DIV 16 (pow2 s)) (\i. vlane (pow2 s) v i = 0);

define masked s v = !i. pow2 s * i + pow2 s <= 16 ==> vlane (pow2 s) v i = 0 \/ vlane (pow2 s) v i = DIFF (pow2 (8 * pow2 s)) 1;

define vfine v = \i. if i < 8 then MOD (DIV (vbyte v (2 * i) + 256 * vbyte v (2 * i + 1)) 16) 256 else 0;

theorem vbyte_small: !v j. vbyte v j < 256
proof intro; unfold [vbyte_def]; arith qed

theorem octet_pow: !n. octet_limit n = pow2 (8 * n)
proof
  apply num_induct
  { have z "8 * 0 = 0" { arith }; rewrite [z, octet_limit_def, pow2_zero] }
  { intro; have e "8 * SUC n = SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (8 * n))))))))" { arith }; rewrite [e, octet_limit_def, h1, pow2_def]; arith }
qed

theorem load_step: !n (g:num -> num) a. g a < 256 ==> MOD (load (SUC n) g a) 256 = g a /\ DIV (load (SUC n) g a) 256 = load n g (a + 1)
proof intro; rewrite [load_def]; split >> arith qed

theorem digit_step: !v j. DIV v (octet_limit (SUC j)) = DIV (DIV v 256) (octet_limit j)
proof
  intro; rewrite [octet_limit_def]; have two "0 < octet_limit j" { apply octet_some }
  have raw "DIV (DIV v 256) (octet_limit j) = DIV v (256 * octet_limit j)" { apply table_divide >> { assumption | arith } }
  rewrite [raw]
qed

theorem load_digit: !j n (g:num -> num) a. j < n ==> (!i. i < n ==> g (a + i) < 256) ==> MOD (DIV (load n g a) (octet_limit j)) 256 = g (a + j)
proof
  apply num_induct
  { intro; have more "?m. n = SUC m" { exists "DIFF n 1"; diffs; arith }
    cases more; have at "n = SUC m" { assumption }
    have first "g a < 256" { have raw "g (a + 0) < 256" { apply h2; assumption }; unfold_at raw [add_zero]; assumption }
    have go "MOD (load (SUC m) g a) 256 = g a /\ DIV (load (SUC m) g a) 256 = load m g (a + 1)" { apply load_step; assumption }
    have one "DIV (load (SUC m) g a) 1 = load (SUC m) g a" { arith }
    rewrite [at, octet_limit_def, add_zero, one, go] }
  { intro; have more "?m. n' = SUC m" { exists "DIFF n' 1"; diffs; arith }
    cases more; have at "n' = SUC m" { assumption }
    have first "g a < 256" { have raw "g (a + 0) < 256" { apply h3; arith }; unfold_at raw [add_zero]; assumption }
    have go "MOD (load (SUC m) g a) 256 = g a /\ DIV (load (SUC m) g a) 256 = load m g (a + 1)" { apply load_step; assumption }
    have far "a + SUC n = a + 1 + n" { arith }
    rewrite [at, digit_step, go, far]; apply h1
    { arith }
    { intro; have e "a + 1 + i = a + SUC i" { arith }; rewrite [e]; apply h3; arith } }
qed

theorem mod_join: !v l. 0 < l ==> MOD v 256 + 256 * MOD (DIV v 256) l = MOD v (256 * l)
proof
  intro
  have a "DIV v 256 = l * DIV (DIV v 256) l + MOD (DIV v 256) l /\ MOD (DIV v 256) l < l" { apply div_mod; assumption }
  have b "v = 256 * DIV v 256 + MOD v 256 /\ MOD v 256 < 256" { apply div_mod; arith }
  have c "DIV (DIV v 256) l * (256 * l) = 256 * (l * DIV (DIV v 256) l)" { have m "DIV (DIV v 256) l * (256 * l) = (256 * l) * DIV (DIV v 256) l" { apply arith_mult_comm }; rewrite [m]; have n "256 * (l * DIV (DIV v 256) l) = (256 * l) * DIV (DIV v 256) l" { apply arith_mult_assoc }; rewrite [n] }
  have e "MOD v (256 * l) = MOD v 256 + 256 * MOD (DIV v 256) l"
  { apply arith_mod "v" "256 * l" "DIV (DIV v 256) l" "MOD v 256 + 256 * MOD (DIV v 256) l" { rewrite [c]; arith } { arith } }
  rewrite [e]
qed

theorem digits_all: !k v a. load k (\j. MOD (DIV v (octet_limit (DIFF j a))) 256) a = MOD v (octet_limit k)
proof
  apply num_induct
  { intro; rewrite [load_def, octet_limit_def]; arith }
  { intro; rewrite [load_def]
    have here "DIFF a a = 0" { diffs; arith }
    have one "DIV v 1 = v" { arith }
    have shift "load n (\j. MOD (DIV v (octet_limit (DIFF j a))) 256) (a + 1) = load n (\j. MOD (DIV (DIV v 256) (octet_limit (DIFF j (a + 1)))) 256) (a + 1)"
    { apply load_same; intro
      have e "DIFF j a = SUC (DIFF j (a + 1))" { diffs; arith }
      rewrite [e, digit_step] }
    rewrite [shift, h1, here, octet_limit_def, one]
    apply mod_join; apply octet_some }
qed

theorem vnum_byte: !(g:num -> num) i. i < 16 ==> vbyte (vnum g) i = MOD (g i) 256
proof
  intro; unfold [vbyte_def, vnum_def]
  have go "MOD (DIV (load 16 (\i. MOD (g i) 256) 0) (octet_limit i)) 256 = MOD (g (0 + i)) 256" { apply load_digit "i" "16" "\j. MOD (g j) 256" "0" { assumption } { intro; arith } }
  have z "0 + i = i" { arith }
  unfold_at go [z]; assumption
qed

theorem vnum_same: !(f:num -> num) g. (!i. i < 16 ==> f i = g i) ==> vnum f = vnum g
proof intro; unfold [vnum_def]; apply load_same; intro; have e "f j = g j" { apply h1; arith }; simp [e] qed

theorem vall_set: !(r:num -> num) d g. setv r d (\i. MOD (g i) 256) = setv r d (vall (vnum g))
proof intro; apply setv_same; intro; have e "vbyte (vnum g) i = MOD (g i) 256" { apply vnum_byte; assumption }; unfold [vall_def]; simp [h1, e] qed

theorem vget_own: !(r:num -> num) d v. vget (setv r d (vall v)) d = vall v
proof
  intro; unfold [vget_def]; apply ext_eq; intro
  cases "x < 16" { have e "lanes (setv r d (vall v)) d x = vall v x" { apply setv_lane; assumption }; simp [h1, e] } { simp [h1, vall_def] }
qed

theorem lanes_other: !(r:num -> num) d f n i. ~(n = d) ==> i < 16 ==> lanes (setv r d f) n i = lanes r n i
proof
  intro; unfold [lanes_def, slice_def]; apply setv_other
  have c "n < d \/ d < n" { arith }; cases c { left; arith } { right; arith }
qed

theorem vget_other: !(r:num -> num) d f n. ~(n = d) ==> vget (setv r d f) n = vget r n
proof
  intro; unfold [vget_def]; apply ext_eq; intro
  cases "x < 16" { have e "lanes (setv r d f) n x = lanes r n x" { apply lanes_other >> assumption }; simp [h2, e] } { simp [h2] }
qed

theorem vget_below: !(r:num -> num) d f n. n < d ==> vget (setv r d f) n = vget r n
proof intro; apply vget_other; arith qed

theorem vget_above: !(r:num -> num) d f n. d < n ==> vget (setv r d f) n = vget r n
proof intro; apply vget_other; arith qed

theorem vget_upd: !(r:num -> num) x v n. x < 64 ==> vget (UPDATE r x v) n = vget r n
proof
  intro; unfold [vget_def, lanes_def, slice_def, UPDATE_def]; apply ext_eq; intro
  have e "~(64 + 16 * n + x' = x)" { arith }; simp [e]
qed

theorem vget_hbelow: !(r:num -> num) d v n. n < d ==> vget (hput r d v) n = vget r n
proof intro; unfold [hput_def]; apply vget_below; assumption qed

theorem vget_habove: !(r:num -> num) d v n. d < n ==> vget (hput r d v) n = vget r n
proof intro; unfold [hput_def]; apply vget_above; assumption qed

theorem vget_byte: !(r:num -> num) n v. vget r n = vall v ==> !i. i < 16 ==> lanes r n i = vbyte v i
proof
  intro; have at "vget r n i = vall v i" { rewrite [h1] }
  unfold_at at [vget_def, vall_def]; have y "(i < 16) = T" { simp }; unfold_at h3 [y, select_yes]; assumption
qed

theorem store_same: !n v w (h:num -> num) a. (!j. j < n ==> MOD (DIV v (octet_limit j)) 256 = MOD (DIV w (octet_limit j)) 256) ==> store n h a v = store n h a w
proof
  apply num_induct
  { intro; rewrite [store_def] }
  { intro; rewrite [store_def]
    have low "MOD v 256 = MOD w 256" { have raw "MOD (DIV v (octet_limit 0)) 256 = MOD (DIV w (octet_limit 0)) 256" { apply h2; arith }; have a1 "DIV v 1 = v" { arith }; have a2 "DIV w 1 = w" { arith }; unfold_at raw [octet_limit_def, a1, a2]; assumption }
    rewrite [low]; apply h1; intro
    have raw "MOD (DIV v (octet_limit (SUC j))) 256 = MOD (DIV w (octet_limit (SUC j))) 256" { apply h2; arith }
    unfold_at raw [digit_step]; assumption }
qed

theorem vstore: !(r:num -> num) n v h a. vget r n = vall v ==> store 16 h a (wlane 16 (lanes r n) 0) = store 16 h a v
proof
  intro; apply store_same; intro; unfold [wlane_def]
  have zero "16 * 0 = 0" { arith }
  have go "MOD (DIV (load 16 (\j. MOD (lanes r n j) 256) 0) (octet_limit j)) 256 = MOD (lanes r n (0 + j)) 256" { apply load_digit "j" "16" "\j. MOD (lanes r n j) 256" "0" { assumption } { intro; arith } }
  have z "0 + j = j" { arith }
  unfold_at go [z]
  have e "lanes r n j = vbyte v j" { apply vget_byte >> assumption }
  have s "MOD (vbyte v j) 256 = vbyte v j" { unfold [vbyte_def]; arith }
  rewrite [zero, h3, e, s]; unfold [vbyte_def]
qed

theorem vload: !(r:num -> num) d (h:num -> num) a. (!j. j < 16 ==> h (a + j) < 256) ==> setv r d (\i. if i < 16 then h (a + i) else 0) = setv r d (vall (load 16 h a))
proof
  intro; apply setv_same; intro
  have go "MOD (DIV (load 16 h a) (octet_limit i)) 256 = h (a + i)" { apply load_digit >> assumption }
  simp [h2, vall_def, vbyte_def, go]
qed

theorem step_read: !t n i b a v q f R W r z c p h nf vf P.
  f p = Wide (Wq 1 t n i) ==> WADD p 4 = q ==> ~(n = 31) ==> r n = b ==> b + 16 * i = a ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> R (a + j)) ==> (!j. j < 16 ==> h (a + j) < 256) ==> load 16 h a = v ==>
  returns f R W (Mach (setv r t (vall v)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have own "r n = b" { assumption }
  have at "WADD b (16 * i) = a" { apply wadd_small { assumption } { arith } }
  have ok "aok R r n a 16" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have whole "load 16 h a = v" { assumption }
  have same "setv r t (\i. if i < 16 then h (a + i) else 0) = setv r t (vall v)" { have back "v = load 16 h a" { rewrite [whole] }; rewrite [back]; apply vload; assumption }
  have one "(1 = 1) = T" { simp }
  apply enter "Wide (Wq 1 t n i)" { assumption }
  rewrite [go_def, wgo_def, wmem_def, one, select_yes, wload_def, own, at, ok, pc, same]; assumption
qed

theorem step_write: !t n i b a v q f R W r z c p h nf vf P.
  f p = Wide (Wq 0 t n i) ==> WADD p 4 = q ==> ~(n = 31) ==> r n = b ==> b + 16 * i = a ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> W (a + j)) ==> vget r t = vall v ==>
  returns f R W (Mach r z c q (store 16 h a v) nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have own "r n = b" { assumption }
  have at "WADD b (16 * i) = a" { apply wadd_small { assumption } { arith } }
  have ok "aok W r n a 16" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have same "store 16 h a (wlane 16 (lanes r t) 0) = store 16 h a v" { apply vstore; assumption }
  have zero "(0 = 1) = F" { simp; arith }
  apply enter "Wide (Wq 0 t n i)" { assumption }
  rewrite [go_def, wgo_def, wmem_def, zero, select_no, wstore_def, own, at, ok, select_yes, pc, same]; assumption
qed

theorem step_reach: !t n m b i a v q f R W r z c p h nf vf P.
  f p = Vector (Vldr 16 t n m) ==> WADD p 4 = q ==> r n = b ==> r m = i ==> b + i = a ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> R (a + j)) ==> (!j. j < 16 ==> h (a + j) < 256) ==> load 16 h a = v ==>
  returns f R W (Mach (setv r t (vall v)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have e1 "r n = b" { assumption }
  have e2 "r m = i" { assumption }
  have at "WADD b i = a" { apply wadd_small { assumption } { arith } }
  have step "!j. j < 16 ==> WADD a j = a + j" { intro; apply wadd_small { arith } { arith } }
  have ok "(!i. i < 16 ==> R (WADD a i)) = T" { simp; intro; rewrite [step]; apply h7; assumption }
  have whole "load 16 h a = v" { assumption }
  have own "setv r t (\i. if i < 16 then h (WADD a i) else 0) = setv r t (\i. if i < 16 then h (a + i) else 0)" { apply setv_same; intro; simp [h11, step] }
  have same "setv r t (\i. if i < 16 then h (a + i) else 0) = setv r t (vall v)" { have back "v = load 16 h a" { rewrite [whole] }; rewrite [back]; apply vload; assumption }
  apply enter "Vector (Vldr 16 t n m)" { assumption }
  rewrite [go_def, vgo_def, e1, e2, at, ok, select_yes, pc, own, same]; assumption
qed

theorem step_put: !t n m b i a v q f R W r z c p h nf vf P.
  f p = Wide (Wqfar 0 t n m 0) ==> WADD p 4 = q ==> ~(n = 31) ==> ~(m = 31) ==> r n = b ==> r m = i ==> b + i = a ==> a + 16 <= WORD ==>
  (!j. j < 16 ==> W (a + j)) ==> vget r t = vall v ==>
  returns f R W (Mach r z c q (store 16 h a v) nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have own "r n = b" { assumption }
  have far "r m = i" { assumption }
  have some "~(m = 31)" { assumption }
  have small "MOD i WORD = i" { apply within_word; arith }
  have one "i * 1 = i" { arith }
  have index "MOD (aget 1 r m * pow2 0) WORD = i" { simp [aget_def, alim_def, some, far, small, pow2_zero, one] }
  have at "WADD b i = a" { apply wadd_small { assumption } { arith } }
  have ok "aok W r n a 16" { unfold [aok_def]; split { left; assumption } { split { assumption } { assumption } } }
  have same "store 16 h a (wlane 16 (lanes r t) 0) = store 16 h a v" { apply vstore; assumption }
  have zero "(0 = 1) = F" { simp; arith }
  apply enter "Wide (Wqfar 0 t n m 0)" { assumption }
  rewrite [go_def, wgo_def, wmem_def, zero, select_no, wstore_def, index, own, at, ok, select_yes, pc, same]; assumption
qed

theorem vload_part: !k b (h:num -> num) a. (!j. j < k ==> vbyte (load 16 h a) (b + j) = h (a + b + j)) ==> load k (vbyte (load 16 h a)) b = load k h (a + b)
proof
  apply num_induct { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have first "vbyte (load 16 h a) b = h (a + b)" { have raw "vbyte (load 16 h a) (b + 0) = h (a + b + 0)" { apply h2; arith }; unfold_at raw [add_zero]; assumption }
    have rest "load n (vbyte (load 16 h a)) (b + 1) = load n h (a + (b + 1))" { apply h1; intro; have e "b + 1 + j = b + SUC j" { arith }; have g "a + (b + 1) + j = a + b + SUC j" { arith }; rewrite [e, g]; apply h2; arith }
    have g "a + (b + 1) = a + b + 1" { arith }
    rewrite [first, rest, g] }
qed

theorem vlane_load: !k (h:num -> num) a i. (!j. j < 16 ==> h (a + j) < 256) ==> k * i + k <= 16 ==> vlane k (load 16 h a) i = load k h (a + k * i)
proof
  intro; unfold [vlane_def]; apply vload_part; intro; unfold [vbyte_def]
  have go "MOD (DIV (load 16 h a) (octet_limit (k * i + j))) 256 = h (a + (k * i + j))" { apply load_digit { arith } { assumption } }
  have g "a + (k * i + j) = a + k * i + j" { arith }
  rewrite [go, g]
qed

theorem vstore_part: !k b (h:num -> num) a v. b + k <= 16 ==> load k (store 16 h a v) (a + b) = load k (vbyte v) b
proof
  apply num_induct { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have first "store 16 h a v (a + b) = vbyte v b" { unfold [vbyte_def]; apply store_byte; arith }
    have rest "load n (store 16 h a v) (a + (b + 1)) = load n (vbyte v) (b + 1)" { apply h1; arith }
    have g "a + b + 1 = a + (b + 1)" { arith }
    rewrite [first, g, rest] }
qed

theorem vlane_store: !k (h:num -> num) a v i. k * i + k <= 16 ==> load k (store 16 h a v) (a + k * i) = vlane k v i
proof intro; unfold [vlane_def]; apply vstore_part; assumption qed

theorem load_one: !h a. load 1 h a = h a
proof
  intro
  have more "!n. load (SUC n) h a = h a + 256 * load n h (a + 1)" { intro; rewrite [load_def] }
  note first more "0"
  have e "SUC 0 = 1" { arith }
  have none "load 0 h (a + 1) = 0" { rewrite [load_def] }
  unfold_at first [e, none]; arith
qed

theorem load_limit: !n (g:num -> num) a. (!j. g j < 256) ==> load n g a < pow2 (8 * n)
proof
  apply num_induct
  { intro; have z "8 * 0 = 0" { arith }; rewrite [z, load_def, pow2_zero]; arith }
  { intro; have e "8 * SUC n = SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (8 * n))))))))" { arith }
    have rest "load n g (a + 1) < pow2 (8 * n)" { apply h1; assumption }
    have low "g a < 256" { apply h2 }
    rewrite [e, load_def, pow2_def]; arith }
qed

theorem lane_limit: !s v i c m. pow2 (8 * pow2 s) = m ==> lane_at s v i c < m
proof
  intro; have e "pow2 (8 * pow2 s) = m" { assumption }
  have back "m = pow2 (8 * pow2 s)" { rewrite [e] }; rewrite [back]; unfold [lane_at_def, vlane_def]; apply load_limit; intro; apply vbyte_small
qed

theorem lane_read: !base len h i j k d s.
  ordinary base len h ==> i + 16 <= len ==> pow2 s = k ==> i + d * k = j ==> d * k + k <= 16 ==>
  lane_at s (load 16 h (base + i)) d 0 = load k h (base + j)
proof
  intro; have e "pow2 s = k" { assumption }
  have turn "k * d = d * k" { apply arith_mult_comm }
  unfold [lane_at_def]; rewrite [e]
  have go "vlane k (load 16 h (base + i)) d = load k h (base + i + k * d)"
  { apply vlane_load { intro; have at "base + i + j' = base + (i + j')" { arith }; rewrite [at]; apply typed_at "base" "len" { assumption } { arith } } { rewrite [turn]; assumption } }
  have at "base + i + d * k = base + j" { arith }
  rewrite [go, turn, at]
qed

theorem lane_get: !base len h i j d.
  ordinary base len h ==> i + 16 <= len ==> i + d = j ==> d < 16 ==>
  lane_at 0 (load 16 h (base + i)) d 0 = h (base + j)
proof
  intro
  have go "lane_at 0 (load 16 h (base + i)) d 0 = load 1 h (base + j)" { apply lane_read "base" "len" "h" "i" "j" "1" "d" "0" { assumption } { assumption } { simp [pow2_num] } { arith } { arith } }
  have at "base + j = base + i + d" { arith }
  have one "load 1 h (base + j) = h (base + j)" { rewrite [load_one] }
  rewrite [go, one]
qed

theorem lane_store: !base h i j v k d s.
  pow2 s = k ==> i + d * k = j ==> d * k + k <= 16 ==>
  load k (store 16 h (base + i) v) (base + j) = lane_at s v d 0
proof
  intro; have e "pow2 s = k" { assumption }
  have turn "k * d = d * k" { apply arith_mult_comm }
  have at "base + j = base + i + k * d" { rewrite [turn]; arith }
  unfold [lane_at_def]; rewrite [e, at]; apply vlane_store; rewrite [turn]; assumption
qed

theorem lane_put: !base h i j v d.
  i + d = j ==> d < 16 ==> store 16 h (base + i) v (base + j) = lane_at 0 v d 0
proof
  intro
  have go "load 1 (store 16 h (base + i) v) (base + j) = lane_at 0 v d 0" { apply lane_store "base" "h" "i" "j" "v" "1" "d" "0" { simp [pow2_num] } { arith } { arith } }
  have one "load 1 (store 16 h (base + i) v) (base + j) = store 16 h (base + i) v (base + j)" { rewrite [load_one] }
  unfold_at go [one]; assumption
qed

theorem lane_room: !k c i. 0 < k ==> k * c = 16 ==> i < 16 ==> k * DIV i k + k <= 16
proof
  intro
  have d "i = k * DIV i k + MOD i k /\ MOD i k < k" { apply div_mod; assumption }
  have lt "k * DIV i k < k * c" { arith }
  have le "DIV i k < c" { cases "DIV i k < c" { assumption } { have ge "c <= DIV i k" { arith }; have mono "k * c <= k * DIV i k" { apply arith_le_mul; assumption }; arith } }
  have more "DIV i k + 1 <= c" { arith }
  have step "k * (DIV i k + 1) <= k * c" { apply arith_le_mul; assumption }
  have one "k * 1 = k" { arith }; have open "k * (DIV i k + 1) = k * DIV i k + k" { rewrite [arith_mult_add, one] }
  arith
qed

theorem wput_same: !k c (f:num -> num) g. 0 < k ==> k * c = 16 ==> (!i. k * i + k <= 16 ==> f i = g i) ==> (!i. i < 16 ==> wput k f i = wput k g i)
proof
  intro; unfold [wput_def]
  have room "k * DIV i k + k <= 16" { apply lane_room "k" "c" "i" >> assumption }
  have e "f (DIV i k) = g (DIV i k)" { apply h3; assumption }
  simp [e]
qed

theorem lane_place: !k i j. j < k ==> DIV (k * i + j) k = i /\ MOD (k * i + j) k = j
proof
  intro; have e "i * k + j = k * i + j" { have m "i * k = k * i" { apply arith_mult_comm }; rewrite [m] }
  split { apply arith_div "k * i + j" "k" "i" "j" >> assumption } { apply arith_mod "k * i + j" "k" "i" "j" >> assumption }
qed

theorem wlane_vget: !(r:num -> num) n v k i. vget r n = vall v ==> k * i + k <= 16 ==> wlane k (lanes r n) i = vlane k v i
proof
  intro; unfold [wlane_def, vlane_def]; apply load_same; intro
  have e "lanes r n j = vbyte v j" { apply vget_byte { assumption } { arith } }
  have s "MOD (vbyte v j) 256 = vbyte v j" { unfold [vbyte_def]; arith }
  simp [e, s]
qed

theorem vput_same: !k c (f:num -> num) g. 0 < k ==> k * c = 16 ==> (!i. k * i + k <= 16 ==> f i = g i) ==> vput k f = vput k g
proof
  intro; unfold [vput_def]; apply vnum_same; apply wput_same "k" "c" >> assumption
qed

theorem vput_byte: !k (f:num -> num) i t. k * i + k <= 16 ==> t < k ==> vbyte (vput k f) (k * i + t) = MOD (DIV (f i) (octet_limit t)) 256
proof
  intro; unfold [vput_def]
  have go "vbyte (vnum (wput k f)) (k * i + t) = MOD (wput k f (k * i + t)) 256" { apply vnum_byte; arith }
  note at lane_place "k" "i" "t"
  have parts "DIV (k * i + t) k = i /\ MOD (k * i + t) k = t" { apply at; assumption }
  have twice "!x. MOD (MOD x 256) 256 = MOD x 256" { intro; arith }
  rewrite [go]; unfold [wput_def]; rewrite [parts, twice, octet_pow]
qed

theorem vlane_vput: !k (f:num -> num) i. k * i + k <= 16 ==> vlane k (vput k f) i = MOD (f i) (pow2 (8 * k))
proof
  intro; unfold [vlane_def]
  have same "load k (vbyte (vput k f)) (k * i) = load k (\j. MOD (DIV (f i) (octet_limit (DIFF j (k * i)))) 256) (k * i)"
  { apply load_same; intro
    have e "j = k * i + DIFF j (k * i)" { diffs; arith }
    have go "vbyte (vput k f) (k * i + DIFF j (k * i)) = MOD (DIV (f i) (octet_limit (DIFF j (k * i)))) 256" { apply vput_byte { assumption } { diffs; arith } }
    have back "k * i + DIFF j (k * i) = j" { diffs; arith }
    unfold_at go [back]; assumption }
  rewrite [same, digits_all]; rewrite [octet_pow]
qed

theorem at_two: !s k m g a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_two (pow2 s) g a b) i 0 = MOD (g (lane_at s a i 0) (lane_at s b i 0)) m
proof
  intro; have e "pow2 s = k" { assumption }
  have top "pow2 (8 * k) = m" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  unfold [lane_at_def, lane_two_def]; rewrite [e]
  have go "vlane k (vput k (\i. g (vlane k a i) (vlane k b i))) i = MOD (g (vlane k a i) (vlane k b i)) (pow2 (8 * k))" { apply vlane_vput "k" "\i. g (vlane k a i) (vlane k b i)" "i"; rewrite [turn]; assumption }
  unfold_at go [top]; assumption
qed

theorem at_add: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_add s a b 0) i 0 = MOD (lane_at s a i 0 + lane_at s b i 0) m
proof intro; unfold [lane_add_def]; apply at_two "s" "k" "m" >> assumption qed

theorem at_pairs: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_pairs s a b 0) i 0 = MOD (lane_at s (lane_even s a b 0) i 0 + lane_at s (lane_odd s a b 0) i 0) m
proof intro; unfold [lane_pairs_def]; apply at_add "s" "k" "m" >> assumption qed

theorem at_ushl: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_ushl s a b 0) i 0 = MOD (wushl (8 * k) (lane_at s a i 0) (lane_at s b i 0)) m
proof
  intro; unfold [lane_ushl_def]
  have size "wushl (8 * pow2 s) = wushl (8 * k)" { rewrite [h1] }
  rewrite [size]; apply at_two "s" "k" "m" >> assumption
qed

theorem split_ushl: !b x y m. b <= 128 ==> MOD (wushl b x y) m =
  MOD ((if MOD y 256 < b then 1 else 0) * (x * pow2 (MOD (MOD y 256) b)) +
    (if DIFF 256 (MOD y 256) < b then 1 else 0) * DIV x (pow2 (MOD (DIFF 256 (MOD y 256)) b))) m
proof
  intro
  have small "!a. a < b ==> MOD a b = a" { intro; apply arith_mod "a" "b" "0" "a" >> arith }
  have left_one "!x y. 1 * x + 0 * y = x" { intro; arith }
  have right_one "!x y. 0 * x + 1 * y = y" { intro; arith }
  have neither "!x y. 0 * x + 0 * y = 0" { intro; arith }
  cases "MOD y 256 < b"
  { have left "MOD y 256 < b" { assumption }
    have no "~(DIFF 256 (MOD y 256) < b)" { diffs; arith }
    have own "MOD (MOD y 256) b = MOD y 256" { apply small; assumption }
    simp [wushl_def, left, no, own, left_one] }
  { have no "~(MOD y 256 < b)" { assumption }
    cases "DIFF 256 (MOD y 256) < b"
    { have right "DIFF 256 (MOD y 256) < b" { assumption }
      have own "MOD (DIFF 256 (MOD y 256)) b = DIFF 256 (MOD y 256)" { apply small; assumption }
      simp [wushl_def, no, right, own, right_one] }
    { have none "~(DIFF 256 (MOD y 256) < b)" { assumption }
      simp [wushl_def, no, none, neither] } }
qed

theorem at_mul: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_mul s a b 0) i 0 = MOD (lane_at s a i 0 * lane_at s b i 0) m
proof intro; unfold [lane_mul_def]; apply at_two "s" "k" "m" >> assumption qed

theorem all_ones: !s k m P. pow2 s = k ==> pow2 (8 * k) = m ==> MOD (if P then DIFF (pow2 (8 * pow2 s)) 1 else 0) m = (if P then DIFF m 1 else 0)
proof
  intro; have e "pow2 s = k" { assumption }; have top "pow2 (8 * k) = m" { assumption }
  have some "0 < m" { have raw "0 < pow2 (8 * k)" { apply pow2_pos }; unfold_at raw [top]; assumption }
  rewrite [e, top]; cases "P:bool" { simp [h3]; apply table_small; diffs; arith } { simp [h3]; apply table_small; assumption }
qed

theorem at_equal: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_equal s a b 0) i 0 = (if lane_at s a i 0 = lane_at s b i 0 then DIFF m 1 else 0)
proof
  intro; unfold [lane_equal_def]
  have go "lane_at s (lane_two (pow2 s) (\x y. if x = y then DIFF (pow2 (8 * pow2 s)) 1 else 0) a b) i 0 = MOD (if lane_at s a i 0 = lane_at s b i 0 then DIFF (pow2 (8 * pow2 s)) 1 else 0) m" { apply at_two "s" "k" "m" "\x y. if x = y then DIFF (pow2 (8 * pow2 s)) 1 else 0" >> assumption }
  have cut "MOD (if lane_at s a i 0 = lane_at s b i 0 then DIFF (pow2 (8 * pow2 s)) 1 else 0) m = (if lane_at s a i 0 = lane_at s b i 0 then DIFF m 1 else 0)" { apply all_ones "s" "k" >> assumption }
  rewrite [go]; rewrite [cut]
qed

theorem at_above: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_above s a b 0) i 0 = (if lane_at s b i 0 < lane_at s a i 0 then DIFF m 1 else 0)
proof
  intro; unfold [lane_above_def]
  have go "lane_at s (lane_two (pow2 s) (\x y. if y < x then DIFF (pow2 (8 * pow2 s)) 1 else 0) a b) i 0 = MOD (if lane_at s b i 0 < lane_at s a i 0 then DIFF (pow2 (8 * pow2 s)) 1 else 0) m" { apply at_two "s" "k" "m" "\x y. if y < x then DIFF (pow2 (8 * pow2 s)) 1 else 0" >> assumption }
  have cut "MOD (if lane_at s b i 0 < lane_at s a i 0 then DIFF (pow2 (8 * pow2 s)) 1 else 0) m = (if lane_at s b i 0 < lane_at s a i 0 then DIFF m 1 else 0)" { apply all_ones "s" "k" >> assumption }
  rewrite [go]; rewrite [cut]
qed

theorem at_least: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_least s a b 0) i 0 = (if lane_at s b i 0 <= lane_at s a i 0 then DIFF m 1 else 0)
proof
  intro; unfold [lane_least_def]
  have go "lane_at s (lane_two (pow2 s) (\x y. if y <= x then DIFF (pow2 (8 * pow2 s)) 1 else 0) a b) i 0 = MOD (if lane_at s b i 0 <= lane_at s a i 0 then DIFF (pow2 (8 * pow2 s)) 1 else 0) m" { apply at_two "s" "k" "m" "\x y. if y <= x then DIFF (pow2 (8 * pow2 s)) 1 else 0" >> assumption }
  have cut "MOD (if lane_at s b i 0 <= lane_at s a i 0 then DIFF (pow2 (8 * pow2 s)) 1 else 0) m = (if lane_at s b i 0 <= lane_at s a i 0 then DIFF m 1 else 0)" { apply all_ones "s" "k" >> assumption }
  rewrite [go]; rewrite [cut]
qed

theorem at_spread: !s k m x i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_spread s x 0 0) i 0 = MOD x m
proof
  intro; have e "pow2 s = k" { assumption }
  have top "pow2 (8 * k) = m" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  unfold [lane_at_def, lane_spread_def]; rewrite [e]
  have go "vlane k (vput k (\i. x)) i = MOD x (pow2 (8 * k))" { apply vlane_vput "k" "\(i:num). x" "i"; rewrite [turn]; assumption }
  unfold_at go [top]; assumption
qed

theorem masked_equal: !s a b c. masked s (lane_equal s a b c)
proof
  intro; unfold [masked_def, lane_equal_def, lane_two_def]; intro
  have go "vlane (pow2 s) (vput (pow2 s) (\i. if vlane (pow2 s) a i = vlane (pow2 s) b i then DIFF (pow2 (8 * pow2 s)) 1 else 0)) i = MOD (if vlane (pow2 s) a i = vlane (pow2 s) b i then DIFF (pow2 (8 * pow2 s)) 1 else 0) (pow2 (8 * pow2 s))" { apply vlane_vput "pow2 s" "\i. if vlane (pow2 s) a i = vlane (pow2 s) b i then DIFF (pow2 (8 * pow2 s)) 1 else 0" "i"; assumption }
  have cut "MOD (if vlane (pow2 s) a i = vlane (pow2 s) b i then DIFF (pow2 (8 * pow2 s)) 1 else 0) (pow2 (8 * pow2 s)) = (if vlane (pow2 s) a i = vlane (pow2 s) b i then DIFF (pow2 (8 * pow2 s)) 1 else 0)" { apply all_ones "s" "pow2 s" >> rewrite [reflexive] }
  rewrite [go]; rewrite [cut]; cases "vlane (pow2 s) a i = vlane (pow2 s) b i" { simp [h2] } { simp [h2] }
qed

theorem step_three: !u o e d n m k c g a b v q f R W r z c2 p h nf vf P.
  f p = Wide (Wthree u o e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  (!w x y. wthree u o (8 * k) w x y = g x y) ==> vget r n = vall a ==> vget r m = vall b ==> lane_two k g a b = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 e = k" { assumption }
  have shape "!w x y. wthree u o (8 * k) w x y = g x y" { assumption }
  have two "vput k (\i. g (vlane k a i) (vlane k b i)) = v" { have w "lane_two k g a b = v" { assumption }; unfold_at w [lane_two_def]; assumption }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (\i. wthree u o (8 * k) (wlane k (lanes r d) i) (wlane k (lanes r n) i) (wlane k (lanes r m) i)) = vput k (\i. g (vlane k a i) (vlane k b i))"
  { apply vput_same "k" "c" { assumption } { assumption } { intro
      have x "wlane k (lanes r n) i = vlane k a i" { apply wlane_vget >> assumption }
      have y "wlane k (lanes r m) i = vlane k b i" { apply wlane_vget >> assumption }
      rewrite [shape, x, y] } }
  apply enter "Wide (Wthree u o e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, size, vall_set, fold, same, two, pc]; assumption
qed

theorem step_ushl: !e d n m k c a b q f R W r z c2 p h nf vf P.
  f p = Wide (Wushl e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_ushl e a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 e = k" { assumption }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (\i. wushl (8 * k) (wlane k (lanes r n) i) (wlane k (lanes r m) i)) = lane_ushl e a b 0"
  { unfold [lane_ushl_def, lane_two_def]; rewrite [size]
    apply vput_same "k" "c" { assumption } { assumption } { intro
      have x "wlane k (lanes r n) i = vlane k a i" { apply wlane_vget >> assumption }
      have y "wlane k (lanes r m) i = vlane k b i" { apply wlane_vget >> assumption }
      rewrite [x, y] } }
  apply enter "Wide (Wushl e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, size, vall_set, fold, same, pc]; assumption
qed

theorem mix_even_0: !(x:num -> num) y i. wmix 1 1 x y i = (if i < 8 then x (2 * i + 0) else y (2 * DIFF i 8 + 0))
proof
  intro
  have low "MOD 1 4 = 1" { simp }
  have high "DIV 1 4 = 0" { simp }
  have size "DIV 16 1 = 16" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 8"
  { have here "2 * i < 16" { arith }; have own "i < 8" { assumption }; { simp [here, own] } }
  { have here "~(2 * i < 16)" { arith }; have own "~(i < 8)" { assumption }; have there "DIFF (2 * i) 16 = 2 * DIFF i 8" { diffs; arith }; { simp [here, own, there] } }
qed

theorem mix_even_1: !(x:num -> num) y i. wmix 1 2 x y i = (if i < 4 then x (2 * i + 0) else y (2 * DIFF i 4 + 0))
proof
  intro
  have low "MOD 1 4 = 1" { simp }
  have high "DIV 1 4 = 0" { simp }
  have size "DIV 16 2 = 8" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 4"
  { have here "2 * i < 8" { arith }; have own "i < 4" { assumption }; { simp [here, own] } }
  { have here "~(2 * i < 8)" { arith }; have own "~(i < 4)" { assumption }; have there "DIFF (2 * i) 8 = 2 * DIFF i 4" { diffs; arith }; { simp [here, own, there] } }
qed

theorem mix_even_2: !(x:num -> num) y i. wmix 1 4 x y i = (if i < 2 then x (2 * i + 0) else y (2 * DIFF i 2 + 0))
proof
  intro
  have low "MOD 1 4 = 1" { simp }
  have high "DIV 1 4 = 0" { simp }
  have size "DIV 16 4 = 4" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 2"
  { have here "2 * i < 4" { arith }; have own "i < 2" { assumption }; { simp [here, own] } }
  { have here "~(2 * i < 4)" { arith }; have own "~(i < 2)" { assumption }; have there "DIFF (2 * i) 4 = 2 * DIFF i 2" { diffs; arith }; { simp [here, own, there] } }
qed

theorem mix_even_3: !(x:num -> num) y i. wmix 1 8 x y i = (if i < 1 then x (2 * i + 0) else y (2 * DIFF i 1 + 0))
proof
  intro
  have low "MOD 1 4 = 1" { simp }
  have high "DIV 1 4 = 0" { simp }
  have size "DIV 16 8 = 2" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 1"
  { have here "2 * i < 2" { arith }; have own "i < 1" { assumption }; { simp [here, own] } }
  { have here "~(2 * i < 2)" { arith }; have own "~(i < 1)" { assumption }; have there "DIFF (2 * i) 2 = 2 * DIFF i 1" { diffs; arith }; { simp [here, own, there] } }
qed

theorem mix_odd_0: !(x:num -> num) y i. wmix 5 1 x y i = (if i < 8 then x (2 * i + 1) else y (2 * DIFF i 8 + 1))
proof
  intro
  have low "MOD 5 4 = 1" { simp }
  have high "DIV 5 4 = 1" { simp }
  have size "DIV 16 1 = 16" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 8"
  { have here "2 * i + 1 < 16" { arith }; have own "i < 8" { assumption }; { simp [here, own] } }
  { have here "~(2 * i + 1 < 16)" { arith }; have own "~(i < 8)" { assumption }; have there "DIFF (2 * i + 1) 16 = 2 * DIFF i 8 + 1" { diffs; arith }; { simp [here, own, there] } }
qed

theorem mix_odd_1: !(x:num -> num) y i. wmix 5 2 x y i = (if i < 4 then x (2 * i + 1) else y (2 * DIFF i 4 + 1))
proof
  intro
  have low "MOD 5 4 = 1" { simp }
  have high "DIV 5 4 = 1" { simp }
  have size "DIV 16 2 = 8" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 4"
  { have here "2 * i + 1 < 8" { arith }; have own "i < 4" { assumption }; { simp [here, own] } }
  { have here "~(2 * i + 1 < 8)" { arith }; have own "~(i < 4)" { assumption }; have there "DIFF (2 * i + 1) 8 = 2 * DIFF i 4 + 1" { diffs; arith }; { simp [here, own, there] } }
qed

theorem mix_odd_2: !(x:num -> num) y i. wmix 5 4 x y i = (if i < 2 then x (2 * i + 1) else y (2 * DIFF i 2 + 1))
proof
  intro
  have low "MOD 5 4 = 1" { simp }
  have high "DIV 5 4 = 1" { simp }
  have size "DIV 16 4 = 4" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 2"
  { have here "2 * i + 1 < 4" { arith }; have own "i < 2" { assumption }; { simp [here, own] } }
  { have here "~(2 * i + 1 < 4)" { arith }; have own "~(i < 2)" { assumption }; have there "DIFF (2 * i + 1) 4 = 2 * DIFF i 2 + 1" { diffs; arith }; { simp [here, own, there] } }
qed

theorem mix_odd_3: !(x:num -> num) y i. wmix 5 8 x y i = (if i < 1 then x (2 * i + 1) else y (2 * DIFF i 1 + 1))
proof
  intro
  have low "MOD 5 4 = 1" { simp }
  have high "DIV 5 4 = 1" { simp }
  have size "DIV 16 8 = 2" { simp }
  rewrite [wmix_def, low, high, size]
  cases "i < 1"
  { have here "2 * i + 1 < 2" { arith }; have own "i < 1" { assumption }; { simp [here, own] } }
  { have here "~(2 * i + 1 < 2)" { arith }; have own "~(i < 1)" { assumption }; have there "DIFF (2 * i + 1) 2 = 2 * DIFF i 1 + 1" { diffs; arith }; { simp [here, own, there] } }
qed

theorem step_mix: !o j e d n m k c g a b v q f R W r z c2 p h nf vf P.
  f p = Wide (Wmix o e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  (!(x:num -> num) y i. wmix o k x y i = (if i < g then x (2 * i + j) else y (2 * DIFF i g + j))) ==>
  (!i. k * i + k <= 16 ==> i < g ==> k * (2 * i + j) + k <= 16) ==>
  (!i. k * i + k <= 16 ==> ~(i < g) ==> k * (2 * DIFF i g + j) + k <= 16) ==>
  vget r n = vall a ==> vget r m = vall b ==>
  vput k (\i. if i < g then vlane k a (2 * i + j) else vlane k b (2 * DIFF i g + j)) = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 e = k" { assumption }
  have shape "!(x:num -> num) y i. wmix o k x y i = (if i < g then x (2 * i + j) else y (2 * DIFF i g + j))" { assumption }
  have two "vput k (\i. if i < g then vlane k a (2 * i + j) else vlane k b (2 * DIFF i g + j)) = v" { assumption }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (wmix o k (wlane k (lanes r n)) (wlane k (lanes r m))) = vput k (\i. if i < g then vlane k a (2 * i + j) else vlane k b (2 * DIFF i g + j))"
  { apply vput_same "k" "c" { assumption } { assumption } { intro
      rewrite [shape]
      have first "!i. k * i + k <= 16 ==> i < g ==> k * (2 * i + j) + k <= 16" { assumption }
      have second "!i. k * i + k <= 16 ==> ~(i < g) ==> k * (2 * DIFF i g + j) + k <= 16" { assumption }
      cases "i < g"
      { have own "i < g" { assumption }
        have fits "k * (2 * i + j) + k <= 16" { apply first >> assumption }
        have here "wlane k (lanes r n) (2 * i + j) = vlane k a (2 * i + j)" { apply wlane_vget >> assumption }
        simp [own, here] }
      { have own "~(i < g)" { assumption }
        have fits "k * (2 * DIFF i g + j) + k <= 16" { apply second >> assumption }
        have here "wlane k (lanes r m) (2 * DIFF i g + j) = vlane k b (2 * DIFF i g + j)" { apply wlane_vget >> assumption }
        simp [own, here] } } }
  apply enter "Wide (Wmix o e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, size, vall_set, fold, same, two, pc]; assumption
qed

theorem mix_ziplow_0: !(x:num -> num) y i. wmix 3 1 x y i = (if MOD i 2 = 0 then x (0 + DIV i 2) else y (0 + DIV i 2))
proof
  intro
  have low "MOD 3 4 = 3" { simp }
  have high "DIV 3 4 * DIV 8 1 = 0" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem mix_ziplow_1: !(x:num -> num) y i. wmix 3 2 x y i = (if MOD i 2 = 0 then x (0 + DIV i 2) else y (0 + DIV i 2))
proof
  intro
  have low "MOD 3 4 = 3" { simp }
  have high "DIV 3 4 * DIV 8 2 = 0" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem mix_ziplow_2: !(x:num -> num) y i. wmix 3 4 x y i = (if MOD i 2 = 0 then x (0 + DIV i 2) else y (0 + DIV i 2))
proof
  intro
  have low "MOD 3 4 = 3" { simp }
  have high "DIV 3 4 * DIV 8 4 = 0" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem mix_ziplow_3: !(x:num -> num) y i. wmix 3 8 x y i = (if MOD i 2 = 0 then x (0 + DIV i 2) else y (0 + DIV i 2))
proof
  intro
  have low "MOD 3 4 = 3" { simp }
  have high "DIV 3 4 * DIV 8 8 = 0" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem mix_ziphigh_0: !(x:num -> num) y i. wmix 7 1 x y i = (if MOD i 2 = 0 then x (8 + DIV i 2) else y (8 + DIV i 2))
proof
  intro
  have low "MOD 7 4 = 3" { simp }
  have high "DIV 7 4 * DIV 8 1 = 8" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem mix_ziphigh_1: !(x:num -> num) y i. wmix 7 2 x y i = (if MOD i 2 = 0 then x (4 + DIV i 2) else y (4 + DIV i 2))
proof
  intro
  have low "MOD 7 4 = 3" { simp }
  have high "DIV 7 4 * DIV 8 2 = 4" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem mix_ziphigh_2: !(x:num -> num) y i. wmix 7 4 x y i = (if MOD i 2 = 0 then x (2 + DIV i 2) else y (2 + DIV i 2))
proof
  intro
  have low "MOD 7 4 = 3" { simp }
  have high "DIV 7 4 * DIV 8 4 = 2" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem mix_ziphigh_3: !(x:num -> num) y i. wmix 7 8 x y i = (if MOD i 2 = 0 then x (1 + DIV i 2) else y (1 + DIV i 2))
proof
  intro
  have low "MOD 7 4 = 3" { simp }
  have high "DIV 7 4 * DIV 8 8 = 1" { simp }
  rewrite [wmix_def, low, high]
  { simp }
qed

theorem step_zip: !o j e d n m k c g a b v q f R W r z c2 p h nf vf P.
  f p = Wide (Wmix o e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  (!(x:num -> num) y i. wmix o k x y i = (if MOD i 2 = 0 then x (j + DIV i 2) else y (j + DIV i 2))) ==>
  (!i. k * i + k <= 16 ==> MOD i 2 = 0 ==> k * (j + DIV i 2) + k <= 16) ==>
  (!i. k * i + k <= 16 ==> ~(MOD i 2 = 0) ==> k * (j + DIV i 2) + k <= 16) ==>
  vget r n = vall a ==> vget r m = vall b ==>
  vput k (\i. if MOD i 2 = 0 then vlane k a (j + DIV i 2) else vlane k b (j + DIV i 2)) = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 e = k" { assumption }
  have shape "!(x:num -> num) y i. wmix o k x y i = (if MOD i 2 = 0 then x (j + DIV i 2) else y (j + DIV i 2))" { assumption }
  have two "vput k (\i. if MOD i 2 = 0 then vlane k a (j + DIV i 2) else vlane k b (j + DIV i 2)) = v" { assumption }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (wmix o k (wlane k (lanes r n)) (wlane k (lanes r m))) = vput k (\i. if MOD i 2 = 0 then vlane k a (j + DIV i 2) else vlane k b (j + DIV i 2))"
  { apply vput_same "k" "c" { assumption } { assumption } { intro
      rewrite [shape]
      have first "!i. k * i + k <= 16 ==> MOD i 2 = 0 ==> k * (j + DIV i 2) + k <= 16" { assumption }
      have second "!i. k * i + k <= 16 ==> ~(MOD i 2 = 0) ==> k * (j + DIV i 2) + k <= 16" { assumption }
      cases "MOD i 2 = 0"
      { have own "MOD i 2 = 0" { assumption }
        have fits "k * (j + DIV i 2) + k <= 16" { apply first >> assumption }
        have here "wlane k (lanes r n) (j + DIV i 2) = vlane k a (j + DIV i 2)" { apply wlane_vget >> assumption }
        simp [own, here] }
      { have own "~(MOD i 2 = 0)" { assumption }
        have fits "k * (j + DIV i 2) + k <= 16" { apply second >> assumption }
        have here "wlane k (lanes r m) (j + DIV i 2) = vlane k b (j + DIV i 2)" { apply wlane_vget >> assumption }
        simp [own, here] } } }
  apply enter "Wide (Wmix o e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, size, vall_set, fold, same, two, pc]; assumption
qed

theorem byte_two: !(g:num -> num -> num) a b i. i < 16 ==> vbyte (lane_two 1 g a b) i = MOD (g (vbyte a i) (vbyte b i)) 256
proof
  intro; unfold [lane_two_def]
  have at "i = 1 * i + 0" { arith }
  have go "vbyte (vput 1 (\i. g (vlane 1 a i) (vlane 1 b i))) (1 * i + 0) = MOD (DIV (g (vlane 1 a i) (vlane 1 b i)) (octet_limit 0)) 256" { apply vput_byte "1" "\i. g (vlane 1 a i) (vlane 1 b i)" "i" "0" >> arith }
  have back "1 * i + 0 = i" { arith }
  have one "!v. vlane 1 v i = vbyte v i" { intro; unfold [vlane_def]; have t "1 * i = i" { arith }; rewrite [t, load_one] }
  have none "!x. DIV x 1 = x" { intro; arith }
  unfold_at go [back, octet_limit_def, one, none]; assumption
qed

theorem step_ceq: !d n m a b q f R W r z c p h nf vf P.
  f p = Vector (Vceq d n m) ==> WADD p 4 = q ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_equal 0 a b 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have unit "pow2 0 = 1" { rewrite [pow2_zero] }
  have eight "DIFF (pow2 8) 1 = 255" { simp [pow2_num] }
  have same "setv r d (\i. if lanes r n i = lanes r m i then 255 else 0) = setv r d (vall (lane_equal 0 a b 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have go "vbyte (lane_two 1 (\x y. if x = y then DIFF (pow2 8) 1 else 0) a b) i = MOD (if vbyte a i = vbyte b i then DIFF (pow2 8) 1 else 0) 256" { apply byte_two "\x y. if x = y then DIFF (pow2 8) 1 else 0"; assumption }
    unfold [vall_def, lane_equal_def]; have yes "(i < 16) = T" { simp }
    rewrite [unit, x, y, yes, select_yes, go]; rewrite [eight]; cases "vbyte a i = vbyte b i" { simp [h7] } { simp [h7] } }
  apply enter "Vector (Vceq d n m)" { assumption }
  rewrite [go_def, vgo_def, pc, same]; assumption
qed

theorem step_hi: !d n m a b q f R W r z c p h nf vf P.
  f p = Vector (Vhi d n m) ==> WADD p 4 = q ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_above 0 a b 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have unit "pow2 0 = 1" { rewrite [pow2_zero] }
  have eight "DIFF (pow2 8) 1 = 255" { simp [pow2_num] }
  have same "setv r d (\i. if lanes r m i < lanes r n i then 255 else 0) = setv r d (vall (lane_above 0 a b 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have go "vbyte (lane_two 1 (\x y. if y < x then DIFF (pow2 8) 1 else 0) a b) i = MOD (if vbyte b i < vbyte a i then DIFF (pow2 8) 1 else 0) 256" { apply byte_two "\x y. if y < x then DIFF (pow2 8) 1 else 0"; assumption }
    unfold [vall_def, lane_above_def]; have yes "(i < 16) = T" { simp }
    rewrite [unit, x, y, yes, select_yes, go]; rewrite [eight]; cases "vbyte b i < vbyte a i" { simp [h7] } { simp [h7] } }
  apply enter "Vector (Vhi d n m)" { assumption }
  rewrite [go_def, vgo_def, pc, same]; assumption
qed

theorem step_dup: !v d n s x q f R W r z c p h nf vf P.
  f p = Wide (Wdup v d n) ==> WADD p 4 = q ==> ~(n = 31) ==> wunit v = pow2 s ==> r n = x ==> x < WORD ==>
  returns f R W (Mach (setv r d (vall (lane_spread s x 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "wunit v = pow2 s" { assumption }
  have own "r n = x" { assumption }
  have none "(n = 31) = F" { simp }
  have fits "MOD x WORD = x" { apply within_word; assumption }
  have wide "alim 1 = WORD" { unfold [alim_def]; simp }
  apply enter "Wide (Wdup v d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, size, vall_set, aget_def, none, select_no, own, wide, fits, pc]
  have e "vnum (wput (pow2 s) (\i. x)) = lane_spread s x 0 0" { unfold [lane_spread_def, vput_def]; simp }
  rewrite [e]; assumption
qed

theorem run_same: !n (P:num -> bool) Q. (!j. j < n ==> P j = Q j) ==> run n P = run n Q
proof
  apply num_induct
  { intro; rewrite [run_def] }
  { intro
    have first "P 0 = Q 0" { apply h2; arith }
    have rest "run n (\i. P (i + 1)) = run n (\i. Q (i + 1))" { apply h1; intro; apply h2; arith }
    rewrite [run_def, first, rest] }
qed

theorem run_full: !a b (P:num -> bool). (!j. j < a ==> P j) ==> run (a + b) P = a + run b (\i. P (i + a))
proof
  apply num_induct
  { intro; have z "0 + b = b" { arith }; have e "run b (\i. P (i + 0)) = run b P" { apply run_same; intro; rewrite [add_zero] }; rewrite [z, e]; arith }
  { intro
    have s "SUC n + b = SUC (n + b)" { arith }
    have yes "P 0 = T" { have t "P 0" { apply h2; arith }; simp }
    have rest "run (n + b) (\i. P (i + 1)) = n + run b (\i. P (i + n + 1))" { apply h1 "b" "\i. P (i + 1)"; intro; apply h2; arith }
    have e "run b (\i. P (i + n + 1)) = run b (\i. P (i + SUC n))" { apply run_same; intro; have t "j + n + 1 = j + SUC n" { arith }; rewrite [t] }
    rewrite [s, run_def, yes, select_yes, rest, e]; arith }
qed

theorem run_stop: !n (P:num -> bool). 0 < n ==> ~P 0 ==> run n P = 0
proof
  intro; have more "?m. n = SUC m" { exists "DIFF n 1"; diffs; arith }
  cases more; have at "n = SUC m" { assumption }
  have no "P 0 = F" { simp }
  rewrite [at, run_def, no, select_no]
qed

theorem run_group: !c k (P:num -> bool) Q. 0 < k ==> (!i j. i < c ==> j < k ==> P (k * i + j) = Q i) ==> run (k * c) P = k * run c Q
proof
  apply num_induct
  { intro; have z "k * 0 = 0" { arith }; rewrite [z, run_def]; arith }
  { intro
    have s "k * SUC n = k + k * n" { have t "SUC n = n + 1" { arith }; have o "k * 1 = k" { arith }; rewrite [t, arith_mult_add, o]; arith }
    have none "k * 0 = 0" { arith }
    have lead "!j. j < k ==> P j = Q 0" { intro; have t "P (k * 0 + j) = Q 0" { apply h3 { arith } { assumption } }; have o "k * 0 + j = j" { arith }; unfold_at t [o]; assumption }
    cases "(Q:num -> bool) 0"
    { have yes "Q 0 = T" { simp }
      have all "run (k + k * n) P = k + run (k * n) (\i. P (i + k))" { apply run_full; intro; have t "P j = Q 0" { apply lead; assumption }; rewrite [t]; assumption }
      have rest "run (k * n) (\i. P (i + k)) = k * run n (\i. Q (i + 1))"
      { apply h1 "k" "\i. P (i + k)" "\i. Q (i + 1)" { assumption } { intro
          have t "P (k * (i + 1) + j) = Q (i + 1)" { apply h3 { arith } { assumption } }
          have o "k * (i + 1) + j = k * i + j + k" { have u "k * 1 = k" { arith }; rewrite [arith_mult_add, u]; arith }
          unfold_at t [o]; assumption } }
      have open "k * (1 + run n (\i. Q (i + 1))) = k + k * run n (\i. Q (i + 1))" { have u "k * 1 = k" { arith }; rewrite [arith_mult_add, u] }
      rewrite [s, all, rest, run_def, yes, select_yes, open] }
    { have no "Q 0 = F" { simp }
      have stop "run (k + k * n) P = 0" { apply run_stop { arith } { have t "P 0 = Q 0" { apply lead; assumption }; rewrite [t]; assumption } }
      rewrite [s, stop, run_def, no, select_no, none] } }
qed

theorem top_bytes: !k t. k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> t < k ==> MOD (DIV (DIFF (pow2 (8 * k)) 1) (octet_limit t)) 256 = 255
proof
  intro
  have split "t = 0 \/ t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7" { cases h1 >> arith }
  rewrite [octet_pow]
  cases h1 >> { cases split >> { { rewrite [h1, h3]; simp [pow2_num] } | { have no "F" { arith }; absurd } } }
qed

theorem top_other: !k. k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> ~(DIFF (pow2 (8 * k)) 1 = 0)
proof
  intro; note b top_bytes "k" "0"
  have g "MOD (DIV (DIFF (pow2 (8 * k)) 1) (octet_limit 0)) 256 = 255" { apply b; cases h1 >> arith }
  unfold_at g [h2, octet_limit_def]
  have z "MOD (DIV 0 1) 256 = 0" { arith }
  unfold_at g [z]; arith
qed

theorem lane_byte: !k v i t. t < k ==> vbyte v (k * i + t) = MOD (DIV (vlane k v i) (octet_limit t)) 256
proof
  intro; unfold [vlane_def]
  have go "MOD (DIV (load k (vbyte v) (k * i)) (octet_limit t)) 256 = vbyte v (k * i + t)" { apply load_digit { assumption } { intro; apply vbyte_small } }
  rewrite [go]
qed

theorem flags_bytes: !s k c v. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> masked s v ==>
  (!i t. i < c ==> t < k ==> vbyte v (k * i + t) = (if vlane k v i = 0 then 0 else 255))
proof
  intro; have e "pow2 s = k" { assumption }
  unfold_at h4 [masked_def, e]
  have fit "k * i + k <= 16" { have u "k * (i + 1) <= k * c" { apply arith_le_mul; arith }; have o "k * 1 = k" { arith }; unfold_at u [arith_mult_add, o]; arith }
  have both "vlane k v i = 0 \/ vlane k v i = DIFF (pow2 (8 * k)) 1" { apply h4; assumption }
  have at "vbyte v (k * i + t) = MOD (DIV (vlane k v i) (octet_limit t)) 256" { apply lane_byte; assumption }
  cases both
  { have z "vlane k v i = 0" { assumption }; have d "MOD (DIV 0 (octet_limit t)) 256 = 0" { have small "0 < octet_limit t" { apply octet_some }; have q "DIV 0 (octet_limit t) = 0" { apply arith_div "0" "octet_limit t" "0" "0" >> { arith | assumption } }; rewrite [q]; arith }
    rewrite [at, z, d]; simp }
  { have z "vlane k v i = DIFF (pow2 (8 * k)) 1" { assumption }
    have d "MOD (DIV (DIFF (pow2 (8 * k)) 1) (octet_limit t)) 256 = 255" { apply top_bytes >> assumption }
    have n "~(DIFF (pow2 (8 * k)) 1 = 0)" { apply top_other; assumption }
    rewrite [at, z, d]; simp [n] }
qed

theorem flags_run: !s k c v. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> masked s v ==>
  run 16 (\j. vbyte v j = 0) = k * lane_first s v 0 0
proof
  intro; have e "pow2 s = k" { assumption }; have whole "k * c = 16" { assumption }
  have some "0 < k" { cases h2 >> arith }
  have lanes "DIV 16 k = c" { apply arith_div "16" "k" "c" "0" { have t "c * k = k * c" { apply arith_mult_comm }; rewrite [t]; arith } { assumption } }
  have go "run (k * c) (\j. vbyte v j = 0) = k * run c (\i. vlane k v i = 0)"
  { apply run_group { assumption } { intro
      have t "vbyte v (k * i + j) = (if vlane k v i = 0 then 0 else 255)" { apply flags_bytes "s" "k" "c" "v" >> assumption }
      rewrite [t]; cases "vlane k v i = 0" >> simp [h7] } }
  unfold_at go [whole]
  unfold [lane_first_def]; rewrite [e, lanes]; assumption
qed

theorem flags_ends: !s k c v. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> masked s v ==>
  (!j. j < 16 ==> vbyte v j = (if vbyte v j = 0 then 0 else 255))
proof
  intro
  have some "0 < k" { cases h2 >> arith }
  have d "j = k * DIV j k + MOD j k /\ MOD j k < k" { apply div_mod; assumption }
  have lt "k * DIV j k < k * c" { arith }
  have le "DIV j k < c" { cases "DIV j k < c" { assumption } { have ge "c <= DIV j k" { arith }; have mono "k * c <= k * DIV j k" { apply arith_le_mul; assumption }; arith } }
  have t "vbyte v (k * DIV j k + MOD j k) = (if vlane k v (DIV j k) = 0 then 0 else 255)" { apply flags_bytes "s" "k" "c" "v" >> { assumption | cases d >> assumption } }
  have back "k * DIV j k + MOD j k = j" { arith }
  unfold_at t [back]; rewrite [h6]; cases "vlane k v (DIV j k) = 0" >> simp [h7]
qed

theorem end_two: !b. b = (if b = 0 then 0 else 255) ==> b = 0 \/ b = 255
proof
  intro; cases "b = 0" { left; assumption }
  { have n "(b = 0) = F" { simp }; unfold_at h1 [n, select_no]; right; assumption }
qed

theorem dget_limit: !(r:num -> num) n. dget r n < WORD
proof
  intro; unfold [dget_def, WORD_def]
  have l "!j. MOD (lanes r n j) 256 < 256" { intro; arith }
  note l0 l "0"; note l1 l "1"; note l2 l "2"; note l3 l "3"; note l4 l "4"; note l5 l "5"; note l6 l "6"; note l7 l "7"; arith
qed

theorem get_low: !(r:num -> num) n. wlane 8 (lanes r n) 0 = dget r n
proof
  intro
  have more "!m a. load (SUC m) (\j. MOD (lanes r n j) 256) a = (\j. MOD (lanes r n j) 256) a + 256 * load m (\j. MOD (lanes r n j) 256) (a + 1)" { intro; rewrite [load_def] }
  have s1 "SUC 0 = 1" { arith }
  have s2 "SUC 1 = 2" { arith }
  have s3 "SUC 2 = 3" { arith }
  have s4 "SUC 3 = 4" { arith }
  have s5 "SUC 4 = 5" { arith }
  have s6 "SUC 5 = 6" { arith }
  have s7 "SUC 6 = 7" { arith }
  have s8 "SUC 7 = 8" { arith }
  have t1 "0 + 1 = 1" { arith }
  have t2 "1 + 1 = 2" { arith }
  have t3 "2 + 1 = 3" { arith }
  have t4 "3 + 1 = 4" { arith }
  have t5 "4 + 1 = 5" { arith }
  have t6 "5 + 1 = 6" { arith }
  have t7 "6 + 1 = 7" { arith }
  have t8 "7 + 1 = 8" { arith }
  have z "8 * 0 = 0" { arith }
  note m8 more "7" "0"; unfold_at m8 [s8, t1]
  note m7 more "6" "1"; unfold_at m7 [s7, t2]
  note m6 more "5" "2"; unfold_at m6 [s6, t3]
  note m5 more "4" "3"; unfold_at m5 [s5, t4]
  note m4 more "3" "4"; unfold_at m4 [s4, t5]
  note m3 more "2" "5"; unfold_at m3 [s3, t6]
  note m2 more "1" "6"; unfold_at m2 [s2, t7]
  note m1 more "0" "7"; unfold_at m1 [s1, t8]
  have none "load 0 (\j. MOD (lanes r n j) 256) 8 = 0" { rewrite [load_def] }
  unfold [wlane_def, dget_def]; arith
qed

theorem go_get: !d n. ~(d = 31) ==> (!R W (r:num -> num) z c p h nf vf.
  go (Wide (Wget 1 8 d n)) R W r z c p h nf vf = Mach (UPDATE r d (dget r n)) z c (WADD p 4) h nf vf)
proof
  intro
  have none "(d = 31) = F" { simp }
  have size "wunit 8 = 8" { unfold [wunit_def]; simp }
  have place "DIV 8 (2 * 8) = 0" { arith }
  have wide "alim 1 = WORD" { unfold [alim_def]; simp }
  have small "dget r n < WORD" { apply dget_limit }
  have fits "MOD (dget r n) WORD = dget r n" { apply within_word; assumption }
  rewrite [go_def, wgo_def, size, place, get_low, aput_def, none, select_no, wide, fits]
qed

theorem step_bits: !s k c t d n v q w f R W r z c2 p h nf vf P.
  f p = Vector (Vshrn t n) ==> (f q = Wide (Wget 1 8 d t) \/ f q = Vector (Vfmovx d t)) ==> WADD p 4 = q ==> WADD q 4 = w ==> vget r n = vall v ==>
  pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> masked s v ==> ~(d = 31) ==>
  returns f R W (Mach (UPDATE (setv r t (vfine v)) d (lane_bits s v 0 0)) z c2 w h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have next "WADD q 4 = w" { assumption }
  have ends "!j. j < 16 ==> vbyte v j = (if vbyte v j = 0 then 0 else 255)" { apply flags_ends "s" "k" "c" "v" >> assumption }
  have fine "setv r t (\i. if i < 8 then MOD (DIV (MOD (lanes r n (2 * i)) 256 + 256 * MOD (lanes r n (2 * i + 1)) 256) 16) 256 else 0) = setv r t (vfine v)"
  { apply setv_same; intro; unfold [vfine_def]; cases "i < 8"
    { have x "lanes r n (2 * i) = vbyte v (2 * i)" { apply vget_byte { assumption } { arith } }
      have y "lanes r n (2 * i + 1) = vbyte v (2 * i + 1)" { apply vget_byte { assumption } { arith } }
      have s "!a. MOD (vbyte v a) 256 = vbyte v a" { intro; unfold [vbyte_def]; arith }
      simp [x, y, s] }
    { simp } }
  have value "dget (setv r t (vfine v)) t = lane_bits s v 0 0"
  { unfold [lane_bits_def]; apply low_nibs; intro
    have at "lanes (setv r t (vfine v)) t j = vfine v j" { apply setv_lane; assumption }
    unfold_at at [lanes_at]; rewrite [h13]; unfold [vfine_def]; cases "j < 8"
    { have x "vbyte v (2 * j) = (if vbyte v (2 * j) = 0 then 0 else 255)" { apply ends; arith }
      have y "vbyte v (2 * j + 1) = (if vbyte v (2 * j + 1) = 0 then 0 else 255)" { apply ends; arith }
      have yes "(j < 8) = T" { simp }
      rewrite [yes, select_yes]
      have xs "vbyte v (2 * j) = 0 \/ vbyte v (2 * j) = 255" { apply end_two; assumption }
      have ys "vbyte v (2 * j + 1) = 0 \/ vbyte v (2 * j + 1) = 255" { apply end_two; assumption }
      cases xs >> { cases ys >> { simp [h15, h16] } } }
    { simp } }
  apply enter "Vector (Vshrn t n)" { assumption }
  rewrite [go_def, vgo_def, pc, fine]
  have got "!R W (r:num -> num) z c p h nf vf. go (Wide (Wget 1 8 d t)) R W r z c p h nf vf = Mach (UPDATE r d (dget r t)) z c (WADD p 4) h nf vf" { apply go_get; assumption }
  cases h2
  { apply enter "Wide (Wget 1 8 d t)" { assumption }; rewrite [got, next, value]; assumption }
  { apply enter "Vector (Vfmovx d t)" { assumption }; rewrite [go_def, vgo_def, next, value]; assumption }
qed

theorem nibs_limit: !n (P:num -> bool). nibs n P < pow2 (4 * n)
proof
  apply num_induct
  { intro; have z "4 * 0 = 0" { arith }; rewrite [nibs_def, z, pow2_zero]; arith }
  { intro
    have u "4 * SUC n = SUC (SUC (SUC (SUC (4 * n))))" { arith }
    note low h1 "\i. P (i + 1)"
    rewrite [nibs_def, u, pow2_def]; cases "(P:num -> bool) 0" >> { simp [h2]; arith } }
qed

theorem packed_predicate_word: !s v. lane_bits s v 0 0 < WORD
proof
  intro
  have e "4 * 16 = 64" { arith }
  note bound nibs_limit "16" "\j. vbyte v j = 0"
  unfold_at bound [e, pow2_64]; unfold [lane_bits_def, WORD_def]; assumption
qed

theorem step_first: !s k c l d n v q1 q2 q f R W r z c2 p h nf vf P.
  f p = Ext (Dp1 1 0 d n) ==> f q1 = Ext (Dp1 1 4 d d) ==> f q2 = Ext (Bfm 1 2 d d l 63) ==>
  WADD p 4 = q1 ==> WADD q1 4 = q2 ==> WADD q2 4 = q ==> ~(d = 31) ==> ~(n = 31) ==> r n = lane_bits s v 0 0 ==>
  pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> masked s v ==>
  (!x y. x < WORD ==> MOD (abfm 1 2 l 63 y (MOD x WORD)) WORD = DIV x (4 * k)) ==>
  returns f R W (Mach (UPDATE r d (lane_first s v 0 0)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have p1 "WADD p 4 = q1" { assumption }
  have p2 "WADD q1 4 = q2" { assumption }
  have p3 "WADD q2 4 = q" { assumption }
  have own1 "r n = nibs 16 (\j. vbyte v j = 0)" { have t "r n = lane_bits s v 0 0" { assumption }; unfold_at t [lane_bits_def]; assumption }
  have some "0 < k" { cases h11 >> arith }
  have group "run 16 (\j. vbyte v j = 0) = k * lane_first s v 0 0" { apply flags_run "s" "k" "c" "v" >> assumption }
  have nd "(d = 31) = F" { simp }
  have nn "(n = 31) = F" { simp }
  note most run_most "16" "\j. vbyte v j = 0"
  note tally nibs_count "\j. vbyte v j = 0"
  have tiny "nibs 16 (\j. vbyte v j = 0) < WORD"
  { note g nibs_limit "16" "\j. vbyte v j = 0"; have w "4 * 16 = 64" { arith }; unfold_at g [w]; rewrite [word_size]; assumption }
  have m0 "MOD (nibs 16 (\j. vbyte v j = 0)) WORD = nibs 16 (\j. vbyte v j = 0)" { apply within_word; assumption }
  have m1 "MOD (aone 1 0 (nibs 16 (\j. vbyte v j = 0))) WORD = aone 1 0 (nibs 16 (\j. vbyte v j = 0))"
  { apply within_word; simp [aone_def, abits_def]; note g mirror_range "64" "nibs 16 (\j. vbyte v j = 0)" "0"; have o "pow2 64 * 0 = 0" { arith }; have w "WORD = pow2 64" { apply word_size }; rewrite [w]; unfold_at g [o]; arith }
  have m2 "MOD (4 * run 16 (\j. vbyte v j = 0)) WORD = 4 * run 16 (\j. vbyte v j = 0)" { apply within_word; unfold [WORD_def]; arith }
  have m3 "MOD (4 * (k * lane_first s v 0 0)) WORD = 4 * (k * lane_first s v 0 0)" { apply within_word; unfold [WORD_def]; arith }
  have over "!a b. UPDATE (UPDATE r d a) d b = UPDATE r d b" { intro; unfold [UPDATE_def]; apply ext_eq; intro; cases "x = (d:num)" >> simp }
  have own "!a. UPDATE r d a d = a" { intro; simp [UPDATE_def] }
  have last "MOD (abfm 1 2 l 63 (4 * (k * lane_first s v 0 0)) (4 * (k * lane_first s v 0 0))) WORD = lane_first s v 0 0"
  { have t "MOD (abfm 1 2 l 63 (4 * (k * lane_first s v 0 0)) (MOD (4 * (k * lane_first s v 0 0)) WORD)) WORD = DIV (4 * (k * lane_first s v 0 0)) (4 * k)" { apply h14; unfold [WORD_def]; arith }
    have u "lane_first s v 0 0 * (4 * k) + 0 = 4 * (k * lane_first s v 0 0)" { have e1 "lane_first s v 0 0 * (4 * k) = 4 * k * lane_first s v 0 0" { apply arith_mult_comm }; note e2 arith_mult_assoc "4" "k" "lane_first s v 0 0"; rewrite [e1]; arith }
    have q "DIV (4 * (k * lane_first s v 0 0)) (4 * k) = lane_first s v 0 0" { apply arith_div "4 * (k * lane_first s v 0 0)" "4 * k" "lane_first s v 0 0" "0" { assumption } { arith } }
    unfold_at t [m3]; rewrite [h16, q] }
  apply write_form "Ext (Dp1 1 0 d n)" "UPDATE r d (aone 1 0 (nibs 16 (\j. vbyte v j = 0)))" "z" "c2" "nf" "vf" "q1" { assumption } { rewrite [go_def, ago_def, aput_def, aget_def, nd, nn, select_no, own1, alim_def]; simp [m0, m1, p1] }
  apply write_form "Ext (Dp1 1 4 d d)" "UPDATE r d (4 * run 16 (\j. vbyte v j = 0))" "z" "c2" "nf" "vf" "q2" { assumption } { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, own, alim_def]; simp [m1, tally, m2, m3, over, p2] }
  apply write_form "Ext (Bfm 1 2 d d l 63)" "UPDATE r d (lane_first s v 0 0)" "z" "c2" "nf" "vf" "q" { assumption } { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, own, alim_def]; simp [m2, m3, last, over, p3] }
  assumption
qed

theorem first_most: !s k c v. pow2 s = k ==> k * c = 16 ==> 0 < k ==> lane_first s v 0 0 <= c
proof
  intro; have e "pow2 s = k" { assumption }
  have lanes "DIV 16 k = c" { apply arith_div "16" "k" "c" "0" { have t "c * k = k * c" { apply arith_mult_comm }; rewrite [t]; arith } { assumption } }
  unfold [lane_first_def]; rewrite [e, lanes]; apply run_most
qed

theorem first_clean: !s v i. i < lane_first s v 0 0 ==> lane_at s v i 0 = 0
proof
  intro; unfold_at h1 [lane_first_def]; unfold [lane_at_def]
  note go run_each "DIV 16 (pow2 s)" "\i. vlane (pow2 s) v i = 0" "i"
  apply go; assumption
qed

theorem run_end: !n (P:num -> bool). run n P < n ==> ~P (run n P)
proof
  apply num_induct
  { intro; arith }
  { intro; cases "(P:num -> bool) 0"
    { have yes "P 0 = T" { simp }
      have form "run (SUC n) P = run n (\i. P (i + 1)) + 1" { rewrite [run_def, yes, select_yes]; arith }
      unfold_at h2 [form]
      note past h1 "\i. P (i + 1)"
      have go "~P (run n (\i. P (i + 1)) + 1)" { apply past; arith }
      have t "~P (run (SUC n) P)" { rewrite [form]; assumption }; absurd }
    { have no "P 0 = F" { simp }
      have form "run (SUC n) P = 0" { rewrite [run_def, no, select_no] }
      have t "~P (run (SUC n) P)" { rewrite [form]; assumption }; absurd } }
qed

theorem first_found: !s k c v. pow2 s = k ==> k * c = 16 ==> 0 < k ==> lane_first s v 0 0 < c ==> ~(lane_at s v (lane_first s v 0 0) 0 = 0)
proof
  intro1; intro1; intro1; intro1; take "h1"; take "h2"; take "h3"; take "h4"
  have e "pow2 s = k" { assumption }
  have lanes "DIV 16 k = c" { apply arith_div "16" "k" "c" "0" { have t "c * k = k * c" { apply arith_mult_comm }; rewrite [t]; arith } { assumption } }
  unfold_at h4 [lane_first_def, e, lanes]; unfold [lane_at_def, lane_first_def]; rewrite [e, lanes]
  note go run_end "c" "\i. vlane k v i = 0"
  apply go; assumption
qed

theorem load_shift: !n (g:num -> num) (h:num -> num) a b. (!j. j < n ==> g (a + j) = h (b + j)) ==> load n g a = load n h b
proof
  apply num_induct { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have first "g a = (h:num -> num) b"
    { have more "g (a + 0) = (h:num -> num) (b + 0)" { apply h2; arith }
      unfold_at more [add_zero]; assumption }
    have rest "load n g (a + 1) = load n h (b + 1)"
    { apply h1; intro
      have more "g (a + SUC j) = (h:num -> num) (b + SUC j)" { apply h2; arith }
      have l "a + SUC j = a + 1 + j" { arith }
      have r "b + SUC j = b + 1 + j" { arith }
      unfold_at more [l, r]; assumption }
    rewrite [first, rest] }
qed

theorem load_moved: !base h i j source len (g:num -> num) from at k n d.
  ordinary source len g ==> from + n <= len ==> i + d = j ==> from + d = at ==> d + k <= n ==>
  load k (store n h (base + i) (load n g (source + from))) (base + j) = load k g (source + at)
proof
  intro; apply load_shift; intro
  have l "base + j + j' = base + i + (d + j')" { arith }
  have r "source + at + j' = source + from + (d + j')" { arith }
  have inside "d + j' < n" { arith }
  have wrote "store n h (base + i) (load n g (source + from)) (base + i + (d + j')) = MOD (DIV (load n g (source + from)) (octet_limit (d + j'))) 256" { apply store_byte; assumption }
  have read "MOD (DIV (load n g (source + from)) (octet_limit (d + j'))) 256 = g (source + from + (d + j'))"
  { apply load_digit { assumption }
    { intro; have e "source + from + i' = source + (from + i')" { arith }
      rewrite [e]; apply typed_at "source" "len" { assumption } { arith } } }
  rewrite [l, r, wrote, read]
qed

define smooth (f:num -> num -> num) = (!x y. x < 2 /\ y < 2 ==> f x y < 2) /\ f 0 0 = 0 /\ (!x y. f x y = f y x);

theorem smooth_and: smooth and_bit
proof
  unfold [smooth_def]; split
  { intro; have c "x = 0 \/ x = 1" { arith }; have d "y = 0 \/ y = 1" { arith }; cases c >> { cases d >> simp [and_bit_def] } }
  { split { simp [and_bit_def] } { intro; unfold [and_bit_def]; apply arith_mult_comm } }
qed

theorem smooth_or: smooth or_bit
proof
  unfold [smooth_def]; split
  { intro; have c "x = 0 \/ x = 1" { arith }; have d "y = 0 \/ y = 1" { arith }; cases c >> { cases d >> { simp [or_bit_def]; diffs; arith } } }
  { split { simp [or_bit_def] } { intro; unfold [or_bit_def]; have s "x + y = y + x" { arith }; have t "x * y = y * x" { apply arith_mult_comm }; rewrite [s, t] } }
qed

theorem smooth_xor: smooth xor_bit
proof
  unfold [smooth_def]; split
  { intro; have c "x = 0 \/ x = 1" { arith }; have d "y = 0 \/ y = 1" { arith }; cases c >> { cases d >> simp [xor_bit_def] } }
  { split { simp [xor_bit_def] } { intro; unfold [xor_bit_def]; have s "x + y = y + x" { arith }; rewrite [s] } }
qed

theorem bitw_part: !f a b k m. smooth f ==> k + (8 + m) = 64 ==>
  MOD (DIV (bitw f 64 a b) (pow2 k)) 256 = bitw f 64 (MOD (DIV a (pow2 k)) 256) (MOD (DIV b (pow2 k)) 256)
proof
  intro; unfold_at h1 [smooth_def]
  have fits "!x y. x < 2 /\ y < 2 ==> f x y < 2" { assumption }
  have none "f 0 0 = 0" { assumption }
  have turn "!x y. f x y = f y x" { assumption }
  have total "k + (8 + m) = 64" { assumption }
  have rest "8 + 56 = 64" { arith }
  note one bitw_split "f" "k" "8 + m" "a" "b"; unfold_at one [total]
  note two bitw_split "f" "8" "m" "DIV a (pow2 k)" "DIV b (pow2 k)"; unfold_at two [pow2_8]
  have z1 "!x. DIV (MOD x 256) 256 = 0" { intro; arith }
  have z2 "bitw f 56 0 0 = 0" { apply bitw_none; assumption }
  note three bitw_split "f" "8" "56" "MOD (DIV a (pow2 k)) 256" "MOD (DIV b (pow2 k)) 256"; unfold_at three [pow2_8, rest, z1, z2]
  note wide bitw_width "f"
  have low "bitw f k a b < pow2 k" { apply wide; assumption }
  have byte "bitw f 8 (DIV a (pow2 k)) (DIV b (pow2 k)) < 256" { have w "bitw f 8 (DIV a (pow2 k)) (DIV b (pow2 k)) < pow2 8" { apply wide; assumption }; unfold_at w [pow2_8]; assumption }
  note order arith_mult_comm "bitw f (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))" "pow2 k"
  have high "DIV (bitw f 64 a b) (pow2 k) = bitw f (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))"
  { apply arith_div "bitw f 64 a b" "pow2 k" "bitw f (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))" "bitw f k a b" >> arith }
  have left "MOD (bitw f (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))) 256 = bitw f 8 (DIV a (pow2 k)) (DIV b (pow2 k))"
  { apply arith_mod "bitw f (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))" "256" "bitw f m (DIV (DIV a (pow2 k)) 256) (DIV (DIV b (pow2 k)) 256)" "bitw f 8 (DIV a (pow2 k)) (DIV b (pow2 k))" >> arith }
  note swap bitw_comm "f"
  have back "!x y. bitw f 8 x y = bitw f 8 y x" { intro; apply swap; assumption }
  have cut "!x y. bitw f 8 (MOD x 256) y = bitw f 8 x y" { intro; note g bitw_low "f" "8" "x" "y"; unfold_at g [pow2_8]; assumption }
  note c1 cut "DIV a (pow2 k)" "MOD (DIV b (pow2 k)) 256"
  note c2 back "DIV a (pow2 k)" "MOD (DIV b (pow2 k)) 256"
  note c3 cut "DIV b (pow2 k)" "DIV a (pow2 k)"
  note c4 back "DIV b (pow2 k)" "DIV a (pow2 k)"
  rewrite [high, left]; arith
qed

theorem bits_byte: !f a b t. smooth f ==> t < 8 ==>
  MOD (DIV (bitw f 64 a b) (octet_limit t)) 256 = bitw f 64 (MOD (DIV a (octet_limit t)) 256) (MOD (DIV b (octet_limit t)) 256)
proof
  intro; rewrite [octet_pow]; apply bitw_part "f" "a" "b" "8 * t" "DIFF 56 (8 * t)" { assumption } { diffs; arith }
qed

theorem bits_two: !f k c a b j. smooth f ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> j < 16 ==>
  vbyte (lane_two k (bitw f 64) a b) j = bitw f 64 (vbyte a j) (vbyte b j)
proof
  intro
  have some "0 < k" { cases h2 >> arith }
  have most "k <= 8" { cases h2 >> arith }
  have d "j = k * DIV j k + MOD j k /\ MOD j k < k" { apply div_mod; assumption }
  have room "k * DIV j k + k <= 16" { apply lane_room "k" "c" >> assumption }
  have back "k * DIV j k + MOD j k = j" { arith }
  unfold [lane_two_def]
  have go "vbyte (vput k (\i. bitw f 64 (vlane k a i) (vlane k b i))) (k * DIV j k + MOD j k) = MOD (DIV (bitw f 64 (vlane k a (DIV j k)) (vlane k b (DIV j k))) (octet_limit (MOD j k))) 256"
  { apply vput_byte "k" "\i. bitw f 64 (vlane k a i) (vlane k b i)" "DIV j k" "MOD j k" { assumption } { cases d; assumption } }
  have x "vbyte a (k * DIV j k + MOD j k) = MOD (DIV (vlane k a (DIV j k)) (octet_limit (MOD j k))) 256" { apply lane_byte; cases d; assumption }
  have y "vbyte b (k * DIV j k + MOD j k) = MOD (DIV (vlane k b (DIV j k)) (octet_limit (MOD j k))) 256" { apply lane_byte; cases d; assumption }
  have part "MOD (DIV (bitw f 64 (vlane k a (DIV j k)) (vlane k b (DIV j k))) (octet_limit (MOD j k))) 256 = bitw f 64 (MOD (DIV (vlane k a (DIV j k)) (octet_limit (MOD j k))) 256) (MOD (DIV (vlane k b (DIV j k)) (octet_limit (MOD j k))) 256)" { apply bits_byte { assumption } { arith } }
  unfold_at go [part, back]; unfold_at x [back]; unfold_at y [back]
  rewrite [h5, h6, h7]
qed

theorem quarter_part: !(g:num -> num) j t. t < 4 ==> MOD (DIV (vw4 g j) (pow2 (8 * t))) 256 = MOD (g (4 * j + t)) 256
proof
  intro; have c "t = 0 \/ t = 1 \/ t = 2 \/ t = 3" { arith }
  unfold [vw4_def]
  cases c >> { rewrite [h2]; simp [pow2_num]; arith }
qed

theorem word_bits: !f (g:num -> num) h i. smooth f ==> vb4 (bitw f 64 (vw4 g (DIV i 4)) (vw4 h (DIV i 4))) i = bitw f 64 (MOD (g i) 256) (MOD (h i) 256)
proof
  intro
  have small "MOD i 4 < 4" { arith }
  have back "4 * DIV i 4 + MOD i 4 = i" { arith }
  have part "MOD (DIV (bitw f 64 (vw4 g (DIV i 4)) (vw4 h (DIV i 4))) (pow2 (8 * MOD i 4))) 256 = bitw f 64 (MOD (DIV (vw4 g (DIV i 4)) (pow2 (8 * MOD i 4))) 256) (MOD (DIV (vw4 h (DIV i 4)) (pow2 (8 * MOD i 4))) 256)" { apply bitw_part "f" "vw4 g (DIV i 4)" "vw4 h (DIV i 4)" "8 * MOD i 4" "DIFF 56 (8 * MOD i 4)" { assumption } { diffs; arith } }
  have x "MOD (DIV (vw4 g (DIV i 4)) (pow2 (8 * MOD i 4))) 256 = MOD (g (4 * DIV i 4 + MOD i 4)) 256" { apply quarter_part; assumption }
  have y "MOD (DIV (vw4 h (DIV i 4)) (pow2 (8 * MOD i 4))) 256 = MOD (h (4 * DIV i 4 + MOD i 4)) 256" { apply quarter_part; assumption }
  unfold [vb4_def]; rewrite [part, x, y, back]
qed

theorem logic_set: !f k c (r:num -> num) d n m a b. smooth f ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==>
  vget r n = vall a ==> vget r m = vall b ==>
  setv r d (\i. vb4 (bitw f 64 (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i) = setv r d (vall (lane_two k (bitw f 64) a b))
proof
  intro; apply setv_same; intro
  have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
  have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
  have s "!v. MOD (vbyte v i) 256 = vbyte v i" { intro; unfold [vbyte_def]; arith }
  have go "vbyte (lane_two k (bitw f 64) a b) i = bitw f 64 (vbyte a i) (vbyte b i)" { apply bits_two "f" "k" "c" >> assumption }
  have w "vb4 (bitw f 64 (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i = bitw f 64 (MOD (lanes r n i) 256) (MOD (lanes r m i) 256)" { apply word_bits; assumption }
  have yes "(i < 16) = T" { simp }
  unfold [vall_def]; rewrite [w, x, y, s, yes, select_yes, go]
qed

theorem bitw_same: !f k m a b. smooth f ==> pow2 (8 * k) = m ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> a < m ==> b < m ==> MOD (bitw f 64 a b) m = bitw f 64 a b
proof
  intro; unfold_at h1 [smooth_def]; have e "pow2 (8 * k) = m" { assumption }
  note g bitw_below "f"
  have small "bitw f 64 a b < pow2 (8 * k)" { apply g; rewrite [e]; conjs >> assumption }
  unfold_at small [e]; apply table_small; assumption
qed

theorem at_bits: !f s k m a b i. smooth f ==> pow2 s = k ==> pow2 (8 * k) = m ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==>
  lane_at s (lane_two (pow2 s) (bitw f 64) a b) i 0 = bitw f 64 (lane_at s a i 0) (lane_at s b i 0)
proof
  intro; have e "pow2 s = k" { assumption }; have top "pow2 (8 * k) = m" { assumption }
  have go "lane_at s (lane_two (pow2 s) (bitw f 64) a b) i 0 = MOD (bitw f 64 (lane_at s a i 0) (lane_at s b i 0)) m" { apply at_two "s" "k" "m" >> assumption }
  have x "lane_at s a i 0 < m" { apply lane_limit; rewrite [e, top] }
  have y "lane_at s b i 0 < m" { apply lane_limit; rewrite [e, top] }
  have cut "MOD (bitw f 64 (lane_at s a i 0) (lane_at s b i 0)) m = bitw f 64 (lane_at s a i 0) (lane_at s b i 0)" { apply bitw_same "f" "k" >> assumption }
  rewrite [go, cut]
qed

theorem masked_two: !(g:num -> num -> num) s t a b. t = DIFF (pow2 (8 * pow2 s)) 1 ==>
  (g 0 0 = 0 \/ g 0 0 = t) ==> (g 0 t = 0 \/ g 0 t = t) ==> (g t 0 = 0 \/ g t 0 = t) ==> (g t t = 0 \/ g t t = t) ==>
  masked s a ==> masked s b ==> masked s (lane_two (pow2 s) g a b)
proof
  intro; have e "DIFF (pow2 (8 * pow2 s)) 1 = t" { rewrite [h1] }
  unfold_at h6 [masked_def, e]; unfold_at h7 [masked_def, e]; unfold [masked_def, lane_two_def]; rewrite [e]; intro
  have at "vlane (pow2 s) (vput (pow2 s) (\i. g (vlane (pow2 s) a i) (vlane (pow2 s) b i))) i = MOD (g (vlane (pow2 s) a i) (vlane (pow2 s) b i)) (pow2 (8 * pow2 s))" { apply vlane_vput "pow2 s" "\i. g (vlane (pow2 s) a i) (vlane (pow2 s) b i)" "i"; assumption }
  have x "vlane (pow2 s) a i = 0 \/ vlane (pow2 s) a i = t" { apply h6; assumption }
  have y "vlane (pow2 s) b i = 0 \/ vlane (pow2 s) b i = t" { apply h7; assumption }
  have some "0 < pow2 (8 * pow2 s)" { apply pow2_pos }
  have z1 "MOD 0 (pow2 (8 * pow2 s)) = 0" { apply table_small; assumption }
  have z2 "MOD t (pow2 (8 * pow2 s)) = t" { apply table_small; rewrite [h1]; diffs; arith }
  have cut "!v. (v = 0 \/ v = t) ==> (MOD v (pow2 (8 * pow2 s)) = 0 \/ MOD v (pow2 (8 * pow2 s)) = t)" { intro; cases h9 { left; rewrite [h9]; assumption } { right; rewrite [h9]; assumption } }
  rewrite [at]; apply cut; cases x >> { cases y >> { rewrite [h9, h10]; assumption } }
qed

theorem full_and: !s t. s < 4 ==> t = DIFF (pow2 (8 * pow2 s)) 1 ==> BAND 0 0 = 0 /\ BAND 0 t = 0 /\ BAND t 0 = 0 /\ BAND t t = t
proof
  intro; have c "s = 0 \/ s = 1 \/ s = 2 \/ s = 3" { arith }
  rewrite [h2]; cases c >> { rewrite [h3]; simp [pow2_num, BAND_def, bitw_num, and_bit_def] }
qed

theorem full_or: !s t. s < 4 ==> t = DIFF (pow2 (8 * pow2 s)) 1 ==> BOR 0 0 = 0 /\ BOR 0 t = t /\ BOR t 0 = t /\ BOR t t = t
proof
  intro; have c "s = 0 \/ s = 1 \/ s = 2 \/ s = 3" { arith }
  rewrite [h2]; cases c >> { rewrite [h3]; simp [pow2_num, BOR_def, bitw_num, or_bit_def] }
qed

theorem full_xor: !s t. s < 4 ==> t = DIFF (pow2 (8 * pow2 s)) 1 ==> BXOR 0 0 = 0 /\ BXOR 0 t = t /\ BXOR t 0 = t /\ BXOR t t = 0
proof
  intro; have c "s = 0 \/ s = 1 \/ s = 2 \/ s = 3" { arith }
  rewrite [h2]; cases c >> { rewrite [h3]; simp [pow2_num, BXOR_def, bitw_num, xor_bit_def] }
qed

theorem BAND_whole: BAND = bitw and_bit 64
proof apply ext_eq; intro; apply ext_eq; intro; rewrite [BAND_def] qed

theorem masked_and: !s a b c. s < 4 ==> masked s a ==> masked s b ==> masked s (lane_and s a b c)
proof
  intro; unfold [lane_and_def]
  have all "BAND 0 0 = 0 /\ BAND 0 (DIFF (pow2 (8 * pow2 s)) 1) = 0 /\ BAND (DIFF (pow2 (8 * pow2 s)) 1) 0 = 0 /\ BAND (DIFF (pow2 (8 * pow2 s)) 1) (DIFF (pow2 (8 * pow2 s)) 1) = DIFF (pow2 (8 * pow2 s)) 1" { apply full_and "s" { assumption } { rewrite [reflexive] } }
  apply masked_two "BAND" "s" "DIFF (pow2 (8 * pow2 s)) 1" { rewrite [reflexive] } { left; rewrite [all] } { { left; rewrite [all] } | { right; rewrite [all] } } { { left; rewrite [all] } | { right; rewrite [all] } } { { left; rewrite [all] } | { right; rewrite [all] } } { assumption } { assumption }
qed

theorem at_and: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==>
  lane_at s (lane_and s a b 0) i 0 = BAND (lane_at s a i 0) (lane_at s b i 0)
proof intro; unfold [lane_and_def]; rewrite [BAND_whole]; apply at_bits "and_bit" "s" "k" "m" { apply smooth_and } { assumption } { assumption } { assumption } { assumption } qed

theorem step_and: !s k c d n m a b q f R W r z c2 p h nf vf P.
  f p = Vector (Vand d n m) ==> WADD p 4 = q ==> pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_and s a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 s = k" { assumption }
  have same "setv r d (\i. vb4 (bitw and_bit 64 (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i) = setv r d (vall (lane_two k (bitw and_bit 64) a b))" { apply logic_set "and_bit" "k" "c" { apply smooth_and } { assumption } { assumption } { assumption } { assumption } }
  have value "lane_and s a b 0 = lane_two k (bitw and_bit 64) a b" { unfold [lane_and_def]; rewrite [size, BAND_whole] }
  apply enter "Vector (Vand d n m)" { assumption }
  rewrite [go_def, vgo_def, pc, BAND_whole, same]; unfold_at h8 [value]; assumption
qed

theorem BOR_whole: BOR = bitw or_bit 64
proof apply ext_eq; intro; apply ext_eq; intro; rewrite [BOR_def] qed

theorem masked_or: !s a b c. s < 4 ==> masked s a ==> masked s b ==> masked s (lane_or s a b c)
proof
  intro; unfold [lane_or_def]
  have all "BOR 0 0 = 0 /\ BOR 0 (DIFF (pow2 (8 * pow2 s)) 1) = DIFF (pow2 (8 * pow2 s)) 1 /\ BOR (DIFF (pow2 (8 * pow2 s)) 1) 0 = DIFF (pow2 (8 * pow2 s)) 1 /\ BOR (DIFF (pow2 (8 * pow2 s)) 1) (DIFF (pow2 (8 * pow2 s)) 1) = DIFF (pow2 (8 * pow2 s)) 1" { apply full_or "s" { assumption } { rewrite [reflexive] } }
  apply masked_two "BOR" "s" "DIFF (pow2 (8 * pow2 s)) 1" { rewrite [reflexive] } { left; rewrite [all] } { { left; rewrite [all] } | { right; rewrite [all] } } { { left; rewrite [all] } | { right; rewrite [all] } } { { left; rewrite [all] } | { right; rewrite [all] } } { assumption } { assumption }
qed

theorem at_or: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==>
  lane_at s (lane_or s a b 0) i 0 = BOR (lane_at s a i 0) (lane_at s b i 0)
proof intro; unfold [lane_or_def]; rewrite [BOR_whole]; apply at_bits "or_bit" "s" "k" "m" { apply smooth_or } { assumption } { assumption } { assumption } { assumption } qed

theorem BXOR_whole: BXOR = bitw xor_bit 64
proof apply ext_eq; intro; apply ext_eq; intro; rewrite [BXOR_def] qed

theorem masked_xor: !s a b c. s < 4 ==> masked s a ==> masked s b ==> masked s (lane_xor s a b c)
proof
  intro; unfold [lane_xor_def]
  have all "BXOR 0 0 = 0 /\ BXOR 0 (DIFF (pow2 (8 * pow2 s)) 1) = DIFF (pow2 (8 * pow2 s)) 1 /\ BXOR (DIFF (pow2 (8 * pow2 s)) 1) 0 = DIFF (pow2 (8 * pow2 s)) 1 /\ BXOR (DIFF (pow2 (8 * pow2 s)) 1) (DIFF (pow2 (8 * pow2 s)) 1) = 0" { apply full_xor "s" { assumption } { rewrite [reflexive] } }
  apply masked_two "BXOR" "s" "DIFF (pow2 (8 * pow2 s)) 1" { rewrite [reflexive] } { left; rewrite [all] } { { left; rewrite [all] } | { right; rewrite [all] } } { { left; rewrite [all] } | { right; rewrite [all] } } { { left; rewrite [all] } | { right; rewrite [all] } } { assumption } { assumption }
qed

theorem at_xor: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==>
  lane_at s (lane_xor s a b 0) i 0 = BXOR (lane_at s a i 0) (lane_at s b i 0)
proof intro; unfold [lane_xor_def]; rewrite [BXOR_whole]; apply at_bits "xor_bit" "s" "k" "m" { apply smooth_xor } { assumption } { assumption } { assumption } { assumption } qed

theorem step_xor: !s k c d n m a b q f R W r z c2 p h nf vf P.
  f p = Vector (Veor d n m) ==> WADD p 4 = q ==> pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_xor s a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 s = k" { assumption }
  have same "setv r d (\i. vb4 (bitw xor_bit 64 (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i) = setv r d (vall (lane_two k (bitw xor_bit 64) a b))" { apply logic_set "xor_bit" "k" "c" { apply smooth_xor } { assumption } { assumption } { assumption } { assumption } }
  have value "lane_xor s a b 0 = lane_two k (bitw xor_bit 64) a b" { unfold [lane_xor_def]; rewrite [size, BXOR_whole] }
  apply enter "Vector (Veor d n m)" { assumption }
  rewrite [go_def, vgo_def, pc, BXOR_whole, same]; unfold_at h8 [value]; assumption
qed

theorem step_or: !s k c d n m a b q f R W r z c2 p h nf vf P.
  f p = Wide (Wlogic 0 2 d n m) ==> WADD p 4 = q ==> pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_or s a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 s = k" { assumption }
  have value "lane_or s a b 0 = lane_two k (bitw or_bit 64) a b" { unfold [lane_or_def]; rewrite [size, BOR_whole] }
  have same "setv r d (\i. MOD (wlogic 0 2 (MOD (lanes r d i) 256) (MOD (lanes r n i) 256) (MOD (lanes r m i) 256)) 256) = setv r d (vall (lane_or s a b 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have s "!v. MOD (vbyte v i) 256 = vbyte v i" { intro; unfold [vbyte_def]; arith }
    have go "vbyte (lane_two k (bitw or_bit 64) a b) i = bitw or_bit 64 (vbyte a i) (vbyte b i)" { apply bits_two "or_bit" "k" "c" { apply smooth_or } { assumption } { assumption } { assumption } }
    have cut "MOD (bitw or_bit 64 (vbyte a i) (vbyte b i)) 256 = bitw or_bit 64 (vbyte a i) (vbyte b i)" { apply bitw_same "or_bit" "1" { apply smooth_or } { simp [pow2_num] } { arith } { apply vbyte_small } { apply vbyte_small } }
    have yes "(i < 16) = T" { simp }
    have form "!w u v. wlogic 0 2 w u v = BOR u v" { intro; simp [wlogic_def] }
    unfold [vall_def]; rewrite [value, x, y, s, form, yes, select_yes, go, BOR_whole, cut] }
  apply enter "Wide (Wlogic 0 2 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, pc, same]; assumption
qed

theorem masked_above: !s a b c. masked s (lane_above s a b c)
proof
  intro; unfold [masked_def, lane_above_def, lane_two_def]; intro
  have go "vlane (pow2 s) (vput (pow2 s) (\i. if vlane (pow2 s) b i < vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0)) i = MOD (if vlane (pow2 s) b i < vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0) (pow2 (8 * pow2 s))" { apply vlane_vput "pow2 s" "\i. if vlane (pow2 s) b i < vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0" "i"; assumption }
  have cut "MOD (if vlane (pow2 s) b i < vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0) (pow2 (8 * pow2 s)) = (if vlane (pow2 s) b i < vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0)" { apply all_ones "s" "pow2 s" >> rewrite [reflexive] }
  rewrite [go]; rewrite [cut]; cases "vlane (pow2 s) b i < vlane (pow2 s) a i" { simp [h2] } { simp [h2] }
qed

theorem masked_least: !s a b c. masked s (lane_least s a b c)
proof
  intro; unfold [masked_def, lane_least_def, lane_two_def]; intro
  have go "vlane (pow2 s) (vput (pow2 s) (\i. if vlane (pow2 s) b i <= vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0)) i = MOD (if vlane (pow2 s) b i <= vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0) (pow2 (8 * pow2 s))" { apply vlane_vput "pow2 s" "\i. if vlane (pow2 s) b i <= vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0" "i"; assumption }
  have cut "MOD (if vlane (pow2 s) b i <= vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0) (pow2 (8 * pow2 s)) = (if vlane (pow2 s) b i <= vlane (pow2 s) a i then DIFF (pow2 (8 * pow2 s)) 1 else 0)" { apply all_ones "s" "pow2 s" >> rewrite [reflexive] }
  rewrite [go]; rewrite [cut]; cases "vlane (pow2 s) b i <= vlane (pow2 s) a i" { simp [h2] } { simp [h2] }
qed

theorem bits_none: !s k c v. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> masked s v ==> lane_bits s v 0 0 = 0 ==> lane_first s v 0 0 = c
proof
  intro
  have some "0 < k" { cases h2 >> arith }
  have group "run 16 (\j. vbyte v j = 0) = k * lane_first s v 0 0" { apply flags_run "s" "k" "c" "v" >> assumption }
  have most "lane_first s v 0 0 <= c" { apply first_most "s" "k" >> assumption }
  unfold_at h5 [lane_bits_def]
  cases "lane_first s v 0 0 = c" { assumption }
  { have less "lane_first s v 0 0 + 1 <= c" { arith }
    have mono "k * (lane_first s v 0 0 + 1) <= k * c" { apply arith_le_mul; assumption }
    have o "k * 1 = k" { arith }
    unfold_at mono [arith_mult_add, o]
    note hit nibs_some "16" "\j. vbyte v j = 0"
    have found "?y. nibs 16 (\j. vbyte v j = 0) = pow2 (4 * run 16 (\j. vbyte v j = 0)) * (1 + 2 * y)" { apply hit; arith }
    cases found
    have pos "0 < pow2 (4 * run 16 (\j. vbyte v j = 0))" { apply pow2_pos }
    have big "pow2 (4 * run 16 (\j. vbyte v j = 0)) * 1 <= pow2 (4 * run 16 (\j. vbyte v j = 0)) * (1 + 2 * y)" { apply arith_le_mul; arith }
    arith }
qed

theorem bits_some: !s k c v. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==> masked s v ==> 0 < lane_bits s v 0 0 ==> lane_first s v 0 0 < c
proof
  intro
  have some "0 < k" { cases h2 >> arith }
  have group "run 16 (\j. vbyte v j = 0) = k * lane_first s v 0 0" { apply flags_run "s" "k" "c" "v" >> assumption }
  have most "lane_first s v 0 0 <= c" { apply first_most "s" "k" >> assumption }
  unfold_at h5 [lane_bits_def]
  cases "lane_first s v 0 0 = c"
  { have all "run 16 (\j. vbyte v j = 0) = 16" { rewrite [group, h6]; assumption }
    have none "nibs 16 (\j. vbyte v j = 0) = 0" { apply nibs_none; assumption }
    arith }
  { arith }
qed

theorem at_choice: !P n. (if P then n else 0) = (if P then 1 else 0) * n
proof intro; cases "P:bool" >> { simp [h1]; arith | simp [h1] } qed

theorem join_byte: !s a b c i. i < 16 ==> vbyte (lane_join s a b c) i = (if i < 8 then vbyte a i else vbyte b (DIFF i 8))
proof
  intro; unfold [lane_join_def]
  have go "vbyte (vnum (\i. if i < 8 then vbyte a i else vbyte b (DIFF i 8))) i = MOD (if i < 8 then vbyte a i else vbyte b (DIFF i 8)) 256" { note g vnum_byte "\i. if i < 8 then vbyte a i else vbyte b (DIFF i 8)" "i"; apply g; assumption }
  have x "vbyte a i < 256" { apply vbyte_small }
  have y "vbyte b (DIFF i 8) < 256" { apply vbyte_small }
  rewrite [go]; cases "i < 8" { simp [h2]; apply table_small; assumption } { simp [h2]; apply table_small; assumption }
qed

theorem dput_byte: !v i. dput v i = (if i < 8 then vbyte v i else 0)
proof intro; unfold [dput_def, vbyte_def]; rewrite [octet_pow] qed

theorem setv_twice: !(r:num -> num) d f g. setv (setv r d f) d g = setv r d g
proof
  intro; apply ext_eq; intro
  have split "(x < 64 + 16 * d \/ 64 + 16 * d + 16 <= x) \/ (64 + 16 * d <= x /\ x < 64 + 16 * d + 16)" { arith }
  cases split
  { have a "setv (setv r d f) d g x = setv r d f x" { apply setv_other; left; assumption }
    have b "setv r d f x = r x" { apply setv_other; left; assumption }
    have c "setv r d g x = r x" { apply setv_other; left; assumption }
    rewrite [a, b, c] }
  { have a "setv (setv r d f) d g x = setv r d f x" { apply setv_other; right; assumption }
    have b "setv r d f x = r x" { apply setv_other; right; assumption }
    have c "setv r d g x = r x" { apply setv_other; right; assumption }
    rewrite [a, b, c] }
  { have most "DIFF x (64 + 16 * d) < 16" { diffs; arith }
    have at "64 + 16 * d + DIFF x (64 + 16 * d) = x" { diffs; arith }
    note a setv_lane "setv r d f" "d" "g" "DIFF x (64 + 16 * d)"
    note b setv_lane "r" "d" "g" "DIFF x (64 + 16 * d)"
    unfold_at a [lanes_def, slice_def, at]; unfold_at b [lanes_def, slice_def, at]
    have aa "setv (setv r d f) d g x = g (DIFF x (64 + 16 * d))" { assumption }
    have bb "setv r d g x = g (DIFF x (64 + 16 * d))" { assumption }
    rewrite [aa, bb] }
qed

theorem pick_yes: !P (x:num) y. P ==> (if P then x else y) = x
proof intro; simp [h1] qed

theorem pick_no: !P (x:num) y. ~P ==> (if P then x else y) = y
proof intro; simp [h1] qed

theorem join_low: !s t k a b d. pow2 s = k ==> d * k + k <= 8 ==> lane_at s (lane_join t a b 0) d 0 = lane_at s a d 0
proof
  intro; have e "pow2 s = k" { assumption }
  have turn "k * d = d * k" { apply arith_mult_comm }
  unfold [lane_at_def, vlane_def]; rewrite [e]; apply load_shift; intro
  have go "vbyte (lane_join t a b 0) (k * d + j) = (if k * d + j < 8 then vbyte a (k * d + j) else vbyte b (DIFF (k * d + j) 8))" { apply join_byte; rewrite [turn]; arith }
  have way "(if k * d + j < 8 then vbyte a (k * d + j) else vbyte b (DIFF (k * d + j) 8)) = vbyte a (k * d + j)" { apply pick_yes; rewrite [turn]; arith }
  rewrite [go, way]
qed

theorem join_first: !s k m a b. pow2 s = k ==> pow2 (8 * k) = m ==> k <= 8 ==> a < m ==>
  lane_at s (lane_join 3 a b 0) 0 0 = a
proof
  intro
  have pick "lane_at s (lane_join 3 a b 0) 0 0 = lane_at s a 0 0" { apply join_low "s" "3" "k" { assumption } { arith } }
  have e "pow2 s = k" { assumption }
  have limit "pow2 (8 * k) = m" { assumption }
  have zero "k * 0 = 0" { arith }
  have same "load k (vbyte a) 0 = load k (\j. MOD (DIV a (octet_limit (DIFF j 0))) 256) 0"
  { apply load_same; intro; have eq "DIFF j 0 = j" { diffs; arith }; unfold [vbyte_def]; rewrite [eq] }
  rewrite [pick]; unfold [lane_at_def, vlane_def]; rewrite [e, zero, same, digits_all]; rewrite [octet_pow, limit]
  apply arith_mod "a" "m" "0" "a" >> arith
qed

theorem join_high: !s t k a b d e. pow2 s = k ==> d * k = e * k + 8 ==> e * k + k <= 8 ==> lane_at s (lane_join t a b 0) d 0 = lane_at s b e 0
proof
  intro; have w "pow2 s = k" { assumption }
  have t1 "k * d = d * k" { apply arith_mult_comm }
  have t2 "k * e = e * k" { apply arith_mult_comm }
  unfold [lane_at_def, vlane_def]; rewrite [w]; apply load_shift; intro
  have go "vbyte (lane_join t a b 0) (k * d + j) = (if k * d + j < 8 then vbyte a (k * d + j) else vbyte b (DIFF (k * d + j) 8))" { apply join_byte; rewrite [t1]; arith }
  have way "(if k * d + j < 8 then vbyte a (k * d + j) else vbyte b (DIFF (k * d + j) 8)) = vbyte b (DIFF (k * d + j) 8)" { apply pick_no; rewrite [t1]; arith }
  have back "DIFF (k * d + j) 8 = k * e + j" { rewrite [t1, t2]; diffs; arith }
  rewrite [go]; rewrite [way]; rewrite [back]
qed

theorem half_low: !x y j. x < 4294967296 ==> j < 4 ==> vbyte (x + y * 4294967296) j = vbyte x j
proof
  intro; have c "j = 0 \/ j = 1 \/ j = 2 \/ j = 3" { arith }
  unfold [vbyte_def]; cases c >> { rewrite [h3, octet_pow]; simp [pow2_num]; arith }
qed

theorem half_high: !x y j. x < 4294967296 ==> vbyte (x + y * 4294967296) (4 + j) = vbyte y j
proof
  intro; unfold [vbyte_def]; rewrite [octet_pow]
  have s "8 * (4 + j) = 32 + 8 * j" { arith }
  have pos "0 < pow2 (8 * j)" { apply pow2_pos }
  have w "pow2 32 = 4294967296" { simp [pow2_num] }
  have part "DIV (DIV (x + y * 4294967296) 4294967296) (pow2 (8 * j)) = DIV (x + y * 4294967296) (4294967296 * pow2 (8 * j))" { apply table_divide { arith } { assumption } }
  have in "DIV (x + y * 4294967296) 4294967296 = y" { apply arith_div "x + y * 4294967296" "4294967296" "y" "x" >> arith }
  unfold_at part [in]
  rewrite [s, table_power, w, h2]
qed

theorem word_low: !s k x y d. pow2 s = k ==> x < 4294967296 ==> d * k + k <= 4 ==> lane_at s (x + y * 4294967296) d 0 = lane_at s x d 0
proof
  intro; have e "pow2 s = k" { assumption }
  have turn "k * d = d * k" { apply arith_mult_comm }
  unfold [lane_at_def, vlane_def]; rewrite [e]; apply load_shift; intro; apply half_low { assumption } { rewrite [turn]; arith }
qed

theorem word_high: !s k x y d e. pow2 s = k ==> x < 4294967296 ==> d * k = e * k + 4 ==> lane_at s (x + y * 4294967296) d 0 = lane_at s y e 0
proof
  intro; have w "pow2 s = k" { assumption }
  have t1 "k * d = d * k" { apply arith_mult_comm }
  have t2 "k * e = e * k" { apply arith_mult_comm }
  unfold [lane_at_def, vlane_def]; rewrite [w]; apply load_shift; intro
  have at "k * d + j = 4 + (k * e + j)" { rewrite [t1, t2]; arith }
  rewrite [at]; apply half_high; assumption
qed

theorem lane_part: !base len h i j k d s n.
  ordinary base len h ==> i + n <= len ==> pow2 s = k ==> i + d * k = j ==> d * k + k <= n ==>
  lane_at s (load n h (base + i)) d 0 = load k h (base + j)
proof
  intro; have e "pow2 s = k" { assumption }
  have turn "k * d = d * k" { apply arith_mult_comm }
  unfold [lane_at_def, vlane_def]; rewrite [e]; apply load_shift; intro; unfold [vbyte_def]; rewrite [turn]
  have go "MOD (DIV (load n h (base + i)) (octet_limit (d * k + j'))) 256 = h (base + i + (d * k + j'))"
  { apply load_digit { arith } { intro; have at "base + i + i' = base + (i + i')" { arith }; rewrite [at]; apply typed_at "base" "len" { assumption } { arith } } }
  have at "base + i + (d * k + j') = base + j + j'" { arith }
  rewrite [go, at]
qed

theorem byte_part: !base len h i j d n.
  ordinary base len h ==> i + n <= len ==> i + d = j ==> d < n ==> lane_at 0 (load n h (base + i)) d 0 = h (base + j)
proof
  intro
  have go "lane_at 0 (load n h (base + i)) d 0 = load 1 h (base + j)" { apply lane_part "base" "len" "h" "i" "j" "1" { assumption } { assumption } { simp [pow2_num] } { arith } { arith } }
  rewrite [go, load_one]
qed

theorem ones_byte: !k t. k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> t < k ==> MOD (DIV (DIFF (pow2 (8 * k)) 1) (octet_limit t)) 256 = 255
proof
  intro; rewrite [octet_pow]
  cases h1
  { have c "t = 0" { arith }; rewrite [h1, c]; simp [pow2_num] }
  { have c "t = 0 \/ t = 1" { arith }; cases c >> { rewrite [h1, h3]; simp [pow2_num]; arith } }
  { have c "t = 0 \/ t = 1 \/ t = 2 \/ t = 3" { arith }; cases c >> { rewrite [h1, h3]; simp [pow2_num]; arith } }
  { have c "t = 0 \/ t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7" { arith }; cases c >> { rewrite [h1, h3]; simp [pow2_num]; arith } }
qed

theorem pick_on: !x y. x < 256 ==> MOD (wlogic 1 1 255 x y) 256 = x
proof
  intro
  have form "wlogic 1 1 255 x y = BOR (BAND 255 x) (BAND (DIFF 255 255) y)" { simp [wlogic_def] }
  have a "BAND 255 x = x" { note c band_comm "255" "x"; note l band_255 "x"; have m "MOD x 256 = x" { arith }; rewrite [c, l, m] }
  have n "BAND 0 y = 0" { note f band_facts "0" "y"; arith }
  have z "DIFF 255 255 = 0" { arith }
  have o "BOR x 0 = x" { note c bor_comm "x" "0"; have l "BOR 0 x = x" { apply or_nothing; unfold [WORD_def]; arith }; rewrite [c, l] }
  rewrite [form, a, z, n, o]; arith
qed

theorem pick_off: !x y. y < 256 ==> MOD (wlogic 1 1 0 x y) 256 = y
proof
  intro
  have form "wlogic 1 1 0 x y = BOR (BAND 0 x) (BAND (DIFF 255 0) y)" { simp [wlogic_def] }
  have a "BAND 255 y = y" { note c band_comm "255" "y"; note l band_255 "y"; have m "MOD y 256 = y" { arith }; rewrite [c, l, m] }
  have n "BAND 0 x = 0" { note f band_facts "0" "x"; arith }
  have z "DIFF 255 0 = 255" { arith }
  have o "BOR 0 y = y" { apply or_nothing; unfold [WORD_def]; arith }
  rewrite [form, z, a, n, o]; arith
qed

theorem select_byte: !s m a b j. j < 16 ==> vbyte (lane_select s m a b) j = MOD (wlogic 1 1 (vbyte m j) (vbyte a j) (vbyte b j)) 256
proof
  intro; unfold [lane_select_def]
  note g vnum_byte "\j. wlogic 1 1 (vbyte m j) (vbyte a j) (vbyte b j)" "j"; apply g; assumption
qed

theorem select_on: !s k m a b i. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==> masked s m ==> 0 < lane_at s m i 0 ==>
  lane_at s (lane_select s m a b) i 0 = lane_at s a i 0
proof
  intro; have e "pow2 s = k" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  unfold_at h4 [masked_def, e]; unfold_at h5 [lane_at_def, e]
  have full "vlane k m i = DIFF (pow2 (8 * k)) 1"
  { have c "vlane k m i = 0 \/ vlane k m i = DIFF (pow2 (8 * k)) 1" { apply h4; rewrite [turn]; assumption }
    cases c { arith } { assumption } }
  unfold [lane_at_def, vlane_def]; rewrite [e]; apply load_shift; intro
  have go "vbyte (lane_select s m a b) (k * i + j) = MOD (wlogic 1 1 (vbyte m (k * i + j)) (vbyte a (k * i + j)) (vbyte b (k * i + j))) 256" { apply select_byte; rewrite [turn]; arith }
  have one "vbyte m (k * i + j) = MOD (DIV (vlane k m i) (octet_limit j)) 256" { apply lane_byte; assumption }
  have ones "MOD (DIV (DIFF (pow2 (8 * k)) 1) (octet_limit j)) 256 = 255" { apply ones_byte >> assumption }
  rewrite [go]; rewrite [one, full, ones]; apply pick_on; apply vbyte_small
qed

theorem select_off: !s k m a b i. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==> lane_at s m i 0 = 0 ==>
  lane_at s (lane_select s m a b) i 0 = lane_at s b i 0
proof
  intro; have e "pow2 s = k" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  unfold_at h4 [lane_at_def, e]
  unfold [lane_at_def, vlane_def]; rewrite [e]; apply load_shift; intro
  have go "vbyte (lane_select s m a b) (k * i + j) = MOD (wlogic 1 1 (vbyte m (k * i + j)) (vbyte a (k * i + j)) (vbyte b (k * i + j))) 256" { apply select_byte; rewrite [turn]; arith }
  have one "vbyte m (k * i + j) = MOD (DIV (vlane k m i) (octet_limit j)) 256" { apply lane_byte; assumption }
  have none "MOD (DIV 0 (octet_limit j)) 256 = 0" { rewrite [octet_pow]; have pos "0 < pow2 (8 * j)" { apply pow2_pos }; have d "DIV 0 (pow2 (8 * j)) = 0" { apply arith_div "0" "pow2 (8 * j)" "0" "0" >> arith }; rewrite [d]; arith }
  rewrite [go]; rewrite [one, h4, none]; apply pick_off; apply vbyte_small
qed

theorem step_select: !s d n y m a b q f R W r z c2 p h nf vf P.
  f p = Wide (Wlogic 1 1 d n y) ==> WADD p 4 = q ==> vget r d = vall m ==> vget r n = vall a ==> vget r y = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_select s m a b))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have same "setv r d (\i. MOD (wlogic 1 1 (MOD (lanes r d i) 256) (MOD (lanes r n i) 256) (MOD (lanes r y i) 256)) 256) = setv r d (vall (lane_select s m a b))"
  { apply setv_same; intro
    have w "lanes r d i = vbyte m i" { apply vget_byte >> assumption }
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have u "lanes r y i = vbyte b i" { apply vget_byte >> assumption }
    have s "!v. MOD (vbyte v i) 256 = vbyte v i" { intro; unfold [vbyte_def]; arith }
    have go "vbyte (lane_select s m a b) i = MOD (wlogic 1 1 (vbyte m i) (vbyte a i) (vbyte b i)) 256" { apply select_byte; assumption }
    have yes "(i < 16) = T" { simp }
    unfold [vall_def]; rewrite [w, x, u, s, yes, select_yes, go] }
  apply enter "Wide (Wlogic 1 1 d n y)" { assumption }
  rewrite [go_def, wgo_def, wset_def, pc, same]; assumption
qed

theorem bitw_self: !n a. a < pow2 n ==> bitw or_bit n a a = a
proof
  apply num_induct
  { intro; unfold_at h1 [pow2_zero]; have z "a = 0" { arith }; rewrite [z]; apply bitw_zero }
  { intro; unfold_at h2 [pow2_suc]
    have two "0 < 2" { arith }
    note d div_mod "a" "2"
    have past "bitw or_bit n (DIV a 2) (DIV a 2) = DIV a 2" { apply h1; arith }
    have low "or_bit (MOD a 2) (MOD a 2) = MOD a 2" { have c "MOD a 2 = 0 \/ MOD a 2 = 1" { arith }; cases c >> { rewrite [h3]; simp [or_bit_def] } }
    rewrite [bitw_suc, past, low]; arith }
qed

theorem step_copy: !d n v q f R W r z c2 p h nf vf P.
  f p = Wide (Wlogic 0 2 d n n) ==> WADD p 4 = q ==> vget r n = vall v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have same "setv r d (\i. MOD (wlogic 0 2 (MOD (lanes r d i) 256) (MOD (lanes r n i) 256) (MOD (lanes r n i) 256)) 256) = setv r d (vall v)"
  { apply setv_same; intro
    have x "lanes r n i = vbyte v i" { apply vget_byte >> assumption }
    have s "MOD (vbyte v i) 256 = vbyte v i" { unfold [vbyte_def]; arith }
    have yes "(i < 16) = T" { simp }
    have form "!w u v. wlogic 0 2 w u v = BOR u v" { intro; simp [wlogic_def] }
    have own "BOR (vbyte v i) (vbyte v i) = vbyte v i" { unfold [BOR_def]; apply bitw_self; have t "vbyte v i < 256" { apply vbyte_small }; rewrite [pow2_64]; arith }
    unfold [vall_def]; rewrite [x, s, form, own, yes, select_yes, s] }
  apply enter "Wide (Wlogic 0 2 d n n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, pc, same]; assumption
qed

theorem word_lane: !(r:num -> num) n a q. vget r n = vall a ==> q < 4 ==> vw4 (lanes r n) q = vlane 4 a q
proof
  intro
  have at "!j. j < 16 ==> MOD (lanes r n j) 256 = vbyte a j"
  { intro; have e "lanes r n j = vbyte a j" { apply vget_byte >> assumption }; have l "vbyte a j < 256" { apply vbyte_small }; rewrite [e]; apply table_small; assumption }
  have a0 "MOD (lanes r n (4 * q)) 256 = vbyte a (4 * q)" { apply at; arith }
  have a1 "MOD (lanes r n (4 * q + 1)) 256 = vbyte a (4 * q + 1)" { apply at; arith }
  have a2 "MOD (lanes r n (4 * q + 2)) 256 = vbyte a (4 * q + 2)" { apply at; arith }
  have a3 "MOD (lanes r n (4 * q + 3)) 256 = vbyte a (4 * q + 3)" { apply at; arith }
  have more "!n p. load (n + 1) (vbyte a) p = vbyte a p + 256 * load n (vbyte a) (p + 1)" { intro; have e "n' + 1 = SUC n'" { arith }; rewrite [e, load_def] | { have e "n + 1 = SUC n" { arith }; rewrite [e, load_def] } }
  have s1 "4 * q + 1 + 1 = 4 * q + 2" { arith }
  have s2 "4 * q + 2 + 1 = 4 * q + 3" { arith }
  have n3 "3 + 1 = 4" { arith }
  have n2 "2 + 1 = 3" { arith }
  have n1 "1 + 1 = 2" { arith }
  note m3 more "3" "4 * q"; unfold_at m3 [n3]
  note m2 more "2" "4 * q + 1"; unfold_at m2 [n2, s1]
  note m1 more "1" "4 * q + 2"; unfold_at m1 [n1, s2, load_one]
  have whole "load 4 (vbyte a) (4 * q) = vbyte a (4 * q) + 256 * (vbyte a (4 * q + 1) + 256 * (vbyte a (4 * q + 2) + 256 * vbyte a (4 * q + 3)))" { arith }
  unfold [vw4_def, vlane_def]; rewrite [a0, a1, a2, a3, whole]
qed

theorem quarter_cut: !v t. t < 4 ==> MOD (DIV (MOD v 4294967296) (pow2 (8 * t))) 256 = MOD (DIV v (pow2 (8 * t))) 256
proof
  intro; have small "MOD v 4294967296 < 4294967296" { arith }
  have back "MOD v 4294967296 + DIV v 4294967296 * 4294967296 = v" { arith }
  have go "vbyte (MOD v 4294967296 + DIV v 4294967296 * 4294967296) t = vbyte (MOD v 4294967296) t" { apply half_low >> assumption }
  unfold_at go [back, vbyte_def, octet_pow]; rewrite [h2]
qed

theorem step_add4: !d n y a b q f R W r z c2 p h nf vf P.
  f p = Vector (Vadd4 d n y) ==> WADD p 4 = q ==> vget r n = vall a ==> vget r y = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_add 2 a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have four "pow2 2 = 4" { simp [pow2_num] }
  have same "setv r d (\i. vb4 (MOD (vw4 (lanes r n) (DIV i 4) + vw4 (lanes r y) (DIV i 4)) 4294967296) i) = setv r d (vall (lane_add 2 a b 0))"
  { apply setv_same; intro
    have small "DIV i 4 < 4" { arith }
    have low "MOD i 4 < 4" { arith }
    have back "4 * DIV i 4 + MOD i 4 = i" { arith }
    have room "4 * DIV i 4 + 4 <= 16" { arith }
    have x "vw4 (lanes r n) (DIV i 4) = vlane 4 a (DIV i 4)" { apply word_lane >> assumption }
    have u "vw4 (lanes r y) (DIV i 4) = vlane 4 b (DIV i 4)" { apply word_lane >> assumption }
    have go "vbyte (vput 4 (\i. vlane 4 a i + vlane 4 b i)) (4 * DIV i 4 + MOD i 4) = MOD (DIV (vlane 4 a (DIV i 4) + vlane 4 b (DIV i 4)) (octet_limit (MOD i 4))) 256"
    { note g vput_byte "4" "\i. vlane 4 a i + vlane 4 b i" "DIV i 4" "MOD i 4"; apply g >> assumption }
    unfold_at go [back, octet_pow]
    have cut "MOD (DIV (MOD (vlane 4 a (DIV i 4) + vlane 4 b (DIV i 4)) 4294967296) (pow2 (8 * MOD i 4))) 256 = MOD (DIV (vlane 4 a (DIV i 4) + vlane 4 b (DIV i 4)) (pow2 (8 * MOD i 4))) 256" { apply quarter_cut; assumption }
    have yes "(i < 16) = T" { simp }
    have total "vbyte (lane_add 2 a b 0) i = MOD (DIV (vlane 4 a (DIV i 4) + vlane 4 b (DIV i 4)) (pow2 (8 * MOD i 4))) 256" { unfold [lane_add_def, lane_two_def]; rewrite [four]; assumption }
    unfold [vall_def, vb4_def]; rewrite [x, u, cut, yes, select_yes, total] }
  apply enter "Vector (Vadd4 d n y)" { assumption }
  rewrite [go_def, vgo_def, pc, same]; assumption
qed

theorem at_sub: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_sub s a b 0) i 0 = MOD (lane_at s a i 0 + DIFF m (lane_at s b i 0)) m
proof
  intro; have e "pow2 s = k" { assumption }; have top "pow2 (8 * k) = m" { assumption }
  unfold [lane_sub_def]
  have go "lane_at s (lane_two (pow2 s) (\x y. x + DIFF (pow2 (8 * pow2 s)) y) a b) i 0 = MOD (lane_at s a i 0 + DIFF (pow2 (8 * pow2 s)) (lane_at s b i 0)) m"
  { note g at_two "s" "k" "m" "\x y. x + DIFF (pow2 (8 * pow2 s)) y"; apply g >> assumption }
  have size "pow2 (8 * pow2 s) = m" { rewrite [e, top] }
  unfold_at go [size]; rewrite [size]; assumption
qed

theorem sub_turn: !m a b. m = 256 \/ m = 65536 \/ m = 4294967296 ==> a < m ==> b < m ==> MOD (a + DIFF m b) m = MOD (WSUB a b) m
proof
  intro; unfold [WSUB_def, WORD_def]
  cases h1 >> { rewrite [h1]; unfold_at h2 [h1]; unfold_at h3 [h1]; diffs; arith }
qed

theorem mul_turn: !m x. m = 256 \/ m = 65536 \/ m = 4294967296 ==> MOD (MOD x 18446744073709551616) m = MOD x m
proof intro; cases h1 >> { rewrite [h1]; arith } qed

theorem eight_lane: !(r:num -> num) n a q. vget r n = vall a ==> q < 2 ==>
  MOD (lanes r n (8 * q)) 256 + 256 * (MOD (lanes r n (8 * q + 1)) 256 + 256 * (MOD (lanes r n (8 * q + 2)) 256 + 256 * (MOD (lanes r n (8 * q + 3)) 256 +
  256 * (MOD (lanes r n (8 * q + 4)) 256 + 256 * (MOD (lanes r n (8 * q + 5)) 256 + 256 * (MOD (lanes r n (8 * q + 6)) 256 + 256 * MOD (lanes r n (8 * q + 7)) 256)))))) = vlane 8 a q
proof
  intro
  have at "!j. j < 16 ==> MOD (lanes r n j) 256 = vbyte a j"
  { intro; have e "lanes r n j = vbyte a j" { apply vget_byte >> assumption }; have l "vbyte a j < 256" { apply vbyte_small }; rewrite [e]; apply table_small; assumption }
  have a0 "MOD (lanes r n (8 * q)) 256 = vbyte a (8 * q)" { apply at; arith }
  have a1 "MOD (lanes r n (8 * q + 1)) 256 = vbyte a (8 * q + 1)" { apply at; arith }
  have a2 "MOD (lanes r n (8 * q + 2)) 256 = vbyte a (8 * q + 2)" { apply at; arith }
  have a3 "MOD (lanes r n (8 * q + 3)) 256 = vbyte a (8 * q + 3)" { apply at; arith }
  have a4 "MOD (lanes r n (8 * q + 4)) 256 = vbyte a (8 * q + 4)" { apply at; arith }
  have a5 "MOD (lanes r n (8 * q + 5)) 256 = vbyte a (8 * q + 5)" { apply at; arith }
  have a6 "MOD (lanes r n (8 * q + 6)) 256 = vbyte a (8 * q + 6)" { apply at; arith }
  have a7 "MOD (lanes r n (8 * q + 7)) 256 = vbyte a (8 * q + 7)" { apply at; arith }
  have more "!t p. load (t + 1) (vbyte a) p = vbyte a p + 256 * load t (vbyte a) (p + 1)" { intro; have e "t + 1 = SUC t" { arith }; rewrite [e, load_def] }
  have s1 "8 * q + 1 + 1 = 8 * q + 2" { arith }
  have n1 "1 + 1 = 2" { arith }
  have s2 "8 * q + 2 + 1 = 8 * q + 3" { arith }
  have n2 "2 + 1 = 3" { arith }
  have s3 "8 * q + 3 + 1 = 8 * q + 4" { arith }
  have n3 "3 + 1 = 4" { arith }
  have s4 "8 * q + 4 + 1 = 8 * q + 5" { arith }
  have n4 "4 + 1 = 5" { arith }
  have s5 "8 * q + 5 + 1 = 8 * q + 6" { arith }
  have n5 "5 + 1 = 6" { arith }
  have s6 "8 * q + 6 + 1 = 8 * q + 7" { arith }
  have n6 "6 + 1 = 7" { arith }
  have s7 "8 * q + 7 + 1 = 8 * q + 8" { arith }
  have n7 "7 + 1 = 8" { arith }
  note m7 more "7" "8 * q"; unfold_at m7 [n7]
  note m6 more "6" "8 * q + 1"; unfold_at m6 [n6, s1]
  note m5 more "5" "8 * q + 2"; unfold_at m5 [n5, s2]
  note m4 more "4" "8 * q + 3"; unfold_at m4 [n4, s3]
  note m3 more "3" "8 * q + 4"; unfold_at m3 [n3, s4]
  note m2 more "2" "8 * q + 5"; unfold_at m2 [n2, s5]
  note m1 more "1" "8 * q + 6"; unfold_at m1 [n1, s6, load_one]
  unfold [vlane_def]; rewrite [a0, a1, a2, a3, a4, a5, a6, a7]; arith
qed

theorem low_lane: !(r:num -> num) n a. vget r n = vall a ==> dget r n = vlane 8 a 0
proof
  intro; have go "MOD (lanes r n (8 * 0)) 256 + 256 * (MOD (lanes r n (8 * 0 + 1)) 256 + 256 * (MOD (lanes r n (8 * 0 + 2)) 256 + 256 * (MOD (lanes r n (8 * 0 + 3)) 256 + 256 * (MOD (lanes r n (8 * 0 + 4)) 256 + 256 * (MOD (lanes r n (8 * 0 + 5)) 256 + 256 * (MOD (lanes r n (8 * 0 + 6)) 256 + 256 * MOD (lanes r n (8 * 0 + 7)) 256)))))) = vlane 8 a 0" { apply eight_lane { assumption } { arith } }
  have z "8 * 0 = 0" { arith }
  have p "!x. 0 + x = x" { intro; arith }
  unfold_at go [z, p]; unfold [dget_def]; assumption
qed

theorem high_lane: !(r:num -> num) n a. vget r n = vall a ==> hget r n = vlane 8 a 1
proof
  intro; have go "MOD (lanes r n (8 * 1)) 256 + 256 * (MOD (lanes r n (8 * 1 + 1)) 256 + 256 * (MOD (lanes r n (8 * 1 + 2)) 256 + 256 * (MOD (lanes r n (8 * 1 + 3)) 256 + 256 * (MOD (lanes r n (8 * 1 + 4)) 256 + 256 * (MOD (lanes r n (8 * 1 + 5)) 256 + 256 * (MOD (lanes r n (8 * 1 + 6)) 256 + 256 * MOD (lanes r n (8 * 1 + 7)) 256)))))) = vlane 8 a 1" { apply eight_lane { assumption } { arith } }
  have t1 "8 * 1 + 1 = 9" { arith }
  have t2 "8 * 1 + 2 = 10" { arith }
  have t3 "8 * 1 + 3 = 11" { arith }
  have t4 "8 * 1 + 4 = 12" { arith }
  have t5 "8 * 1 + 5 = 13" { arith }
  have t6 "8 * 1 + 6 = 14" { arith }
  have t7 "8 * 1 + 7 = 15" { arith }
  have z "8 * 1 = 8" { arith }
  unfold_at go [t1, t2, t3, t4, t5, t6, t7, z]; unfold [hget_def]; assumption
qed

theorem step_take_low: !d n v q f R W r z c p h nf vf P.
  f p = Wide (Wget 1 8 d n) ==> WADD p 4 = q ==> vget r n = vall v ==> ~(d = 31) ==>
  returns f R W (Mach (UPDATE r d (lane_at 3 v 0 0)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have own "dget r n = lane_at 3 v 0 0" { have g "dget r n = vlane 8 v 0" { apply low_lane; assumption }; have e "pow2 3 = 8" { simp [pow2_num] }; unfold [lane_at_def]; rewrite [e, g] }
  have got "!R W (r:num -> num) z c p h nf vf. go (Wide (Wget 1 8 d n)) R W r z c p h nf vf = Mach (UPDATE r d (dget r n)) z c (WADD p 4) h nf vf" { apply go_get; assumption }
  apply enter "Wide (Wget 1 8 d n)" { assumption }
  rewrite [got, pc, own]; assumption
qed

theorem step_take_high: !d n v q f R W r z c p h nf vf P.
  f p = Vector (Vmovh d n) ==> WADD p 4 = q ==> vget r n = vall v ==>
  returns f R W (Mach (UPDATE r d (lane_at 3 v 1 0)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have own "hget r n = lane_at 3 v 1 0" { have g "hget r n = vlane 8 v 1" { apply high_lane; assumption }; have e "pow2 3 = 8" { simp [pow2_num] }; unfold [lane_at_def]; rewrite [e, g] }
  apply enter "Vector (Vmovh d n)" { assumption }
  rewrite [go_def, vgo_def, pc, own]; assumption
qed

theorem step_take: !s k i w d n v q f R W r z c p h nf vf P.
  f p = Wide (Wget 0 w d n) ==> WADD p 4 = q ==> ~(d = 31) ==> pow2 s = k ==> wunit w = k ==> DIV w (2 * k) = i ==> k = 1 \/ k = 2 \/ k = 4 ==> k * i + k <= 16 ==> vget r n = vall v ==>
  returns f R W (Mach (UPDATE r d (lane_at s v i 0)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have size "wunit w = k" { assumption }
  have place "DIV w (2 * k) = i" { assumption }
  have e "pow2 s = k" { assumption }
  have none "(d = 31) = F" { simp }
  have own "wlane k (lanes r n) i = lane_at s v i 0" { unfold [lane_at_def]; rewrite [e]; apply wlane_vget >> assumption }
  have wide "alim 1 = WORD" { unfold [alim_def]; simp }
  have small "lane_at s v i 0 < pow2 (8 * k)" { apply lane_limit; rewrite [e] }
  have cap "pow2 (8 * k) <= 4294967296" { cases h7 >> { rewrite [h7]; simp [pow2_num] } }
  have fits "MOD (lane_at s v i 0) WORD = lane_at s v i 0" { apply within_word; unfold [WORD_def]; arith }
  apply enter "Wide (Wget 0 w d n)" { assumption }
  rewrite [go_def, wgo_def, aput_def, none, select_no, size, place, wide, own, fits, pc]; assumption
qed

theorem step_take_byte: !d n v q f R W r z c p h nf vf P.
  f p = Vector (Vmov d n) ==> WADD p 4 = q ==> vget r n = vall v ==>
  returns f R W (Mach (UPDATE r d (lane_at 0 v 0 0)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have own "lanes r n 0 = lane_at 0 v 0 0"
  { have x "lanes r n 0 = vbyte v 0" { apply vget_byte { assumption } { arith } }
    have e "pow2 0 = 1" { rewrite [pow2_zero] }
    have z "1 * 0 = 0" { arith }
    unfold [lane_at_def, vlane_def]; rewrite [e, z, load_one, x] }
  apply enter "Vector (Vmov d n)" { assumption }
  rewrite [go_def, vgo_def, pc, own]; assumption
qed

theorem sum_lanes_0: !v. lane_sum 0 v 0 0 = lane_at 0 v 0 0 + lane_at 0 v 1 0 + lane_at 0 v 2 0 + lane_at 0 v 3 0 + lane_at 0 v 4 0 + lane_at 0 v 5 0 + lane_at 0 v 6 0 + lane_at 0 v 7 0 + lane_at 0 v 8 0 + lane_at 0 v 9 0 + lane_at 0 v 10 0 + lane_at 0 v 11 0 + lane_at 0 v 12 0 + lane_at 0 v 13 0 + lane_at 0 v 14 0 + lane_at 0 v 15 0
proof
  intro; have e "pow2 0 = 1" { simp [pow2_num, pow2_zero] }
  have p4_0 "4 + 0 = 4" { arith }
  have p4_1 "4 + 1 = 5" { arith }
  have p4_2 "4 + 2 = 6" { arith }
  have p4_3 "4 + 3 = 7" { arith }
  have p8_0 "8 + 0 = 8" { arith }
  have p8_1 "8 + 1 = 9" { arith }
  have p8_2 "8 + 2 = 10" { arith }
  have p8_3 "8 + 3 = 11" { arith }
  have p12_0 "12 + 0 = 12" { arith }
  have p12_1 "12 + 1 = 13" { arith }
  have p12_2 "12 + 2 = 14" { arith }
  have p12_3 "12 + 3 = 15" { arith }
  unfold [lane_sum_def, lane_at_def, wall_def, wfour_def]; rewrite [e]; { simp [p4_0, p4_1, p4_2, p4_3, p8_0, p8_1, p8_2, p8_3, p12_0, p12_1, p12_2, p12_3]; arith | simp []; arith | arith }
qed

theorem sum_most_0: !v. lane_sum 0 v 0 0 <= 4080
proof
  intro; note all sum_lanes_0 "v"
  have top "pow2 (8 * pow2 0) = 256" { simp [pow2_num, pow2_zero] }
  have m0 "lane_at 0 v 0 0 < 256" { apply lane_limit; assumption }
  have m1 "lane_at 0 v 1 0 < 256" { apply lane_limit; assumption }
  have m2 "lane_at 0 v 2 0 < 256" { apply lane_limit; assumption }
  have m3 "lane_at 0 v 3 0 < 256" { apply lane_limit; assumption }
  have m4 "lane_at 0 v 4 0 < 256" { apply lane_limit; assumption }
  have m5 "lane_at 0 v 5 0 < 256" { apply lane_limit; assumption }
  have m6 "lane_at 0 v 6 0 < 256" { apply lane_limit; assumption }
  have m7 "lane_at 0 v 7 0 < 256" { apply lane_limit; assumption }
  have m8 "lane_at 0 v 8 0 < 256" { apply lane_limit; assumption }
  have m9 "lane_at 0 v 9 0 < 256" { apply lane_limit; assumption }
  have m10 "lane_at 0 v 10 0 < 256" { apply lane_limit; assumption }
  have m11 "lane_at 0 v 11 0 < 256" { apply lane_limit; assumption }
  have m12 "lane_at 0 v 12 0 < 256" { apply lane_limit; assumption }
  have m13 "lane_at 0 v 13 0 < 256" { apply lane_limit; assumption }
  have m14 "lane_at 0 v 14 0 < 256" { apply lane_limit; assumption }
  have m15 "lane_at 0 v 15 0 < 256" { apply lane_limit; assumption }
  arith
qed

theorem sum_lanes_1: !v. lane_sum 1 v 0 0 = lane_at 1 v 0 0 + lane_at 1 v 1 0 + lane_at 1 v 2 0 + lane_at 1 v 3 0 + lane_at 1 v 4 0 + lane_at 1 v 5 0 + lane_at 1 v 6 0 + lane_at 1 v 7 0
proof
  intro; have e "pow2 1 = 2" { simp [pow2_num, pow2_zero] }
  have p4_0 "4 + 0 = 4" { arith }
  have p4_1 "4 + 1 = 5" { arith }
  have p4_2 "4 + 2 = 6" { arith }
  have p4_3 "4 + 3 = 7" { arith }
  unfold [lane_sum_def, lane_at_def, wall_def, wfour_def]; rewrite [e]; { simp [p4_0, p4_1, p4_2, p4_3]; arith | simp []; arith | arith }
qed

theorem sum_most_1: !v. lane_sum 1 v 0 0 <= 524280
proof
  intro; note all sum_lanes_1 "v"
  have top "pow2 (8 * pow2 1) = 65536" { simp [pow2_num, pow2_zero] }
  have m0 "lane_at 1 v 0 0 < 65536" { apply lane_limit; assumption }
  have m1 "lane_at 1 v 1 0 < 65536" { apply lane_limit; assumption }
  have m2 "lane_at 1 v 2 0 < 65536" { apply lane_limit; assumption }
  have m3 "lane_at 1 v 3 0 < 65536" { apply lane_limit; assumption }
  have m4 "lane_at 1 v 4 0 < 65536" { apply lane_limit; assumption }
  have m5 "lane_at 1 v 5 0 < 65536" { apply lane_limit; assumption }
  have m6 "lane_at 1 v 6 0 < 65536" { apply lane_limit; assumption }
  have m7 "lane_at 1 v 7 0 < 65536" { apply lane_limit; assumption }
  arith
qed

theorem sum_lanes_2: !v. lane_sum 2 v 0 0 = lane_at 2 v 0 0 + lane_at 2 v 1 0 + lane_at 2 v 2 0 + lane_at 2 v 3 0
proof
  intro; have e "pow2 2 = 4" { simp [pow2_num, pow2_zero] }

  unfold [lane_sum_def, lane_at_def, wall_def, wfour_def]; rewrite [e]; { simp [e]; arith | simp []; arith | arith }
qed

theorem sum_most_2: !v. lane_sum 2 v 0 0 <= 17179869180
proof
  intro; note all sum_lanes_2 "v"
  have top "pow2 (8 * pow2 2) = 4294967296" { simp [pow2_num, pow2_zero] }
  have m0 "lane_at 2 v 0 0 < 4294967296" { apply lane_limit; assumption }
  have m1 "lane_at 2 v 1 0 < 4294967296" { apply lane_limit; assumption }
  have m2 "lane_at 2 v 2 0 < 4294967296" { apply lane_limit; assumption }
  have m3 "lane_at 2 v 3 0 < 4294967296" { apply lane_limit; assumption }
  arith
qed

theorem wall_same: !k (o:num -> num -> num) f g. k = 1 \/ k = 2 \/ k = 4 ==> (!i. k * i + k <= 16 ==> f i = g i) ==> wall k o f = wall k o g
proof
  intro; cases h1
  { unfold_at h2 [h1]; have e0 "(f:num -> num) 0 = g 0" { apply h2; arith }; have e1 "(f:num -> num) 1 = g 1" { apply h2; arith }; have e2 "(f:num -> num) 2 = g 2" { apply h2; arith }; have e3 "(f:num -> num) 3 = g 3" { apply h2; arith }; have e4 "(f:num -> num) 4 = g 4" { apply h2; arith }; have e5 "(f:num -> num) 5 = g 5" { apply h2; arith }; have e6 "(f:num -> num) 6 = g 6" { apply h2; arith }; have e7 "(f:num -> num) 7 = g 7" { apply h2; arith }; have e8 "(f:num -> num) 8 = g 8" { apply h2; arith }; have e9 "(f:num -> num) 9 = g 9" { apply h2; arith }; have e10 "(f:num -> num) 10 = g 10" { apply h2; arith }; have e11 "(f:num -> num) 11 = g 11" { apply h2; arith }; have e12 "(f:num -> num) 12 = g 12" { apply h2; arith }; have e13 "(f:num -> num) 13 = g 13" { apply h2; arith }; have e14 "(f:num -> num) 14 = g 14" { apply h2; arith }; have e15 "(f:num -> num) 15 = g 15" { apply h2; arith }; rewrite [h1]; unfold [wall_def, wfour_def]; simp [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] }
  { unfold_at h2 [h1]; have e0 "(f:num -> num) 0 = g 0" { apply h2; arith }; have e1 "(f:num -> num) 1 = g 1" { apply h2; arith }; have e2 "(f:num -> num) 2 = g 2" { apply h2; arith }; have e3 "(f:num -> num) 3 = g 3" { apply h2; arith }; have e4 "(f:num -> num) 4 = g 4" { apply h2; arith }; have e5 "(f:num -> num) 5 = g 5" { apply h2; arith }; have e6 "(f:num -> num) 6 = g 6" { apply h2; arith }; have e7 "(f:num -> num) 7 = g 7" { apply h2; arith }; rewrite [h1]; unfold [wall_def, wfour_def]; simp [e0, e1, e2, e3, e4, e5, e6, e7] }
  { unfold_at h2 [h1]; have e0 "(f:num -> num) 0 = g 0" { apply h2; arith }; have e1 "(f:num -> num) 1 = g 1" { apply h2; arith }; have e2 "(f:num -> num) 2 = g 2" { apply h2; arith }; have e3 "(f:num -> num) 3 = g 3" { apply h2; arith }; rewrite [h1]; unfold [wall_def, wfour_def]; simp [e0, e1, e2, e3] }
qed

theorem signed_most: !v. lane_sumsigned 2 v 0 0 < WORD
proof
  intro; have some "0 < WORD" { unfold [WORD_def]; arith }
  have near "asx 32 (vlane 4 v 0) + asx 32 (vlane 4 v 1) + asx 32 (vlane 4 v 2) + asx 32 (vlane 4 v 3) = WORD * DIV (asx 32 (vlane 4 v 0) + asx 32 (vlane 4 v 1) + asx 32 (vlane 4 v 2) + asx 32 (vlane 4 v 3)) WORD + MOD (asx 32 (vlane 4 v 0) + asx 32 (vlane 4 v 1) + asx 32 (vlane 4 v 2) + asx 32 (vlane 4 v 3)) WORD /\ MOD (asx 32 (vlane 4 v 0) + asx 32 (vlane 4 v 1) + asx 32 (vlane 4 v 2) + asx 32 (vlane 4 v 3)) WORD < WORD" { apply arith_div_mod; assumption }
  unfold [lane_sumsigned_def]; cases near; assumption
qed

theorem signed_lanes: !v. lane_sumsigned 2 v 0 0 = MOD (asx 32 (MOD (lane_at 2 v 0 0) 4294967296) + asx 32 (MOD (lane_at 2 v 1 0) 4294967296) + asx 32 (MOD (lane_at 2 v 2 0) 4294967296) + asx 32 (MOD (lane_at 2 v 3 0) 4294967296)) 18446744073709551616
proof
  intro
  have same "!i. MOD (lane_at 2 v i 0) 4294967296 = vlane 4 v i" {
    intro
    have small "lane_at 2 v i 0 < 4294967296" { apply lane_limit; simp [pow2_num] }
    have whole "MOD (lane_at 2 v i 0) 4294967296 = lane_at 2 v i 0" { apply table_small; assumption }
    rewrite [whole]; unfold [lane_at_def]; simp [pow2_num]
  }
  unfold [lane_sumsigned_def]; rewrite [same]; unfold [WORD_def]; simp
qed

theorem signed_steps: !v a b c d e.
  asx 32 (MOD (lane_at 2 v 0 0) 4294967296) = b ==> asx 32 (MOD (lane_at 2 v 1 0) 4294967296) = c ==>
  asx 32 (MOD (lane_at 2 v 2 0) 4294967296) = d ==> asx 32 (MOD (lane_at 2 v 3 0) 4294967296) = e ==>
  MOD (a + lane_sumsigned 2 v 0 0) 18446744073709551616
    = MOD (MOD (MOD (MOD (a + b) 18446744073709551616 + c) 18446744073709551616 + d) 18446744073709551616 + e) 18446744073709551616
proof
  intro; note all signed_lanes "v"; rewrite [all, h1, h2, h3, h4]; arith
qed

theorem same_bit: !(p:bool) (q:bool). (p ==> q) ==> (q ==> p) ==> (if p then 1 else 0) = (if q then 1 else 0)
proof
  intro
  have same "p = q" { split { apply h1 } { apply h2 } }
  rewrite [same]
qed

theorem wrap_sides: !w. w <= 36893488147419103230 ==>
  (w <= 18446744073709551615 /\ MOD w 18446744073709551616 = w) \/ (18446744073709551616 <= w /\ MOD w 18446744073709551616 + 18446744073709551615 + 1 = w)
proof
  intro
  cases "w <= 18446744073709551615" { left; split { arith } { arith } } { right; split { arith } { arith } }
qed

theorem one_times: !x. 1 * x = x
proof intro; arith qed

theorem signed_term: !c (p:bool) (q:bool) x.
  c <= 1 ==> x <= 18446744073709551615 ==>
  (p <=> x <= 9223372036854775807) ==> (q <=> 9223372036854775808 <= x) ==>
  c * x + c * (if q then 1 else 0) * (DIFF 18446744073709551615 x + 1)
    = c * (if p then 1 else 0) * x + (c * (if q then 1 else 0) * 18446744073709551615 + c * (if q then 1 else 0))
proof
  intro
  have whole "DIFF 18446744073709551615 x + x = 18446744073709551615" { diffs; arith }
  have bit "c = 0 \/ c = 1" { arith }
  cases "x <= 9223372036854775807" {
    have yes "p = T" { simp [h3, h5] }
    have no "q = F" { have less "~(9223372036854775808 <= x)" { arith }; simp [h4, less] }
    cases bit >> { rewrite [h6, yes, no]; simp >> arith }
  } {
    have no "p = F" { simp [h3, h5] }
    have yes "q = T" { have less "9223372036854775808 <= x" { arith }; simp [h4, less] }
    cases bit >> { rewrite [h6, yes, no]; simp >> arith }
  }
qed

theorem signed_low: !c (p:bool) x m. c <= 1 ==> (p ==> x <= m) ==> c * (if p then 1 else 0) * x <= m
proof
  intro
  have bit "c = 0 \/ c = 1" { arith }
  cases "p:bool" { have most "x <= m" { apply h2 >> assumption }; cases bit >> { rewrite [h4]; simp [h3] >> arith } } { cases bit >> { rewrite [h4]; simp [h3] >> arith } }
qed

theorem signed_high: !c (q:bool) x m. c <= 1 ==> x <= 18446744073709551615 ==> (q ==> 18446744073709551616 <= x + m) ==>
  c * (if q then 1 else 0) * (DIFF 18446744073709551615 x + 1) <= m
proof
  intro
  have whole "DIFF 18446744073709551615 x + x = 18446744073709551615" { diffs; arith }
  have bit "c = 0 \/ c = 1" { arith }
  cases "q:bool" { have most "18446744073709551616 <= x + m" { apply h3 >> assumption }; cases bit >> { rewrite [h5]; simp [h4] >> arith } } { cases bit >> { rewrite [h5]; simp [h4] >> arith } }
qed

theorem extend_bit: !c v x k. c <= 1 ==> v = c * x ==> asx k v = c * asx k x
proof
  intro
  have bit "c = 0 \/ c = 1" { arith }
  have none "asx k 0 = 0" { unfold [asx_def]; have some "0 < pow2 (DIFF k 1)" { apply pow2_pos }; simp [some] }
  cases bit {
    have first "0 * x = 0" { arith }
    have second "0 * asx k x = 0" { arith }
    rewrite [h2, h3, first, second, none]
  } {
    have first "1 * x = x" { arith }
    have second "1 * asx k x = asx k x" { arith }
    rewrite [h2, h3, first, second]
  }
qed

theorem signed_same: !x. wex 0 32 x = asx 32 x
proof
  intro
  unfold [wex_def, wsx_def, wtop_def, asx_def, WORD_def]
  simp [pow2_num]
  cases "x < 2147483648"
  { have no "~(2147483648 <= x)" { arith }; have own "x < 2147483648" { assumption }; simp [no, own] }
  { have no "2147483648 <= x" { arith }; have own "~(x < 2147483648)" { assumption }; simp [no, own] }
qed

theorem step_signed: !t d n v q w f R W r z c p h nf vf P.
  f p = Wide (Wsum 0 2 t n) ==> f q = Wide (Wget 1 8 d t) ==> WADD p 4 = q ==> WADD q 4 = w ==> vget r n = vall v ==> ~(d = 31) ==>
  returns f R W (Mach (UPDATE (setv r t (dput (lane_sumsigned 2 v 0 0))) d (lane_sumsigned 2 v 0 0)) z c w h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have next "WADD q 4 = w" { assumption }
  have e "pow2 2 = 4" { simp [pow2_num] }
  have bits "8 * 4 = 32" { arith }
  have top "pow2 64 = WORD" { unfold [WORD_def]; simp [pow2_num] }
  have whole "wall 4 (+) (\i. wex 0 32 (wlane 4 (lanes r n) i)) = wall 4 (+) (\i. asx 32 (vlane 4 v i))"
  { apply wall_same { arith } { intro; have x "wlane 4 (lanes r n) i = vlane 4 v i" { apply wlane_vget >> assumption }; rewrite [x, signed_same] } }
  have total "MOD (wall 4 (+) (\i. asx 32 (vlane 4 v i))) WORD = lane_sumsigned 2 v 0 0"
  { have open "wall 4 (+) (\i. asx 32 (vlane 4 v i)) = asx 32 (vlane 4 v 0) + asx 32 (vlane 4 v 1) + asx 32 (vlane 4 v 2) + asx 32 (vlane 4 v 3)" { unfold [wall_def, wfour_def]; { simp []; arith | arith } }; unfold [lane_sumsigned_def]; rewrite [open] }
  have small "lane_sumsigned 2 v 0 0 < WORD" { apply signed_most }
  have own "dget (setv r t (dput (lane_sumsigned 2 v 0 0))) t = lane_sumsigned 2 v 0 0" { apply dget_dput; assumption }
  have byte "!x i. MOD (dput x i) 256 = dput x i" { intro; rewrite [dput_byte]; cases "i < 8" { have yes "i < 8" { assumption }; simp [yes]; apply table_small; apply vbyte_small } { have no "~(i < 8)" { assumption }; simp [no] } }
  apply enter "Wide (Wsum 0 2 t n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, e, bits, top, whole, total, byte, pc]
  have got "!R W (r:num -> num) z c p h nf vf. go (Wide (Wget 1 8 d t)) R W r z c p h nf vf = Mach (UPDATE r d (dget r t)) z c (WADD p 4) h nf vf" { apply go_get; assumption }
  apply enter "Wide (Wget 1 8 d t)" { assumption }
  have eta "setv r t (\i. dput (lane_sumsigned 2 v 0 0) i) = setv r t (dput (lane_sumsigned 2 v 0 0))" { apply setv_same; intro; rewrite [reflexive] }
  rewrite [got, next, own]; assumption
qed

theorem step_total: !s k m t d n v q w f R W r z c p h nf vf P.
  f p = Wide (Wsum 1 s t n) ==> f q = Wide (Wget 1 8 d t) ==> WADD p 4 = q ==> WADD q 4 = w ==>
  pow2 s = k ==> pow2 (2 * (8 * k)) = m ==> k = 1 \/ k = 2 \/ k = 4 ==> vget r n = vall v ==> lane_sum s v 0 0 < m ==> m <= WORD ==> ~(d = 31) ==>
  returns f R W (Mach (UPDATE (setv r t (dput (lane_sum s v 0 0))) d (lane_sum s v 0 0)) z c w h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have next "WADD q 4 = w" { assumption }
  have e "pow2 s = k" { assumption }
  have top "pow2 (2 * (8 * k)) = m" { assumption }
  have ext "!b x. wex 1 b x = x" { intro; unfold [wex_def]; simp }
  have same "!o. wall k o (wlane k (lanes r n)) = wall k o (vlane k v)" { intro; apply wall_same { assumption } { intro; apply wlane_vget >> assumption } }
  have total "wall k (+) (vlane k v) = lane_sum s v 0 0" { unfold [lane_sum_def]; rewrite [e] }
  have cut "MOD (lane_sum s v 0 0) m = lane_sum s v 0 0" { apply table_small; assumption }
  have small "lane_sum s v 0 0 < WORD" { arith }
  have own "dget (setv r t (dput (lane_sum s v 0 0))) t = lane_sum s v 0 0" { apply dget_dput; assumption }
  have byte "!x i. MOD (dput x i) 256 = dput x i" { intro; rewrite [dput_byte]; cases "i < 8" { simp [h13]; apply table_small; apply vbyte_small } { simp [h13] } }
  apply enter "Wide (Wsum 1 s t n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, e, top, ext, same, total, cut, byte, pc]
  have got "!R W (r:num -> num) z c p h nf vf. go (Wide (Wget 1 8 d t)) R W r z c p h nf vf = Mach (UPDATE r d (dget r t)) z c (WADD p 4) h nf vf" { apply go_get; assumption }
  apply enter "Wide (Wget 1 8 d t)" { assumption }
  have eta "setv r t (\i. dput (lane_sum s v 0 0) i) = setv r t (dput (lane_sum s v 0 0))" { apply setv_same; intro; rewrite [reflexive] }
  rewrite [got, next, own]; assumption
qed

theorem step_right: !s k c j w d n a q f R W r z c2 p h nf vf P.
  f p = Wide (Wshift 1 0 w d n) ==> WADD p 4 = q ==> pow2 s = k ==> 0 < k ==> k * c = 16 ==> wsize w = k ==> DIFF (2 * (8 * k)) w = j ==> vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_right j s a 0 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have e "pow2 s = k" { assumption }
  have size "wsize w = k" { assumption }
  have off "DIFF (2 * (8 * k)) w = j" { assumption }
  have form "!b a x v. wshift 1 0 b a x v = DIV x (pow2 (DIFF (2 * b) v))" { intro; simp [wshift_def, wshr_def] }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (\i. DIV (wlane k (lanes r n) i) (pow2 j)) = vput k (\i. DIV (vlane k a i) (pow2 j))"
  { apply vput_same "k" "c" { assumption } { assumption } { intro; have x "wlane k (lanes r n) i = vlane k a i" { apply wlane_vget >> assumption }; rewrite [x] } }
  have total "vput k (\i. DIV (vlane k a i) (pow2 j)) = lane_right j s a 0 0" { unfold [lane_right_def]; rewrite [e] }
  apply enter "Wide (Wshift 1 0 w d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, form, size, off, vall_set, fold, same, total, pc]; assumption
qed

theorem step_left: !s k c j w d n a q f R W r z c2 p h nf vf P.
  f p = Wide (Wshift 0 10 w d n) ==> WADD p 4 = q ==> pow2 s = k ==> 0 < k ==> k * c = 16 ==> wsize w = k ==> DIFF w (8 * k) = j ==> vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_left j s a 0 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have e "pow2 s = k" { assumption }
  have size "wsize w = k" { assumption }
  have off "DIFF w (8 * k) = j" { assumption }
  have form "!b a x v. wshift 0 10 b a x v = x * pow2 (DIFF v b)" { intro; simp [wshift_def] }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (\i. wlane k (lanes r n) i * pow2 j) = vput k (\i. vlane k a i * pow2 j)"
  { apply vput_same "k" "c" { assumption } { assumption } { intro; have x "wlane k (lanes r n) i = vlane k a i" { apply wlane_vget >> assumption }; rewrite [x] } }
  have total "vput k (\i. vlane k a i * pow2 j) = lane_left j s a 0 0" { unfold [lane_left_def]; rewrite [e] }
  apply enter "Wide (Wshift 0 10 w d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, form, size, off, vall_set, fold, same, total, pc]; assumption
qed

theorem quotient_most: !a b. 0 < b ==> DIV a b <= a
proof
  intro; note d div_mod "a" "b"
  have x "DIV a b * 1 <= DIV a b * b" { apply arith_le_mul; arith }
  note c arith_mult_comm "DIV a b" "b"
  have o "DIV a b * 1 = DIV a b" { arith }
  arith
qed

theorem at_right: !s k j t a i. pow2 s = k ==> pow2 j = t ==> i * k + k <= 16 ==> lane_at s (lane_right j s a 0 0) i 0 = DIV (lane_at s a i 0) t
proof
  intro; have e "pow2 s = k" { assumption }
  have size "pow2 j = t" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  unfold [lane_right_def, lane_at_def]; rewrite [e, size]
  have go "vlane k (vput k (\i. DIV (vlane k a i) t)) i = MOD (DIV (vlane k a i) t) (pow2 (8 * k))" { apply vlane_vput "k" "\i. DIV (vlane k a i) t" "i"; rewrite [turn]; assumption }
  have low "vlane k a i < pow2 (8 * k)" { have l "lane_at s a i 0 < pow2 (8 * k)" { apply lane_limit; rewrite [e] }; unfold_at l [lane_at_def, e]; assumption }
  have less "DIV (vlane k a i) t <= vlane k a i" { apply quotient_most; have p "0 < pow2 j" { apply pow2_pos }; unfold_at p [size]; assumption }
  rewrite [go]; apply table_small; arith
qed

theorem at_left: !s k m j t a i. pow2 s = k ==> pow2 (8 * k) = m ==> pow2 j = t ==> i * k + k <= 16 ==> lane_at s (lane_left j s a 0 0) i 0 = MOD (lane_at s a i 0 * t) m
proof
  intro; have e "pow2 s = k" { assumption }
  have top "pow2 (8 * k) = m" { assumption }
  have size "pow2 j = t" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  unfold [lane_left_def, lane_at_def]; rewrite [e, size]
  have go "vlane k (vput k (\i. vlane k a i * t)) i = MOD (vlane k a i * t) (pow2 (8 * k))" { apply vlane_vput "k" "\i. vlane k a i * t" "i"; rewrite [turn]; assumption }
  rewrite [go, top]
qed

theorem step_shift4: !d n j a q f R W r z c2 p h nf vf P.
  f p = Vector (Vshl4 d n j) ==> WADD p 4 = q ==> vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_left j 2 a 0 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have four "pow2 2 = 4" { simp [pow2_num] }
  have same "setv r d (\i. vb4 (MOD (vw4 (lanes r n) (DIV i 4) * pow2 j) 4294967296) i) = setv r d (vall (lane_left j 2 a 0 0))"
  { apply setv_same; intro
    have small "DIV i 4 < 4" { arith }
    have low "MOD i 4 < 4" { arith }
    have back "4 * DIV i 4 + MOD i 4 = i" { arith }
    have room "4 * DIV i 4 + 4 <= 16" { arith }
    have x "vw4 (lanes r n) (DIV i 4) = vlane 4 a (DIV i 4)" { apply word_lane >> assumption }
    have go "vbyte (vput 4 (\i. vlane 4 a i * pow2 j)) (4 * DIV i 4 + MOD i 4) = MOD (DIV (vlane 4 a (DIV i 4) * pow2 j) (octet_limit (MOD i 4))) 256"
    { note g vput_byte "4" "\i. vlane 4 a i * pow2 j" "DIV i 4" "MOD i 4"; apply g >> assumption }
    unfold_at go [back, octet_pow]
    have cut "MOD (DIV (MOD (vlane 4 a (DIV i 4) * pow2 j) 4294967296) (pow2 (8 * MOD i 4))) 256 = MOD (DIV (vlane 4 a (DIV i 4) * pow2 j) (pow2 (8 * MOD i 4))) 256" { apply quarter_cut; assumption }
    have yes "(i < 16) = T" { simp }
    have total "vbyte (lane_left j 2 a 0 0) i = MOD (DIV (vlane 4 a (DIV i 4) * pow2 j) (pow2 (8 * MOD i 4))) 256" { unfold [lane_left_def]; rewrite [four]; assumption }
    unfold [vall_def, vb4_def]; rewrite [x, cut, yes, select_yes, total] }
  apply enter "Vector (Vshl4 d n j)" { assumption }
  rewrite [go_def, vgo_def, pc, same]; assumption
qed

theorem choice_right: !P m t. DIV m t = 1 ==> DIV 0 t = 0 ==> DIV (if P then m else 0) t = (if P then 1 else 0)
proof intro; cases "P:bool" >> simp [h1, h2, h3] qed

theorem lane_piece: !base h i j v k n d q e s t.
  pow2 s = k ==> pow2 t = n ==> i + d * k = j ==> d * k + k <= n ==> e * k = q * n + d * k ==>
  load k (store n h (base + i) (lane_at t v q 0)) (base + j) = lane_at s v e 0
proof
  intro; have ek "pow2 s = k" { assumption }; have en "pow2 t = n" { assumption }
  have t1 "k * e = e * k" { apply arith_mult_comm }
  have t2 "n * q = q * n" { apply arith_mult_comm }
  unfold [lane_at_def]; rewrite [ek, en]; unfold [vlane_def]; apply load_shift; intro
  have at "base + j + j' = base + i + (d * k + j')" { arith }
  have inside "d * k + j' < n" { arith }
  have wrote "store n h (base + i) (load n (vbyte v) (n * q)) (base + i + (d * k + j')) = MOD (DIV (load n (vbyte v) (n * q)) (octet_limit (d * k + j'))) 256" { apply store_byte; assumption }
  have part "MOD (DIV (load n (vbyte v) (n * q)) (octet_limit (d * k + j'))) 256 = vbyte v (n * q + (d * k + j'))" { apply load_digit { assumption } { intro; apply vbyte_small } }
  have place "n * q + (d * k + j') = k * e + j'" { rewrite [t1, t2]; arith }
  rewrite [at, wrote, part, place]
qed

theorem byte_piece: !base h i j v n d q e t.
  pow2 t = n ==> i + d = j ==> d < n ==> e = q * n + d ==> store n h (base + i) (lane_at t v q 0) (base + j) = lane_at 0 v e 0
proof
  intro
  have go "load 1 (store n h (base + i) (lane_at t v q 0)) (base + j) = lane_at 0 v e 0" { apply lane_piece "base" "h" "i" "j" "v" "1" "n" "d" "q" "e" "0" "t" { simp [pow2_num, pow2_zero] } { assumption } { arith } { arith } { arith } }
  unfold_at go [load_one]; assumption
qed

theorem lane_none: !s i. lane_at s 0 i 0 = 0
proof
  intro; have none "!j. vbyte 0 j = 0" { intro; unfold [vbyte_def]; rewrite [octet_pow]; have pos "0 < pow2 (8 * j)" { apply pow2_pos }; have d "DIV 0 (pow2 (8 * j)) = 0" { apply arith_div "0" "pow2 (8 * j)" "0" "0" >> arith }; rewrite [d]; arith }
  have all "!n a. load n (vbyte 0) a = 0" { apply num_induct { intro; rewrite [load_def] } { intro; rewrite [load_def, none, h1]; arith } }
  unfold [lane_at_def, vlane_def]; rewrite [all]
qed

theorem select_test: !P s k m a b i t q w. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==> masked s m ==>
  lane_at s m i 0 = (if P then t else 0) ==> 0 < t ==> lane_at s a i 0 = q + w ==> lane_at s b i 0 = q ==>
  lane_at s (lane_select s m a b) i 0 = (if P then 1 else 0) * w + q
proof
  intro; cases "P:bool"
  { have on "lane_at s (lane_select s m a b) i 0 = lane_at s a i 0" { apply select_on "s" "k" { assumption } { assumption } { assumption } { assumption } { rewrite [h5]; simp [h9]; assumption } }
    rewrite [on, h7]; simp [h9]; arith }
  { have off "lane_at s (lane_select s m a b) i 0 = lane_at s b i 0" { apply select_off "s" "k" { assumption } { assumption } { assumption } { rewrite [h5]; simp [h9] } }
    rewrite [off, h8]; simp [h9]; arith }
qed

theorem select_other: !P O s k m a b i t q w. pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> i * k + k <= 16 ==> masked s m ==>
  lane_at s m i 0 = (if P then t else 0) ==> 0 < t ==> lane_at s a i 0 = q ==> lane_at s b i 0 = q + w ==> (P ==> ~O) ==> (~P ==> O) ==>
  lane_at s (lane_select s m a b) i 0 = (if O then 1 else 0) * w + q
proof
  intro; cases "P:bool"
  { have on "lane_at s (lane_select s m a b) i 0 = lane_at s a i 0" { apply select_on "s" "k" { assumption } { assumption } { assumption } { assumption } { rewrite [h5]; simp [h11]; assumption } }
    have no "~O" { apply h9; assumption }
    rewrite [on, h7]; simp [no]; arith }
  { have off "lane_at s (lane_select s m a b) i 0 = lane_at s b i 0" { apply select_off "s" "k" { assumption } { assumption } { assumption } { rewrite [h5]; simp [h11] } }
    have yes "O:bool" { apply h10; assumption }
    rewrite [off, h8]; simp [yes]; arith }
qed

theorem load_none: !n (f:num -> num) a. (!j. a <= j ==> f j = 0) ==> load n f a = 0
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; have here "f a = 0" { apply h2; arith }; have rest "load n f (a + 1) = 0" { apply h1; intro; apply h2; arith }; rewrite [load_def, here, rest]; arith }
qed

theorem lane_over: !m t x s k i. pow2 s = k ==> pow2 m = t ==> x < t ==> m <= 8 * (k * i) ==> lane_at s x i 0 = 0
proof
  intro; unfold [lane_at_def, vlane_def]; rewrite [h1]; apply load_none; intro
  have more "pow2 m <= pow2 (8 * j)" { apply pow2_mono; arith }
  have less "x < pow2 (8 * j)" { unfold_at more [h2]; arith }
  have d "DIV x (pow2 (8 * j)) = 0" { apply arith_div "x" "pow2 (8 * j)" "0" "x" >> arith }
  unfold [vbyte_def]; rewrite [octet_pow, d]; arith
qed

theorem lane_within: !s t k n v q d e. pow2 s = k ==> pow2 t = n ==> d * k + k <= n ==> e * k = q * n + d * k ==>
  lane_at s (lane_at t v q 0) d 0 = lane_at s v e 0
proof
  intro; have ek "pow2 s = k" { assumption }; have en "pow2 t = n" { assumption }
  have t1 "k * e = e * k" { apply arith_mult_comm }
  have t2 "n * q = q * n" { apply arith_mult_comm }
  have t3 "k * d = d * k" { apply arith_mult_comm }
  unfold [lane_at_def]; rewrite [ek, en]
  have go "load k (vbyte (vlane n v q)) (k * d) = load k (vbyte v) (k * e)"
  { apply load_shift; intro
    have at "k * e + j = n * q + (k * d + j)" { arith }
    have own "vbyte v (n * q + (k * d + j)) = MOD (DIV (vlane n v q) (octet_limit (k * d + j))) 256" { apply lane_byte; arith }
    rewrite [at, own]; unfold [vbyte_def]; refl }
  have left "vlane k (vlane n v q) d = load k (vbyte (vlane n v q)) (k * d)" { unfold [vlane_def]; refl }
  have right "vlane k v e = load k (vbyte v) (k * e)" { unfold [vlane_def]; refl }
  rewrite [left, right]; assumption
qed

theorem bit_off: !P. (if P then 1 else 0) = 0 ==> ~P
proof intro; cases "P:bool" { have on "(if P then 1 else 0) = 1" { simp [h2] }; arith } { absurd } qed

theorem bit_on: !P. 0 < (if P then 1 else 0) ==> P
proof intro; cases "P:bool" { assumption } { have off "(if P then 1 else 0) = 0" { simp [h2] }; arith } qed

theorem mask_test: !P k t y. pow2 k = t + 1 ==> k <= 64 ==> y <= t ==> BAND (if P then t else 0) y = (if P then 1 else 0) * y
proof
  intro; cases "P:bool"
  { have t1 "BAND t y = BAND y t" { apply band_comm }
    have t2 "t = DIFF (pow2 k) 1" { rewrite [h1]; diffs; arith }
    have t3 "BAND y (DIFF (pow2 k) 1) = MOD y (pow2 k)" { apply band_mask; assumption }
    have t4 "MOD y (pow2 k) = y" { rewrite [h1]; arith }
    have t5 "BAND y t = y" { unfold_at t3 [t4]; rewrite [t2]; assumption }
    simp [h4, t1, t5] >> arith }
  { note f band_facts "0" "y"
    have z2 "BAND 0 y = 0" { arith }
    simp [h4, z2] >> arith }
qed

theorem bit_part: !P y. (if P then 1 else 0) * y <= y
proof intro; cases "P:bool" { simp [h1] >> arith } { simp [h1] >> arith } qed

theorem digit_mod: !k x t. t < k ==> k <= 16 ==> MOD (DIV x (octet_limit t)) 256 = MOD (DIV (MOD x (pow2 (8 * k))) (octet_limit t)) 256
proof
  intro
  have room "k * 0 + k <= 16" { arith }
  note one vput_byte "k" "\i:num. x" "0" "t"
  have a "vbyte (vput k (\i:num. x)) (k * 0 + t) = MOD (DIV x (octet_limit t)) 256" { apply one >> assumption }
  note two lane_byte "k" "vput k (\i:num. x)" "0" "t"
  have b "vbyte (vput k (\i:num. x)) (k * 0 + t) = MOD (DIV (vlane k (vput k (\i:num. x)) 0) (octet_limit t)) 256" { apply two; assumption }
  note three vlane_vput "k" "\i:num. x" "0"
  have c "vlane k (vput k (\i:num. x)) 0 = MOD x (pow2 (8 * k))" { apply three; assumption }
  unfold_at b [c]; arith
qed

theorem byte_word: !a i. i < 8 ==> MOD (DIV (MOD a WORD) (pow2 (8 * i))) 256 = MOD (DIV a (pow2 (8 * i))) 256
proof
  intro; have top "pow2 64 = WORD" { unfold [WORD_def]; simp [pow2_num] }
  have go "MOD (DIV a (octet_limit i)) 256 = MOD (DIV (MOD a (pow2 (8 * 8))) (octet_limit i)) 256" { apply digit_mod { assumption } { arith } }
  unfold_at go [octet_pow, top]; simp [h2]
qed

theorem join_pair: !(r:num -> num) d f a b s. (!i. i < 8 ==> f i = vbyte a i) ==> hput (setv r d f) d b = setv r d (vall (lane_join s a b 0))
proof
  intro; unfold [hput_def]; rewrite [setv_twice]; apply setv_same; intro
  have low "lanes (setv r d f) d i = f i" { apply setv_lane; assumption }
  have go "vbyte (lane_join s a b 0) i = (if i < 8 then vbyte a i else vbyte b (DIFF i 8))" { apply join_byte; assumption }
  have yes "(i < 16) = T" { simp }
  unfold [vall_def]; rewrite [low, yes, select_yes, go]
  have e "MOD (DIV b (pow2 (8 * DIFF i 8))) 256 = vbyte b (DIFF i 8)" { unfold [vbyte_def]; rewrite [octet_pow] }
  rewrite [e]; cases "i < 8" { have x "f i = vbyte a i" { apply h1; assumption }; simp [h3, x] } { simp [h3] }
qed

theorem wput_low: !g a i. i < 8 ==> g 0 = MOD a WORD ==> MOD (wput 8 g i) 256 = vbyte a i
proof
  intro; unfold [wput_def, vbyte_def]
  have z "DIV i 8 = 0" { apply arith_div "i" "8" "0" "i" >> arith }
  have m "MOD i 8 = i" { apply table_small; assumption }
  have own "g 0 = MOD a WORD" { assumption }
  have same "MOD (DIV (MOD a WORD) (pow2 (8 * i))) 256 = MOD (DIV a (pow2 (8 * i))) 256" { apply byte_word; assumption }
  rewrite [z, m, own, octet_pow, same]; arith
qed

theorem step_join: !s d x y a b m q f R W r z c p h nf vf P.
  f p = Wide (Wdup 8 d x) ==> f m = Vector (Vinsh d y) ==> WADD p 4 = m ==> WADD m 4 = q ==> y < 32 ==> r x = a ==> r y = b ==> ~(x = 31) ==>
  returns f R W (Mach (setv r d (vall (lane_join s a b 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc1 "WADD p 4 = m" { assumption }
  have pc2 "WADD m 4 = q" { assumption }
  have left "r x = a" { assumption }
  have right "r y = b" { assumption }
  have none "(x = 31) = F" { simp }
  have size "wunit 8 = 8" { unfold [wunit_def]; simp }
  have wide "alim 1 = WORD" { unfold [alim_def]; simp }
  have still "setv r d (\i. MOD (wput 8 (\i. MOD a WORD) i) 256) y = b" { have away "setv r d (\i. MOD (wput 8 (\i. MOD a WORD) i) 256) y = r y" { apply setv_other; left; arith }; rewrite [away, right] }
  have both "hput (setv r d (\i. MOD (wput 8 (\i. MOD a WORD) i) 256)) d b = setv r d (vall (lane_join s a b 0))"
  { apply join_pair; intro; apply wput_low { assumption } { simp } }
  apply enter "Wide (Wdup 8 d x)" { assumption }
  rewrite [go_def, wgo_def, wset_def, size, aget_def, none, select_no, left, wide, pc1]
  apply enter "Vector (Vinsh d y)" { assumption }
  rewrite [go_def, vgo_hput, pc2, still, both]; assumption
qed

theorem self_xor: !k x. bitw xor_bit k x x = 0
proof
  apply num_induct
  { intro; rewrite [bitw_def] }
  { intro; have two "MOD (MOD x 2 + MOD x 2) 2 = 0" { arith }; rewrite [bitw_def]; simp [h1, xor_bit_def, two] }
qed

theorem zero_byte: !i. vbyte 0 i = 0
proof intro; unfold [vbyte_def]; rewrite [octet_pow]; have pos "0 < pow2 (8 * i)" { apply pow2_pos }; have d "DIV 0 (pow2 (8 * i)) = 0" { apply arith_div "0" "pow2 (8 * i)" "0" "0" >> arith }; rewrite [d]; arith qed

theorem step_largest: !s k d n v q f R W r z c p h nf vf P.
  f p = Wide (Wmost 1 0 s d n) ==> WADD p 4 = q ==> pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 ==> vget r n = vall v ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 (lane_largest s v 0 0) 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have e "pow2 s = k" { assumption }
  have same "!o. wall k o (wlane k (lanes r n)) = wall k o (vlane k v)" { intro; apply wall_same { assumption } { intro; apply wlane_vget >> assumption } }
  have total "wall k (wthree 1 12 (8 * k) 0) (vlane k v) = lane_largest s v 0 0" { unfold [lane_largest_def]; rewrite [e] }
  have put "!a. vnum (dput a) = lane_join 3 a 0 0" { intro; unfold [lane_join_def]; apply vnum_same; intro; rewrite [dput_byte, zero_byte] }
  apply enter "Wide (Wmost 1 0 s d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, e, same, total, vall_set, put, pc]; assumption
qed

theorem step_add_across: !s k m d n v q f R W r z c p h nf vf P.
  f p = Wide (Wadds s d n) ==> WADD p 4 = q ==> pow2 s = k ==> pow2 (8 * k) = m ==> k = 1 \/ k = 2 \/ k = 4 ==> vget r n = vall v ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 (MOD (lane_sum s v 0 0) m) 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have e "pow2 s = k" { assumption }
  have limit "pow2 (8 * k) = m" { assumption }
  have same "!o. wall k o (wlane k (lanes r n)) = wall k o (vlane k v)" { intro; apply wall_same { assumption } { intro; apply wlane_vget >> assumption } }
  have total "wall k (+) (vlane k v) = lane_sum s v 0 0" { unfold [lane_sum_def]; rewrite [e] }
  have put "!a. vnum (dput a) = lane_join 3 a 0 0" { intro; unfold [lane_join_def]; apply vnum_same; intro; rewrite [dput_byte, zero_byte] }
  apply enter "Wide (Wadds s d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, e, same, total, limit, vall_set, put, pc]; assumption
qed

theorem step_widen_sum: !s k m d n v q f R W r z c p h nf vf P.
  f p = Wide (Wsum 1 s d n) ==> WADD p 4 = q ==> pow2 s = k ==> pow2 (2 * (8 * k)) = m ==> k = 1 \/ k = 2 \/ k = 4 ==> vget r n = vall v ==> lane_sum s v 0 0 < m ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 (lane_sum s v 0 0) 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have e "pow2 s = k" { assumption }
  have limit "pow2 (2 * (8 * k)) = m" { assumption }
  have ext "!b x. wex 1 b x = x" { intro; unfold [wex_def]; simp }
  have same "!o. wall k o (wlane k (lanes r n)) = wall k o (vlane k v)" { intro; apply wall_same { assumption } { intro; apply wlane_vget >> assumption } }
  have total "wall k (+) (vlane k v) = lane_sum s v 0 0" { unfold [lane_sum_def]; rewrite [e] }
  have cut "MOD (lane_sum s v 0 0) m = lane_sum s v 0 0" { apply table_small; assumption }
  have put "!a. vnum (dput a) = lane_join 3 a 0 0" { intro; unfold [lane_join_def]; apply vnum_same; intro; rewrite [dput_byte, zero_byte] }
  apply enter "Wide (Wsum 1 s d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, e, limit, ext, same, total, cut, vall_set, put, pc]; assumption
qed

theorem zero_state: !(r:num -> num) d (g:num -> num). setv r d (\i. vb4 (BXOR (g i) (g i)) i) = setv r d (vall 0)
proof
  intro; apply setv_same; intro
  have none "!x. BXOR x x = 0" { intro; unfold [BXOR_def]; apply self_xor }
  have pos "0 < pow2 (8 * MOD i 4)" { apply pow2_pos }
  have d "DIV 0 (pow2 (8 * MOD i 4)) = 0" { apply arith_div "0" "pow2 (8 * MOD i 4)" "0" "0" >> arith }
  unfold [vb4_def, vall_def]; rewrite [none, d, zero_byte]; cases "i < 16" >> { simp [h1] }
qed

theorem step_join_one: !s d x a m q f R W r z c p h nf vf P.
  f p = Vector (Veor d d d) ==> f m = Wide (Wput 8 d x) ==> WADD p 4 = m ==> WADD m 4 = q ==> x < 32 ==> r x = a ==> ~(x = 31) ==>
  returns f R W (Mach (setv r d (vall (lane_join s a 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc1 "WADD p 4 = m" { assumption }
  have pc2 "WADD m 4 = q" { assumption }
  have own "r x = a" { assumption }
  have none "(x = 31) = F" { simp }
  have size "wunit 8 = 8" { unfold [wunit_def]; simp }
  have place "DIV 8 (2 * 8) = 0" { arith }
  have wide "alim 1 = WORD" { unfold [alim_def]; simp }
  have clear "setv r d (\i. vb4 (BXOR (vw4 (lanes r d) (DIV i 4)) (vw4 (lanes r d) (DIV i 4))) i) = setv r d (vall 0)" { note g zero_state "r" "d" "\i. vw4 (lanes r d) (DIV i 4)"; assumption }
  have still "setv r d (vall 0) x = a" { have away "setv r d (vall 0) x = r x" { apply setv_other; left; arith }; rewrite [away, own] }
  have top "wlane 8 (lanes (setv r d (vall 0)) d) 1 = 0"
  { have back "wlane 8 (lanes (setv r d (vall 0)) d) 1 = vlane 8 0 1" { apply wlane_vget { apply vget_own } { arith } }
    have zero "vlane 8 0 1 = 0" { unfold [vlane_def]; apply load_none; intro; apply zero_byte }
    rewrite [back, zero] }
  have both "setv (setv r d (vall 0)) d (\i. MOD (wput 8 (\i. if i = 0 then MOD a WORD else wlane 8 (lanes (setv r d (vall 0)) d) i) i) 256) = setv r d (vall (lane_join s a 0 0))"
  { rewrite [setv_twice]; apply setv_same; intro
    have go "vbyte (lane_join s a 0 0) i = (if i < 8 then vbyte a i else vbyte 0 (DIFF i 8))" { apply join_byte; assumption }
    have yes "(i < 16) = T" { simp }
    have to "vall (lane_join s a 0 0) i = (if i < 8 then vbyte a i else 0)" { unfold [vall_def]; rewrite [yes, select_yes, go, zero_byte] }
    rewrite [to]; cases "i < 8"
    { have e "MOD (wput 8 (\i. if i = 0 then MOD a WORD else wlane 8 (lanes (setv r d (vall 0)) d) i) i) 256 = vbyte a i" { apply wput_low { assumption } { simp } }
      rewrite [e]; simp [h10] }
    { have at "DIV i 8 = 1" { arith }
      have pos "0 < pow2 (8 * MOD i 8)" { apply pow2_pos }
      have d "DIV 0 (pow2 (8 * MOD i 8)) = 0" { apply arith_div "0" "pow2 (8 * MOD i 8)" "0" "0" >> arith }
      have no "(1 = 0) = F" { simp }
      unfold [wput_def]; rewrite [at, no, select_no, top, d]; simp [h10] } }
  apply enter "Vector (Veor d d d)" { assumption }
  rewrite [go_def, vgo_def, clear, pc1]
  apply enter "Wide (Wput 8 d x)" { assumption }
  rewrite [go_def, wgo_def, wset_def, size, place, aget_def, none, select_no, still, wide, both, pc2]; assumption
qed

theorem wput_mod: !k c (f:num -> num) g. 0 < k ==> k * c = 16 ==> (!i. k * i + k <= 16 ==> MOD (f i) (pow2 (8 * k)) = MOD (g i) (pow2 (8 * k))) ==> (!i. i < 16 ==> wput k f i = wput k g i)
proof
  intro; unfold [wput_def]
  have room "k * DIV i k + k <= 16" { apply lane_room "k" "c" "i" >> assumption }
  have small "k <= 16" { arith }
  have near "MOD i k < k" { note d div_mod "i" "k"; have both "i = k * DIV i k + MOD i k /\ MOD i k < k" { apply d; assumption }; simp [both] }
  have e "MOD (f (DIV i k)) (pow2 (8 * k)) = MOD (g (DIV i k)) (pow2 (8 * k))" { apply h3; assumption }
  have o "pow2 (8 * MOD i k) = octet_limit (MOD i k)" { rewrite [octet_pow]; refl }
  have x "MOD (DIV (f (DIV i k)) (octet_limit (MOD i k))) 256 = MOD (DIV (MOD (f (DIV i k)) (pow2 (8 * k))) (octet_limit (MOD i k))) 256" { apply digit_mod >> assumption }
  have y "MOD (DIV (g (DIV i k)) (octet_limit (MOD i k))) 256 = MOD (DIV (MOD (g (DIV i k)) (pow2 (8 * k))) (octet_limit (MOD i k))) 256" { apply digit_mod >> assumption }
  simp [o, x, y, e]
qed

theorem vput_mod: !k c (f:num -> num) g. 0 < k ==> k * c = 16 ==> (!i. k * i + k <= 16 ==> MOD (f i) (pow2 (8 * k)) = MOD (g i) (pow2 (8 * k))) ==> vput k f = vput k g
proof
  intro; unfold [vput_def]; apply vnum_same; apply wput_mod "k" "c" >> assumption
qed

theorem step_tied: !u o e d n m k c g a b w v q f R W r z c2 p h nf vf P.
  f p = Wide (Wthree u o e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  vget r n = vall a ==> vget r m = vall b ==> vget r d = vall w ==>
  (!i. k * i + k <= 16 ==> MOD (wthree u o (8 * k) (vlane k w i) (vlane k a i) (vlane k b i)) (pow2 (8 * k)) = MOD (g i) (pow2 (8 * k))) ==>
  vput k g = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 e = k" { assumption }
  have shape "!i. k * i + k <= 16 ==> MOD (wthree u o (8 * k) (vlane k w i) (vlane k a i) (vlane k b i)) (pow2 (8 * k)) = MOD (g i) (pow2 (8 * k))" { assumption }
  have two "vput k g = v" { assumption }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (\i. wthree u o (8 * k) (wlane k (lanes r d) i) (wlane k (lanes r n) i) (wlane k (lanes r m) i)) = vput k g"
  { apply vput_mod "k" "c" { assumption } { assumption } { intro
      have x "wlane k (lanes r n) i = vlane k a i" { apply wlane_vget >> assumption }
      have y "wlane k (lanes r m) i = vlane k b i" { apply wlane_vget >> assumption }
      have o "wlane k (lanes r d) i = vlane k w i" { apply wlane_vget >> assumption }
      rewrite [x, y, o]; apply shape; assumption } }
  apply enter "Wide (Wthree u o e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, size, vall_set, fold, same, two, pc]; assumption
qed

theorem sum_times: !s k c w a b. pow2 s = k ==> 0 < k ==> k * c = 16 ==>
  vput k (\i. vlane k w i + MOD (vlane k a i * vlane k b i) (pow2 (8 * k))) = lane_add s w (lane_mul s a b 0) 0
proof
  intro; unfold [lane_add_def, lane_mul_def, lane_two_def]; rewrite [h1]
  apply vput_same "k" "c" { assumption } { assumption } { intro
    have at "vlane k (vput k (\i. vlane k a i * vlane k b i)) i = MOD (vlane k a i * vlane k b i) (pow2 (8 * k))" { apply vlane_vput "k" "\i. vlane k a i * vlane k b i" "i"; assumption }
    rewrite [at] }
qed

theorem times_sum: !s k c w a b. pow2 s = k ==> 0 < k ==> k * c = 16 ==>
  vput k (\i. vlane k w i + MOD (vlane k a i * vlane k b i) (pow2 (8 * k))) = lane_add s (lane_mul s a b 0) w 0
proof
  intro; unfold [lane_add_def, lane_mul_def, lane_two_def]; rewrite [h1]
  apply vput_same "k" "c" { assumption } { assumption } { intro
    have at "vlane k (vput k (\i. vlane k a i * vlane k b i)) i = MOD (vlane k a i * vlane k b i) (pow2 (8 * k))" { apply vlane_vput "k" "\i. vlane k a i * vlane k b i" "i"; assumption }
    rewrite [at]; arith }
qed

theorem less_times: !s k c w a b. pow2 s = k ==> 0 < k ==> k * c = 16 ==>
  vput k (\i. vlane k w i + DIFF (pow2 (8 * k)) (MOD (vlane k a i * vlane k b i) (pow2 (8 * k)))) = lane_sub s w (lane_mul s a b 0) 0
proof
  intro; unfold [lane_sub_def, lane_mul_def, lane_two_def]; rewrite [h1]
  apply vput_same "k" "c" { assumption } { assumption } { intro
    have at "vlane k (vput k (\i. vlane k a i * vlane k b i)) i = MOD (vlane k a i * vlane k b i) (pow2 (8 * k))" { apply vlane_vput "k" "\i. vlane k a i * vlane k b i" "i"; assumption }
    rewrite [at] }
qed

theorem square_less: !m p q r. p = q * m + r ==> r < m ==> q < m ==> DIFF (m * m) p = (DIFF (DIFF m 1) q) * m + DIFF m r
proof
  intro
  obtain "?t. m = q + 1 + t" { exists "DIFF m (q + 1)"; diffs; arith }
  have e "DIFF (DIFF m 1) q = t" { diffs; arith }
  have d "m * m = m * (q + 1 + t)" { rewrite [h4] }
  have x "m * (q + 1 + t) = m * q + m * 1 + m * t" { rewrite [arith_mult_add, arith_mult_add] }
  have y "m * q = q * m" { apply arith_mult_comm }
  have z "m * t = t * m" { apply arith_mult_comm }
  have w "m * 1 = m" { arith }
  have s "m * m = q * m + m + t * m" { rewrite [d, x, y, z, w] }
  rewrite [e]; diffs; arith
qed

theorem less_mod: !m p. 0 < m ==> p < m * m ==> MOD (DIFF (m * m) p) m = MOD (DIFF m (MOD p m)) m
proof
  intro
  have d "p = m * DIV p m + MOD p m /\ MOD p m < m" { apply div_mod; assumption }
  have c "m * DIV p m = DIV p m * m" { apply arith_mult_comm }
  have q "DIV p m < m" { cases "DIV p m < m" { assumption } { have ge "m <= DIV p m" { arith }; have mono "m * m <= m * DIV p m" { apply arith_le_mul; assumption }; arith } }
  have e "DIFF (m * m) p = (DIFF (DIFF m 1) (DIV p m)) * m + DIFF m (MOD p m)" { apply square_less >> arith }
  rewrite [e]; apply mod_shift; assumption
qed

theorem step_add_mul: !e d n m k c a b w q f R W r z c2 p h nf vf P.
  f p = Wide (Wthree 0 18 e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  vget r n = vall a ==> vget r m = vall b ==> vget r d = vall w ==>
  returns f R W (Mach (setv r d (vall (lane_add e w (lane_mul e a b 0) 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have some "0 < pow2 (8 * k)" { apply pow2_pos }
  have v "vput k (\i. vlane k w i + MOD (vlane k a i * vlane k b i) (pow2 (8 * k))) = lane_add e w (lane_mul e a b 0) 0" { apply sum_times "e" "k" "c" >> assumption }
  apply step_tied "0" "18" "e" "d" "n" "m" "k" "c" "\i. vlane k w i + MOD (vlane k a i * vlane k b i) (pow2 (8 * k))" "a" "b" "w" "lane_add e w (lane_mul e a b 0) 0" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have own "wthree 0 18 (8 * k) (vlane k w i) (vlane k a i) (vlane k b i) = vlane k w i + vlane k a i * vlane k b i" { simp [wthree_def] }; have c "MOD (vlane k w i + MOD (vlane k a i * vlane k b i) (pow2 (8 * k))) (pow2 (8 * k)) = MOD (vlane k w i + vlane k a i * vlane k b i) (pow2 (8 * k))" { apply mod_carry; assumption }
    rewrite [own, c]; refl }
  { assumption } { assumption }
qed

theorem step_mul_add: !e d n m k c a b w q f R W r z c2 p h nf vf P.
  f p = Wide (Wthree 0 18 e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  vget r n = vall a ==> vget r m = vall b ==> vget r d = vall w ==>
  returns f R W (Mach (setv r d (vall (lane_add e (lane_mul e a b 0) w 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have x "vput k (\i. vlane k w i + MOD (vlane k a i * vlane k b i) (pow2 (8 * k))) = lane_add e w (lane_mul e a b 0) 0" { apply sum_times "e" "k" "c" >> assumption }
  have y "vput k (\i. vlane k w i + MOD (vlane k a i * vlane k b i) (pow2 (8 * k))) = lane_add e (lane_mul e a b 0) w 0" { apply times_sum "e" "k" "c" >> assumption }
  have same "lane_add e (lane_mul e a b 0) w 0 = lane_add e w (lane_mul e a b 0) 0" { arith }
  apply step_add_mul "e" "d" "n" "m" "k" "c" "a" "b" "w" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { unfold_at h9 [same]; assumption }
qed

theorem vlane_small: !k v i. vlane k v i < pow2 (8 * k)
proof intro; unfold [vlane_def]; apply load_limit; intro; apply vbyte_small qed

theorem below_square: !m a b. a < m ==> b < m ==> a * b < m * m
proof
  intro
  have x "a * b <= a * m" { apply arith_le_mul; arith }
  have y "m * (a + 1) <= m * m" { apply arith_le_mul; arith }
  have z "m * (a + 1) = m * a + m * 1" { rewrite [arith_mult_add] }
  have o "m * 1 = m" { arith }
  have c "a * m = m * a" { apply arith_mult_comm }
  arith
qed

theorem step_sub_mul: !e d n m k c a b w q f R W r z c2 p h nf vf P.
  f p = Wide (Wthree 1 18 e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==>
  vget r n = vall a ==> vget r m = vall b ==> vget r d = vall w ==>
  returns f R W (Mach (setv r d (vall (lane_sub e w (lane_mul e a b 0) 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have some "0 < pow2 (8 * k)" { apply pow2_pos }
  have twice "pow2 (2 * (8 * k)) = pow2 (8 * k) * pow2 (8 * k)" { have t "2 * (8 * k) = 8 * k + 8 * k" { arith }; rewrite [t, table_power] }
  apply step_tied "1" "18" "e" "d" "n" "m" "k" "c" "\i. vlane k w i + DIFF (pow2 (8 * k)) (MOD (vlane k a i * vlane k b i) (pow2 (8 * k)))" "a" "b" "w" "lane_sub e w (lane_mul e a b 0) 0" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have own "wthree 1 18 (8 * k) (vlane k w i) (vlane k a i) (vlane k b i) = vlane k w i + DIFF (pow2 (2 * (8 * k))) (vlane k a i * vlane k b i)" { simp [wthree_def] }
    have x "vlane k a i < pow2 (8 * k)" { apply vlane_small }
    have y "vlane k b i < pow2 (8 * k)" { apply vlane_small }
    have less "vlane k a i * vlane k b i < pow2 (8 * k) * pow2 (8 * k)" { apply below_square >> assumption }
    have sum "MOD (vlane k w i + MOD (DIFF (pow2 (8 * k) * pow2 (8 * k)) (vlane k a i * vlane k b i)) (pow2 (8 * k))) (pow2 (8 * k)) = MOD (vlane k w i + DIFF (pow2 (8 * k) * pow2 (8 * k)) (vlane k a i * vlane k b i)) (pow2 (8 * k))" { apply mod_carry; assumption }
    have mid "MOD (DIFF (pow2 (8 * k) * pow2 (8 * k)) (vlane k a i * vlane k b i)) (pow2 (8 * k)) = MOD (DIFF (pow2 (8 * k)) (MOD (vlane k a i * vlane k b i) (pow2 (8 * k)))) (pow2 (8 * k))" { apply less_mod >> assumption }
    have end "MOD (vlane k w i + MOD (DIFF (pow2 (8 * k)) (MOD (vlane k a i * vlane k b i) (pow2 (8 * k)))) (pow2 (8 * k))) (pow2 (8 * k)) = MOD (vlane k w i + DIFF (pow2 (8 * k)) (MOD (vlane k a i * vlane k b i) (pow2 (8 * k)))) (pow2 (8 * k))" { apply mod_carry; assumption }
    unfold_at sum [mid]
    rewrite [own, twice]; arith }
  { apply less_times "e" "k" "c" >> assumption } { assumption }
qed

theorem one_lane: !b j i. 4 * i + 4 <= 16 ==> vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i = vlane 4 b j
proof
  intro
  have two "pow2 2 = 4" { apply pow2_2 }
  have limit "pow2 (8 * 4) = 4294967296" { simp [pow2_num] }
  have go "lane_at 2 (lane_spread 2 (lane_at 2 b j 0) 0 0) i 0 = MOD (lane_at 2 b j 0) 4294967296" { apply at_spread "2" "4" "4294967296" "lane_at 2 b j 0" "i" { assumption } { assumption } { arith } }
  have small "lane_at 2 b j 0 < 4294967296" { apply lane_limit; simp [pow2_num] }
  have open "!v c. lane_at 2 v c 0 = vlane 4 v c" { intro; unfold [lane_at_def]; rewrite [two] }
  have same "MOD (vlane 4 b j) 4294967296 = vlane 4 b j" { unfold_at small [open]; arith }
  unfold_at go [open, same]; rewrite [open]; assumption
qed

theorem step_part: !u o l g d n m a b j G v q f R W r z c2 p h nf vf P.
  f p = Wide (Wpart u o l g d n m) ==> WADD p 4 = q ==> 2 * g + l = j ==> j < 4 ==> vget r n = vall a ==> vget r m = vall b ==>
  (!i. 4 * i + 4 <= 16 ==> MOD (wthree (if o = 4 then 1 else 0) (if o = 8 then 19 else 18) 32 (wlane 4 (lanes r d) i) (vlane 4 a i) (vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i)) (pow2 (8 * 4)) = MOD (G i) (pow2 (8 * 4))) ==>
  vput 4 G = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have at "2 * g + l = j" { assumption }
  have shape "!i. 4 * i + 4 <= 16 ==> MOD (wthree (if o = 4 then 1 else 0) (if o = 8 then 19 else 18) 32 (wlane 4 (lanes r d) i) (vlane 4 a i) (vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i)) (pow2 (8 * 4)) = MOD (G i) (pow2 (8 * 4))" { assumption }
  have two "vput 4 G = v" { assumption }
  have fold "!f. vnum (wput 4 f) = vput 4 f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput 4 (\i. wthree (if o = 4 then 1 else 0) (if o = 8 then 19 else 18) 32 (wlane 4 (lanes r d) i) (wlane 4 (lanes r n) i) (wlane 4 (lanes r m) j)) = vput 4 G"
  { apply vput_mod "4" "4" { arith } { arith } { intro
      have x "wlane 4 (lanes r n) i = vlane 4 a i" { apply wlane_vget >> assumption }
      have y "wlane 4 (lanes r m) j = vlane 4 b j" { apply wlane_vget { assumption } { arith } }
      have o "vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i = vlane 4 b j" { apply one_lane; assumption }
      have use "MOD (wthree (if o = 4 then 1 else 0) (if o = 8 then 19 else 18) 32 (wlane 4 (lanes r d) i) (vlane 4 a i) (vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i)) (pow2 (8 * 4)) = MOD (G i) (pow2 (8 * 4))" { apply shape; assumption }
      unfold_at use [o]; rewrite [x, y]; assumption } }
  apply enter "Wide (Wpart u o l g d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, at, vall_set, fold, same, two, pc]; assumption
qed

theorem mul_other: !s a b. lane_mul s a b 0 = lane_mul s b a 0
proof
  intro; unfold [lane_mul_def, lane_two_def]
  have e "(\i. vlane (pow2 s) a i * vlane (pow2 s) b i) = (\i. vlane (pow2 s) b i * vlane (pow2 s) a i)" { ext; apply arith_mult_comm }
  rewrite [e]
qed

theorem step_part_mul: !l g d n m a b j v q f R W r z c2 p h nf vf P.
  f p = Wide (Wpart 0 8 l g d n m) ==> WADD p 4 = q ==> 2 * g + l = j ==> j < 4 ==> vget r n = vall a ==> vget r m = vall b ==>
  lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0 = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have two "pow2 2 = 4" { apply pow2_2 }
  have value "vput 4 (\i. vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) = v" { have raw "lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0 = v" { assumption }; unfold_at raw [lane_mul_def, lane_two_def, two]; assumption }
  apply step_part "0" "8" "l" "g" "d" "n" "m" "a" "b" "j" "\i. vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i" "v" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; simp [wthree_def] } { assumption } { assumption }
qed

theorem step_part_add: !l g d n m a b w j v q f R W r z c2 p h nf vf P.
  f p = Wide (Wpart 1 0 l g d n m) ==> WADD p 4 = q ==> 2 * g + l = j ==> j < 4 ==> vget r n = vall a ==> vget r m = vall b ==> vget r d = vall w ==>
  lane_add 2 w (lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0) 0 = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have some "0 < pow2 32" { apply pow2_pos }
  have value "vput 4 (\i. vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4))) = v" { have raw "vput 4 (\i. vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4))) = lane_add 2 w (lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0) 0" { apply sum_times "2" "4" "4" { apply pow2_2 } { arith } { arith } }; arith }
  apply step_part "1" "0" "l" "g" "d" "n" "m" "a" "b" "j" "\i. vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4))" "v" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have o "wlane 4 (lanes r d) i = vlane 4 w i" { apply wlane_vget >> assumption }
    have own "wthree 0 18 32 (vlane 4 w i) (vlane 4 a i) (vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) = vlane 4 w i + vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i" { simp [wthree_def] }
    have c "MOD (vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 32)) (pow2 32) = MOD (vlane 4 w i + vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 32)" { apply mod_carry; assumption }
    simp [o, own]; arith } { assumption } { assumption }
qed

theorem step_part_plus: !l g d n m a b w j v q f R W r z c2 p h nf vf P.
  f p = Wide (Wpart 1 0 l g d n m) ==> WADD p 4 = q ==> 2 * g + l = j ==> j < 4 ==> vget r n = vall a ==> vget r m = vall b ==> vget r d = vall w ==>
  lane_add 2 (lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0) w 0 = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have some "0 < pow2 32" { apply pow2_pos }
  have value "vput 4 (\i. vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4))) = v" { have raw "vput 4 (\i. vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4))) = lane_add 2 (lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0) w 0" { apply times_sum "2" "4" "4" { apply pow2_2 } { arith } { arith } }; arith }
  apply step_part "1" "0" "l" "g" "d" "n" "m" "a" "b" "j" "\i. vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4))" "v" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have o "wlane 4 (lanes r d) i = vlane 4 w i" { apply wlane_vget >> assumption }
    have own "wthree 0 18 32 (vlane 4 w i) (vlane 4 a i) (vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) = vlane 4 w i + vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i" { simp [wthree_def] }
    have c "MOD (vlane 4 w i + MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 32)) (pow2 32) = MOD (vlane 4 w i + vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 32)" { apply mod_carry; assumption }
    simp [o, own]; arith } { assumption } { assumption }
qed

theorem step_part_sub: !l g d n m a b w j v q f R W r z c2 p h nf vf P.
  f p = Wide (Wpart 1 4 l g d n m) ==> WADD p 4 = q ==> 2 * g + l = j ==> j < 4 ==> vget r n = vall a ==> vget r m = vall b ==> vget r d = vall w ==>
  lane_sub 2 w (lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0) 0 = v ==>
  returns f R W (Mach (setv r d (vall v)) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have some "0 < pow2 32" { apply pow2_pos }
  have value "vput 4 (\i. vlane 4 w i + DIFF (pow2 (8 * 4)) (MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4)))) = v" { have raw "vput 4 (\i. vlane 4 w i + DIFF (pow2 (8 * 4)) (MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4)))) = lane_sub 2 w (lane_mul 2 a (lane_spread 2 (lane_at 2 b j 0) 0 0) 0) 0" { apply less_times "2" "4" "4" { apply pow2_2 } { arith } { arith } }; arith }
  apply step_part "1" "4" "l" "g" "d" "n" "m" "a" "b" "j" "\i. vlane 4 w i + DIFF (pow2 (8 * 4)) (MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 (8 * 4)))" "v" "q" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have o "wlane 4 (lanes r d) i = vlane 4 w i" { apply wlane_vget >> assumption }
    have twice "pow2 64 = pow2 32 * pow2 32" { simp [pow2_num] }
    have own "wthree 1 18 32 (vlane 4 w i) (vlane 4 a i) (vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) = vlane 4 w i + DIFF (pow2 64) (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i)" { simp [wthree_def] }
    have x "vlane 4 a i < pow2 32" { have r "vlane 4 a i < pow2 (8 * 4)" { apply vlane_small }; have t "8 * 4 = 32" { arith }; unfold_at r [t]; assumption }
    have y "vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i < pow2 32" { have r "vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i < pow2 (8 * 4)" { apply vlane_small }; have t "8 * 4 = 32" { arith }; unfold_at r [t]; assumption }
    have less "vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i < pow2 32 * pow2 32" { apply below_square >> assumption }
    have sum "MOD (vlane 4 w i + MOD (DIFF (pow2 32 * pow2 32) (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i)) (pow2 32)) (pow2 32) = MOD (vlane 4 w i + DIFF (pow2 32 * pow2 32) (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i)) (pow2 32)" { apply mod_carry; assumption }
    have mid "MOD (DIFF (pow2 32 * pow2 32) (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i)) (pow2 32) = MOD (DIFF (pow2 32) (MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 32))) (pow2 32)" { apply less_mod >> assumption }
    have end "MOD (vlane 4 w i + MOD (DIFF (pow2 32) (MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 32))) (pow2 32)) (pow2 32) = MOD (vlane 4 w i + DIFF (pow2 32) (MOD (vlane 4 a i * vlane 4 (lane_spread 2 (lane_at 2 b j 0) 0 0) i) (pow2 32))) (pow2 32)" { apply mod_carry; assumption }
    unfold_at sum [mid]
    have four "~(4 = 8)" { arith }
    rewrite [o]; simp only [own, twice]; arith } { assumption } { assumption }
qed

theorem at_min: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_min s a b 0) i 0 = (if lane_at s a i 0 < lane_at s b i 0 then lane_at s a i 0 else lane_at s b i 0)
proof
  intro; unfold [lane_min_def]
  have go "lane_at s (lane_two (pow2 s) (\x y. if x < y then x else y) a b) i 0 = MOD (if lane_at s a i 0 < lane_at s b i 0 then lane_at s a i 0 else lane_at s b i 0) m" { apply at_two "s" "k" "m" "\x y. if x < y then x else y" >> assumption }
  have one "lane_at s a i 0 < m" { apply lane_limit; rewrite [h1]; assumption }
  have two "lane_at s b i 0 < m" { apply lane_limit; rewrite [h1]; assumption }
  rewrite [go]; cases "lane_at s a i 0 < lane_at s b i 0" { simp [h4]; apply table_small; assumption } { simp [h4]; apply table_small; assumption }
qed

theorem at_max: !s k m a b i. pow2 s = k ==> pow2 (8 * k) = m ==> i * k + k <= 16 ==>
  lane_at s (lane_max s a b 0) i 0 = (if lane_at s a i 0 < lane_at s b i 0 then lane_at s b i 0 else lane_at s a i 0)
proof
  intro; unfold [lane_max_def]
  have go "lane_at s (lane_two (pow2 s) (\x y. if x < y then y else x) a b) i 0 = MOD (if lane_at s a i 0 < lane_at s b i 0 then lane_at s b i 0 else lane_at s a i 0) m" { apply at_two "s" "k" "m" "\x y. if x < y then y else x" >> assumption }
  have one "lane_at s a i 0 < m" { apply lane_limit; rewrite [h1]; assumption }
  have two "lane_at s b i 0 < m" { apply lane_limit; rewrite [h1]; assumption }
  rewrite [go]; cases "lane_at s a i 0 < lane_at s b i 0" { simp [h4]; apply table_small; assumption } { simp [h4]; apply table_small; assumption }
qed

theorem choice_low: !a b. (if a < b then a else b) = (if a < b then 1 else 0) * a + (if b <= a then 1 else 0) * b
proof intro; cases "a < b" { have n "~(b <= a)" { arith }; simp [h1, n]; arith } { have n "b <= a" { arith }; simp [h1, n]; arith | { have n "b <= a" { arith }; simp [h1, n] } } qed

theorem choice_high: !a b. (if a < b then b else a) = (if b <= a then 1 else 0) * a + (if a < b then 1 else 0) * b
proof intro; cases "a < b" { have n "~(b <= a)" { arith }; simp [h1, n]; arith } { have n "b <= a" { arith }; simp [h1, n]; arith | { have n "b <= a" { arith }; simp [h1, n] } } qed

theorem step_min8: !d n m a b q f R W r z c p h nf vf P.
  f p = Vector (Vmin d n m) ==> WADD p 4 = q ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_min 0 a b 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have unit "pow2 0 = 1" { rewrite [pow2_zero] }
  have same "setv r d (\i. MIN (lanes r n i) (lanes r m i)) = setv r d (vall (lane_min 0 a b 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have go "vbyte (lane_two 1 (\x y. if x < y then x else y) a b) i = MOD (if vbyte a i < vbyte b i then vbyte a i else vbyte b i) 256" { apply byte_two "\x y. if x < y then x else y"; assumption }
    have p "vbyte a i < 256" { apply vbyte_small }
    have q "vbyte b i < 256" { apply vbyte_small }
    unfold [vall_def, lane_min_def]; have yes "(i < 16) = T" { simp }
    rewrite [unit, x, y, yes, select_yes, go]
    cases "vbyte a i < vbyte b i"
    { have l "vbyte a i <= vbyte b i" { arith }; simp [MIN_def, h7, l]; arith }
    { cases "vbyte a i <= vbyte b i" { have e "vbyte a i = vbyte b i" { arith }; simp [MIN_def, e]; arith } { simp [MIN_def, h7, h8]; arith } } }
  apply enter "Vector (Vmin d n m)" { assumption }
  rewrite [go_def, vgo_def, pc, same]; assumption
qed

theorem at_even: !s k m c a b i. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> i * k + k <= 16 ==>
  lane_at s (lane_even s a b 0) i 0 = (if i < c then lane_at s a (2 * i) 0 else lane_at s b (2 * DIFF i c) 0)
proof
  intro; have e "pow2 s = k" { assumption }
  have top "pow2 (8 * k) = m" { assumption }
  have half "DIV 8 k = c" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  have x "vlane k a (2 * i) < m" { have raw "lane_at s a (2 * i) 0 < m" { apply lane_limit; rewrite [e]; assumption }; unfold_at raw [lane_at_def, e]; assumption }
  have y "vlane k b (2 * DIFF i c) < m" { have raw "lane_at s b (2 * DIFF i c) 0 < m" { apply lane_limit; rewrite [e]; assumption }; unfold_at raw [lane_at_def, e]; assumption }
  unfold [lane_at_def, lane_even_def]; rewrite [e, half]
  have go "vlane k (vput k (\i. if i < c then vlane k a (2 * i) else vlane k b (2 * DIFF i c))) i = MOD (if i < c then vlane k a (2 * i) else vlane k b (2 * DIFF i c)) (pow2 (8 * k))" { apply vlane_vput "k" "\i. if i < c then vlane k a (2 * i) else vlane k b (2 * DIFF i c)" "i"; rewrite [turn]; assumption }
  rewrite [go, top]
  cases "i < c" { have own "i < c" { assumption }; simp [own]; apply table_small; assumption } { have own "~(i < c)" { assumption }; simp [own]; apply table_small; assumption }
qed

theorem at_odd: !s k m c a b i. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> i * k + k <= 16 ==>
  lane_at s (lane_odd s a b 0) i 0 = (if i < c then lane_at s a (2 * i + 1) 0 else lane_at s b (2 * DIFF i c + 1) 0)
proof
  intro; have e "pow2 s = k" { assumption }
  have top "pow2 (8 * k) = m" { assumption }
  have half "DIV 8 k = c" { assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  have x "vlane k a (2 * i + 1) < m" { have raw "lane_at s a (2 * i + 1) 0 < m" { apply lane_limit; rewrite [e]; assumption }; unfold_at raw [lane_at_def, e]; assumption }
  have y "vlane k b (2 * DIFF i c + 1) < m" { have raw "lane_at s b (2 * DIFF i c + 1) 0 < m" { apply lane_limit; rewrite [e]; assumption }; unfold_at raw [lane_at_def, e]; assumption }
  unfold [lane_at_def, lane_odd_def]; rewrite [e, half]
  have go "vlane k (vput k (\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1))) i = MOD (if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1)) (pow2 (8 * k))" { apply vlane_vput "k" "\i. if i < c then vlane k a (2 * i + 1) else vlane k b (2 * DIFF i c + 1)" "i"; rewrite [turn]; assumption }
  rewrite [go, top]
  cases "i < c" { have own "i < c" { assumption }; simp [own]; apply table_small; assumption } { have own "~(i < c)" { assumption }; simp [own]; apply table_small; assumption }
qed

theorem pair_vget: !(r:num -> num) n a k i. vget r n = vall a ==> k * i + k <= 8 ==>
  wlane k (lanes r n) (2 * i) + wlane k (lanes r n) (2 * i + 1) = vlane k a (2 * i) + vlane k a (2 * i + 1)
proof
  intro
  have first "k * (2 * i) = 2 * (k * i)" { ring [] }
  have second "k * (2 * i + 1) = 2 * (k * i) + k" { ring [] }
  have x "wlane k (lanes r n) (2 * i) = vlane k a (2 * i)" { apply wlane_vget { assumption } { arith } }
  have y "wlane k (lanes r n) (2 * i + 1) = vlane k a (2 * i + 1)" { apply wlane_vget { assumption } { arith } }
  rewrite [x, y]
qed

theorem step_pairs: !e d n m k c g a b q f R W r z c2 p h nf vf P.
  f p = Wide (Waddp e d n m) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * c = 16 ==> DIV 8 k = g ==> k * g = 8 ==>
  vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_pairs e a b 0))) z c2 q h nf vf) P ==>
  returns f R W (Mach r z c2 p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 e = k" { assumption }
  have half "DIV 8 k = g" { assumption }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have same "vput k (waddp k (wlane k (lanes r n)) (wlane k (lanes r m))) = lane_pairs e a b 0"
  { unfold [lane_pairs_def, lane_add_def, lane_two_def]; rewrite [size]
    apply vput_same "k" "c" { assumption } { assumption }
    { intro
      have room "i * k + k <= 16" { have turn "i * k = k * i" { apply arith_mult_comm }; rewrite [turn]; assumption }
      have even "lane_at e (lane_even e a b 0) i 0 = (if i < g then lane_at e a (2 * i) 0 else lane_at e b (2 * DIFF i g) 0)"
      { apply at_even "e" "k" "pow2 (8 * k)" "g" >> { assumption | rewrite [reflexive] } }
      have odd "lane_at e (lane_odd e a b 0) i 0 = (if i < g then lane_at e a (2 * i + 1) 0 else lane_at e b (2 * DIFF i g + 1) 0)"
      { apply at_odd "e" "k" "pow2 (8 * k)" "g" >> { assumption | rewrite [reflexive] } }
      have at "!v j. vlane k v j = lane_at e v j 0" { intro; unfold [lane_at_def]; rewrite [size] }
      rewrite [waddp_def, half, at, even, odd]
      unfold [lane_at_def]; rewrite [size]
      cases "i < g"
      { have own "i < g" { assumption }
        have bound "k * (i + 1) <= k * g" { apply arith_le_mul; arith }
        have next "k * (i + 1) = k * i + k" { ring [] }
        rewrite [own, select_yes]; apply pair_vget { assumption } { arith } }
      { have own "~(i < g)" { assumption }
        have back "g + DIFF i g = i" { diffs; arith }
        have bound "k * i = k * g + k * DIFF i g" { have spread "k * (g + DIFF i g) = k * g + k * DIFF i g" { ring [] }; unfold_at spread [back]; assumption }
        rewrite [own, select_no]; apply pair_vget { assumption } { arith } } } }
  apply enter "Wide (Waddp e d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, size, vall_set, fold, same, pc]; assumption
qed

theorem even_read: !s k m c (h:num -> num) p i. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> k * c = 8 ==> i * k + k <= 16 ==>
  (!j. j < 32 ==> h (p + j) < 256) ==>
  lane_at s (lane_even s (load 16 h p) (load 16 h (p + 16)) 0) i 0 = load k h (p + 2 * (i * k))
proof
  intro; have e "pow2 s = k" { assumption }
  have go "lane_at s (lane_even s (load 16 h p) (load 16 h (p + 16)) 0) i 0 = (if i < c then lane_at s (load 16 h p) (2 * i) 0 else lane_at s (load 16 h (p + 16)) (2 * DIFF i c) 0)" { apply at_even "s" "k" "m" "c" >> assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  rewrite [go]; cases "i < c"
  { note step arith_le_mul "k" "i + 1" "c"
    have more "k * (i + 1) <= k * c" { apply step; arith }
    have wide "k * (i + 1) = k * i + k" { ring [] }
    have here "k * (2 * i) = 2 * (i * k)" { ring [] }
    have own "i < c" { assumption }
    have read "vlane k (load 16 h p) (2 * i) = load k h (p + k * (2 * i))" { apply vlane_load; { intro; apply h6; arith } { rewrite [here]; arith } }
    simp [own]; unfold [lane_at_def]; rewrite [e, read, here]; { refl | { have flat "p + (2 * (i * k) + k) = p + 2 * (i * k) + k" { arith }; rewrite [flat] } } }
  { have own "~(i < c)" { assumption }
    have back "i = c + DIFF i c" { diffs; arith }
    have whole "k * i = 8 + k * DIFF i c" { have raw "k * (c + DIFF i c) = k * c + k * DIFF i c" { ring [] }; have same "k * i = k * (c + DIFF i c)" { have sum "c + DIFF i c = i" { diffs; arith }; rewrite [sum] }; arith }
    have here "k * (2 * DIFF i c) = 2 * (k * DIFF i c)" { ring [] }
    have read "vlane k (load 16 h (p + 16)) (2 * DIFF i c) = load k h (p + 16 + k * (2 * DIFF i c))" { apply vlane_load; { intro; have w "p + 16 + j = p + (16 + j)" { arith }; rewrite [w]; apply h6; arith } { rewrite [here]; arith } }
    have place "p + 16 + k * (2 * DIFF i c) = p + 2 * (i * k)" { rewrite [here]; arith }
    simp [own]; unfold [lane_at_def]; rewrite [e, read, place] }
qed

theorem odd_read: !s k m c (h:num -> num) p i. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> k * c = 8 ==> i * k + k <= 16 ==>
  (!j. j < 32 ==> h (p + j) < 256) ==>
  lane_at s (lane_odd s (load 16 h p) (load 16 h (p + 16)) 0) i 0 = load k h (p + 2 * (i * k) + k)
proof
  intro; have e "pow2 s = k" { assumption }
  have go "lane_at s (lane_odd s (load 16 h p) (load 16 h (p + 16)) 0) i 0 = (if i < c then lane_at s (load 16 h p) (2 * i + 1) 0 else lane_at s (load 16 h (p + 16)) (2 * DIFF i c + 1) 0)" { apply at_odd "s" "k" "m" "c" >> assumption }
  have turn "k * i = i * k" { apply arith_mult_comm }
  rewrite [go]; cases "i < c"
  { note step arith_le_mul "k" "i + 1" "c"
    have more "k * (i + 1) <= k * c" { apply step; arith }
    have wide "k * (i + 1) = k * i + k" { ring [] }
    have here "k * (2 * i + 1) = 2 * (i * k) + k" { ring [] }
    have own "i < c" { assumption }
    have read "vlane k (load 16 h p) (2 * i + 1) = load k h (p + k * (2 * i + 1))" { apply vlane_load; { intro; apply h6; arith } { rewrite [here]; arith } }
    simp [own]; unfold [lane_at_def]; rewrite [e, read, here]; { refl | { have flat "p + (2 * (i * k) + k) = p + 2 * (i * k) + k" { arith }; rewrite [flat] } } }
  { have own "~(i < c)" { assumption }
    have back "i = c + DIFF i c" { diffs; arith }
    have whole "k * i = 8 + k * DIFF i c" { have raw "k * (c + DIFF i c) = k * c + k * DIFF i c" { ring [] }; have same "k * i = k * (c + DIFF i c)" { have sum "c + DIFF i c = i" { diffs; arith }; rewrite [sum] }; arith }
    have here "k * (2 * DIFF i c + 1) = 2 * (k * DIFF i c) + k" { ring [] }
    have read "vlane k (load 16 h (p + 16)) (2 * DIFF i c + 1) = load k h (p + 16 + k * (2 * DIFF i c + 1))" { apply vlane_load; { intro; have w "p + 16 + j = p + (16 + j)" { arith }; rewrite [w]; apply h6; arith } { rewrite [here]; arith } }
    have place "p + 16 + k * (2 * DIFF i c + 1) = p + 2 * (i * k) + k" { rewrite [here]; arith }
    simp [own]; unfold [lane_at_def]; rewrite [e, read, place] }
qed

theorem load_cat: !n m (g:num -> num) a. load (n + m) g a = load n g a + pow2 (8 * n) * load m g (a + n)
proof
  apply num_induct
  { intro; have z "8 * 0 = 0" { arith }; have none "0 + m = m" { arith }; have same "a + 0 = a" { arith }; rewrite [z, none, same, load_def, pow2_zero]; arith }
  { intro
    have size "SUC n + m = SUC (n + m)" { arith }
    have top "8 * SUC n = 8 + 8 * n" { arith }
    have cut "pow2 (8 + 8 * n) = 256 * pow2 (8 * n)" { rewrite [table_power]; have b "pow2 8 = 256" { simp [pow2_num] }; rewrite [b] }
    have place "a + SUC n = a + 1 + n" { arith }
    have go "load (n + m) g (a + 1) = load n g (a + 1) + pow2 (8 * n) * load m g (a + 1 + n)" { apply h1 }
    rewrite [size, load_def, top, cut, place, go]; ring [] }
qed

theorem even_low: !s k m c a b i e. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> i * k + k <= 16 ==> i < c ==> e = i * 2 ==>
  lane_at s (lane_even s a b 0) i 0 = lane_at s a e 0
proof
  intro; have go "lane_at s (lane_even s a b 0) i 0 = (if i < c then lane_at s a (2 * i) 0 else lane_at s b (2 * DIFF i c) 0)" { apply at_even "s" "k" "m" "c" >> assumption }
  have own "i < c" { assumption }
  have turn "2 * i = e" { arith }
  rewrite [go]; simp [own]; rewrite [turn]
qed

theorem even_high: !s k m c a b i e. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> i * k + k <= 16 ==> c <= i ==> e = DIFF i c * 2 ==>
  lane_at s (lane_even s a b 0) i 0 = lane_at s b e 0
proof
  intro; have go "lane_at s (lane_even s a b 0) i 0 = (if i < c then lane_at s a (2 * i) 0 else lane_at s b (2 * DIFF i c) 0)" { apply at_even "s" "k" "m" "c" >> assumption }
  have own "~(i < c)" { arith }
  have turn "2 * DIFF i c = e" { arith }
  rewrite [go]; simp [own]; rewrite [turn]
qed

theorem even_near: !s k m c base len (h:num -> num) i j d e. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> k * c = 8 ==> ordinary base len h ==>
  i + 32 <= len ==> d * k + k <= 16 ==> j = i + 16 ==> e = i + 2 * (d * k) ==>
  lane_at s (lane_even s (load 16 h (base + i)) (load 16 h (base + j)) 0) d 0 = load k h (base + e)
proof
  intro; unfold_at h5 [ordinary_def]
  have bytes "!q. q < 32 ==> h (base + i + q) < 256" { intro; have w "base + i + q = base + (i + q)" { arith }; rewrite [w]; apply h10; arith }
  have next "base + j = base + i + 16" { rewrite [h8]; arith }
  have go "lane_at s (lane_even s (load 16 h (base + i)) (load 16 h (base + i + 16)) 0) d 0 = load k h (base + i + 2 * (d * k))" { apply even_read "s" "k" "m" "c" >> assumption }
  have last "base + i + 2 * (d * k) = base + e" { rewrite [h9]; arith }
  rewrite [next, go, last]
qed

theorem odd_low: !s k m c a b i e. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> i * k + k <= 16 ==> i < c ==> e = i * 2 + 1 ==>
  lane_at s (lane_odd s a b 0) i 0 = lane_at s a e 0
proof
  intro; have go "lane_at s (lane_odd s a b 0) i 0 = (if i < c then lane_at s a (2 * i + 1) 0 else lane_at s b (2 * DIFF i c + 1) 0)" { apply at_odd "s" "k" "m" "c" >> assumption }
  have own "i < c" { assumption }
  have turn "2 * i + 1 = e" { arith }
  rewrite [go]; simp [own]; rewrite [turn]
qed

theorem odd_high: !s k m c a b i e. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> i * k + k <= 16 ==> c <= i ==> e = DIFF i c * 2 + 1 ==>
  lane_at s (lane_odd s a b 0) i 0 = lane_at s b e 0
proof
  intro; have go "lane_at s (lane_odd s a b 0) i 0 = (if i < c then lane_at s a (2 * i + 1) 0 else lane_at s b (2 * DIFF i c + 1) 0)" { apply at_odd "s" "k" "m" "c" >> assumption }
  have own "~(i < c)" { arith }
  have turn "2 * DIFF i c + 1 = e" { arith }
  rewrite [go]; simp [own]; rewrite [turn]
qed

theorem odd_near: !s k m c base len (h:num -> num) i j d e. pow2 s = k ==> pow2 (8 * k) = m ==> DIV 8 k = c ==> k * c = 8 ==> ordinary base len h ==>
  i + 32 <= len ==> d * k + k <= 16 ==> j = i + 16 ==> e = i + 2 * (d * k) + k ==>
  lane_at s (lane_odd s (load 16 h (base + i)) (load 16 h (base + j)) 0) d 0 = load k h (base + e)
proof
  intro; unfold_at h5 [ordinary_def]
  have bytes "!q. q < 32 ==> h (base + i + q) < 256" { intro; have w "base + i + q = base + (i + q)" { arith }; rewrite [w]; apply h10; arith }
  have next "base + j = base + i + 16" { rewrite [h8]; arith }
  have go "lane_at s (lane_odd s (load 16 h (base + i)) (load 16 h (base + i + 16)) 0) d 0 = load k h (base + i + 2 * (d * k) + k)" { apply odd_read "s" "k" "m" "c" >> assumption }
  have last "base + i + 2 * (d * k) + k = base + e" { rewrite [h9]; arith }
  rewrite [next, go, last]
qed

theorem lane_low: !s t k w m v i d. pow2 s = k ==> pow2 t = w ==> w = 2 * k ==> pow2 (8 * k) = m ==> d = i * 2 ==>
  lane_at s v d 0 = MOD (lane_at t v i 0) m
proof
  intro; unfold [lane_at_def]; rewrite [h1, h2, h5]
  have a "k * (i * 2) = w * i" { rewrite [h3]; ring [] }
  have two "w = k + k" { rewrite [h3]; arith }
  have small "load k (vbyte v) (w * i) < m" { { have l "load k (vbyte v) (w * i) < pow2 (8 * k)" { apply load_limit; intro; apply vbyte_small }; unfold_at l [h4]; assumption } }
  have cat "load (k + k) (vbyte v) (w * i) = load k (vbyte v) (w * i) + pow2 (8 * k) * load k (vbyte v) (w * i + k)" { apply load_cat }
  have whole "load w (vbyte v) (w * i) = load k (vbyte v) (w * i) + m * load k (vbyte v) (w * i + k)" { have raw "load w (vbyte v) (w * i) = load (k + k) (vbyte v) (w * i)" { have q "k + k = w" { arith }; rewrite [q] }; rewrite [raw, cat, h4] }
  unfold [vlane_def]; rewrite [a, whole]
  have done "MOD (load k (vbyte v) (w * i) + m * load k (vbyte v) (w * i + k)) m = load k (vbyte v) (w * i)" { apply arith_mod "load k (vbyte v) (w * i) + m * load k (vbyte v) (w * i + k)" "m" "load k (vbyte v) (w * i + k)" "load k (vbyte v) (w * i)" >> { assumption | arith | ring [] } }
  rewrite [done]
qed

theorem lane_wide: !k w m v i. w = 2 * k ==> pow2 (8 * k) = m ==> vlane w v i = vlane k v (2 * i) + m * vlane k v (2 * i + 1)
proof
  intro
  have two "w = k + k" { arith }
  have top "pow2 (8 * k) = m" { assumption }
  have a "k * (2 * i) = (k + k) * i" { ring [] }
  have b "k * (2 * i + 1) = (k + k) * i + k" { ring [] }
  unfold [vlane_def]; rewrite [two, a, b, load_cat, top]
qed

theorem spread_none: !s. lane_spread s 0 0 0 = 0
proof
  intro; unfold [lane_spread_def, vput_def, vnum_def]; apply load_none; intro
  have pos "0 < pow2 (8 * MOD j (pow2 s))" { apply pow2_pos }
  have d "DIV 0 (pow2 (8 * MOD j (pow2 s))) = 0" { apply arith_div "0" "pow2 (8 * MOD j (pow2 s))" "0" "0" >> arith }
  unfold [wput_def]; rewrite [d]; arith
qed

theorem ziplow_none: !s t k w m a d. pow2 s = k ==> pow2 t = w ==> pow2 (8 * k) = m ==> w = 2 * k ==> DIV 8 k * k = 8 ==> d * w + w <= 16 ==>
  lane_at t (lane_ziplow s a (lane_spread s 0 0 0) 0) d 0 = lane_at s a d 0
proof
  intro
  have small "pow2 s = k" { assumption }
  have big "pow2 t = w" { assumption }
  have top "pow2 (8 * k) = m" { assumption }
  have twice "w = 2 * k" { assumption }
  have half "DIV 8 k * k = 8" { assumption }
  have room "d * w + w <= 16" { assumption }
  have spread "d * w = 2 * (d * k)" { rewrite [twice]; ring [] }
  have low "k * (2 * d) + k <= 16" { have r "k * (2 * d) = 2 * (d * k)" { ring [] }; rewrite [r]; arith }
  have high "k * (2 * d + 1) + k <= 16" { have r "k * (2 * d + 1) = 2 * (d * k) + k" { ring [] }; rewrite [r]; arith }
  have m0 "MOD (2 * d) 2 = 0" { apply arith_mod "2 * d" "2" "d" "0" >> arith }
  have d0 "DIV (2 * d) 2 = d" { apply arith_div "2 * d" "2" "d" "0" >> arith }
  have m1 "MOD (2 * d + 1) 2 = 1" { apply arith_mod "2 * d + 1" "2" "d" "1" >> arith }
  have d1 "DIV (2 * d + 1) 2 = d" { apply arith_div "2 * d + 1" "2" "d" "1" >> arith }
  have one "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV j 2))) (2 * d) = MOD (vlane k a d) m"
  { have raw "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV j 2))) (2 * d) = MOD (if MOD (2 * d) 2 = 0 then vlane k a (DIV (2 * d) 2) else vlane k (lane_spread s 0 0 0) (DIV (2 * d) 2)) (pow2 (8 * k))" { apply vlane_vput "k" "\j. if MOD j 2 = 0 then vlane k a (DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV j 2)" "2 * d"; assumption }
    rewrite [raw]; simp [m0, d0, top] }
  have fits "(d) * k + k <= 16" { arith }
  have none "vlane k (lane_spread s 0 0 0) (d) = MOD 0 m" { have near "lane_at s (lane_spread s 0 0 0) (d) 0 = MOD 0 m" { apply at_spread "s" "k" "m" "0" >> assumption }; unfold_at near [lane_at_def, small]; assumption }
  have some "0 < m" { have p "0 < pow2 (8 * k)" { apply pow2_pos }; unfold_at p [top]; assumption }
  have zero "MOD 0 m = 0" { apply table_small; assumption }
  have two "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV j 2))) (2 * d + 1) = 0"
  { have raw "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV j 2))) (2 * d + 1) = MOD (if MOD (2 * d + 1) 2 = 0 then vlane k a (DIV (2 * d + 1) 2) else vlane k (lane_spread s 0 0 0) (DIV (2 * d + 1) 2)) (pow2 (8 * k))" { apply vlane_vput "k" "\j. if MOD j 2 = 0 then vlane k a (DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV j 2)" "2 * d + 1"; assumption }
    rewrite [raw]; simp [m1, d1, top, none, zero] }
  have fit "vlane k a d < m" { have l "lane_at s a d 0 < m" { apply lane_limit; rewrite [small]; assumption }; unfold_at l [lane_at_def, small]; assumption }
  have same "MOD (vlane k a d) m = vlane k a d" { apply table_small; assumption }
  unfold [lane_at_def, lane_ziplow_def]; rewrite [small, big]
  have whole "!v. vlane w v d = vlane k v (2 * d) + m * vlane k v (2 * d + 1)" { intro; apply lane_wide "k" "w" "m" >> assumption }
  rewrite [whole, one, two, same]; arith
qed

theorem ziplow_any: !u s t k w m a d. pow2 s = k ==> pow2 t = w ==> pow2 (8 * k) = m ==> w = 2 * k ==> DIV 8 k * k = 8 ==> d * w + w <= 16 ==>
  lane_at t (lane_ziplow s a (lane_spread u 0 0 0) 0) d 0 = lane_at s a d 0
proof
  intro; have z "lane_spread u 0 0 0 = lane_spread s 0 0 0" { rewrite [spread_none] }
  rewrite [z]; apply ziplow_none "s" "t" "k" "w" "m" >> assumption
qed

theorem ziphigh_none: !s t k w m a d. pow2 s = k ==> pow2 t = w ==> pow2 (8 * k) = m ==> w = 2 * k ==> DIV 8 k * k = 8 ==> d * w + w <= 16 ==>
  lane_at t (lane_ziphigh s a (lane_spread s 0 0 0) 0) d 0 = lane_at s a (DIV 8 k + d) 0
proof
  intro
  have small "pow2 s = k" { assumption }
  have big "pow2 t = w" { assumption }
  have top "pow2 (8 * k) = m" { assumption }
  have twice "w = 2 * k" { assumption }
  have half "DIV 8 k * k = 8" { assumption }
  have room "d * w + w <= 16" { assumption }
  have spread "d * w = 2 * (d * k)" { rewrite [twice]; ring [] }
  have low "k * (2 * d) + k <= 16" { have r "k * (2 * d) = 2 * (d * k)" { ring [] }; rewrite [r]; arith }
  have high "k * (2 * d + 1) + k <= 16" { have r "k * (2 * d + 1) = 2 * (d * k) + k" { ring [] }; rewrite [r]; arith }
  have m0 "MOD (2 * d) 2 = 0" { apply arith_mod "2 * d" "2" "d" "0" >> arith }
  have d0 "DIV (2 * d) 2 = d" { apply arith_div "2 * d" "2" "d" "0" >> arith }
  have m1 "MOD (2 * d + 1) 2 = 1" { apply arith_mod "2 * d + 1" "2" "d" "1" >> arith }
  have d1 "DIV (2 * d + 1) 2 = d" { apply arith_div "2 * d + 1" "2" "d" "1" >> arith }
  have one "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV 8 k + DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV j 2))) (2 * d) = MOD (vlane k a (DIV 8 k + d)) m"
  { have raw "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV 8 k + DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV j 2))) (2 * d) = MOD (if MOD (2 * d) 2 = 0 then vlane k a (DIV 8 k + DIV (2 * d) 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV (2 * d) 2)) (pow2 (8 * k))" { apply vlane_vput "k" "\j. if MOD j 2 = 0 then vlane k a (DIV 8 k + DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV j 2)" "2 * d"; assumption }
    rewrite [raw]; simp [m0, d0, top] }
  have fits "(DIV 8 k + d) * k + k <= 16" { have r "(DIV 8 k + d) * k = DIV 8 k * k + d * k" { ring [] }; rewrite [r, half]; arith }
  have none "vlane k (lane_spread s 0 0 0) (DIV 8 k + d) = MOD 0 m" { have near "lane_at s (lane_spread s 0 0 0) (DIV 8 k + d) 0 = MOD 0 m" { apply at_spread "s" "k" "m" "0" >> assumption }; unfold_at near [lane_at_def, small]; assumption }
  have some "0 < m" { have p "0 < pow2 (8 * k)" { apply pow2_pos }; unfold_at p [top]; assumption }
  have zero "MOD 0 m = 0" { apply table_small; assumption }
  have two "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV 8 k + DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV j 2))) (2 * d + 1) = 0"
  { have raw "vlane k (vput k (\j. if MOD j 2 = 0 then vlane k a (DIV 8 k + DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV j 2))) (2 * d + 1) = MOD (if MOD (2 * d + 1) 2 = 0 then vlane k a (DIV 8 k + DIV (2 * d + 1) 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV (2 * d + 1) 2)) (pow2 (8 * k))" { apply vlane_vput "k" "\j. if MOD j 2 = 0 then vlane k a (DIV 8 k + DIV j 2) else vlane k (lane_spread s 0 0 0) (DIV 8 k + DIV j 2)" "2 * d + 1"; assumption }
    rewrite [raw]; simp [m1, d1, top, none, zero] }
  have fit "vlane k a (DIV 8 k + d) < m" { have l "lane_at s a (DIV 8 k + d) 0 < m" { apply lane_limit; rewrite [small]; assumption }; unfold_at l [lane_at_def, small]; assumption }
  have same "MOD (vlane k a (DIV 8 k + d)) m = vlane k a (DIV 8 k + d)" { apply table_small; assumption }
  unfold [lane_at_def, lane_ziphigh_def]; rewrite [small, big]
  have whole "!v. vlane w v d = vlane k v (2 * d) + m * vlane k v (2 * d + 1)" { intro; apply lane_wide "k" "w" "m" >> assumption }
  rewrite [whole, one, two, same]; arith
qed

theorem ziphigh_any: !u s t k w m a d. pow2 s = k ==> pow2 t = w ==> pow2 (8 * k) = m ==> w = 2 * k ==> DIV 8 k * k = 8 ==> d * w + w <= 16 ==>
  lane_at t (lane_ziphigh s a (lane_spread u 0 0 0) 0) d 0 = lane_at s a (DIV 8 k + d) 0
proof
  intro; have z "lane_spread u 0 0 0 = lane_spread s 0 0 0" { rewrite [spread_none] }
  rewrite [z]; apply ziphigh_none "s" "t" "k" "w" "m" >> assumption
qed

theorem factors_most: !a b m n. a <= m ==> b <= n ==> a * b <= m * n
proof
  intro
  have one "a * b <= a * n" { apply arith_le_mul; assumption }
  have two "n * a <= n * m" { apply arith_le_mul; assumption }
  note c arith_mult_comm "n" "a"
  note d arith_mult_comm "n" "m"
  arith
qed

define lane_look s t x c = vnum (\i. if vbyte x i < 16 then vbyte t (vbyte x i) else 0);

theorem step_look: !d n m a b q f R W r z c p h nf vf P.
  f p = Wide (Wtable 0 d n m) ==> WADD p 4 = q ==> n < 32 ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_look 0 a b 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have same "setv r d (\i. MOD (if MOD (lanes r m i) 256 < 16 then MOD (lanes r (MOD (n + DIV (MOD (lanes r m i) 256) 16) 32) (MOD (MOD (lanes r m i) 256) 16)) 256 else 0) 256) = setv r d (vall (lane_look 0 a b 0))"
  { apply setv_same; intro
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have small "MOD (vbyte b i) 256 = vbyte b i" { unfold [vbyte_def]; arith }
    have go "vbyte (vnum (\i. if vbyte b i < 16 then vbyte a (vbyte b i) else 0)) i = MOD (if vbyte b i < 16 then vbyte a (vbyte b i) else 0) 256" { apply vnum_byte "\i. if vbyte b i < 16 then vbyte a (vbyte b i) else 0"; assumption }
    unfold [vall_def, lane_look_def]
    cases "vbyte b i < 16"
    { have low "vbyte b i < 16" { assumption }
      have none "MOD (n + DIV (vbyte b i) 16) 32 = n" { arith }
      have rest "MOD (vbyte b i) 16 = vbyte b i" { arith }
      have x "lanes r n (vbyte b i) = vbyte a (vbyte b i)" { apply vget_byte >> assumption }
      have twice "MOD (vbyte a (vbyte b i)) 256 = vbyte a (vbyte b i)" { unfold [vbyte_def]; arith }
      simp [h1, y, small, none, rest, go, low, x, twice] }
    { have high "~(vbyte b i < 16)" { assumption }
      simp [h1, y, small, go, high] } }
  apply enter "Wide (Wtable 0 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, same, pc]; assumption
qed

theorem at_look: !t x d. d < 16 ==> lane_at 0 (lane_look 0 t x 0) d 0 = (if lane_at 0 x d 0 < 16 then lane_at 0 t (lane_at 0 x d 0) 0 else 0)
proof
  intro
  have unit "pow2 0 = 1" { rewrite [pow2_zero] }
  have turn "!j. 1 * j = j" { intro; arith }
  have one "!v j. lane_at 0 v j 0 = vbyte v j" { intro; unfold [lane_at_def, vlane_def]; rewrite [unit, turn, load_one] }
  have go "vbyte (vnum (\i. if vbyte x i < 16 then vbyte t (vbyte x i) else 0)) d = MOD (if vbyte x d < 16 then vbyte t (vbyte x d) else 0) 256" { apply vnum_byte "\i. if vbyte x i < 16 then vbyte t (vbyte x i) else 0"; assumption }
  have small "MOD (vbyte t (vbyte x d)) 256 = vbyte t (vbyte x d)" { unfold [vbyte_def]; arith }
  rewrite [one]; unfold [lane_look_def]; rewrite [go]
  cases "vbyte x d < 16"
  { have low "vbyte x d < 16" { assumption }; simp [low, small] }
  { have high "~(vbyte x d < 16)" { assumption }; simp [high] }
qed

theorem at_look_known: !t x d. d < 16 ==> lane_at 0 x d 0 < 16 ==> lane_at 0 (lane_look 0 t x 0) d 0 = lane_at 0 t (lane_at 0 x d 0) 0
proof
  intro
  have low "lane_at 0 x d 0 < 16" { assumption }
  have go "lane_at 0 (lane_look 0 t x 0) d 0 = (if lane_at 0 x d 0 < 16 then lane_at 0 t (lane_at 0 x d 0) 0 else 0)" { apply at_look; assumption }
  rewrite [go]; simp [low]
qed

theorem at_look_past: !t x d. d < 16 ==> 16 <= lane_at 0 x d 0 ==> lane_at 0 (lane_look 0 t x 0) d 0 = 0
proof
  intro
  have high "~(lane_at 0 x d 0 < 16)" { arith }
  have go "lane_at 0 (lane_look 0 t x 0) d 0 = (if lane_at 0 x d 0 < 16 then lane_at 0 t (lane_at 0 x d 0) 0 else 0)" { apply at_look; assumption }
  rewrite [go]; simp [high]
qed

theorem at_look_choice: !t x d. d < 16 ==> lane_at 0 (lane_look 0 t x 0) d 0 = (if lane_at 0 x d 0 < 16 then 1 else 0) * lane_at 0 t (lane_at 0 x d 0) 0
proof
  intro
  have go "lane_at 0 (lane_look 0 t x 0) d 0 = (if lane_at 0 x d 0 < 16 then lane_at 0 t (lane_at 0 x d 0) 0 else 0)" { apply at_look; assumption }
  rewrite [go]
  cases "lane_at 0 x d 0 < 16"
  { have low "lane_at 0 x d 0 < 16" { assumption }; simp [low]; arith }
  { have high "~(lane_at 0 x d 0 < 16)" { assumption }; simp [high]; arith }
qed

theorem look_byte: !v j. lane_at 0 v j 0 = vbyte v j
proof
  intro
  have unit "pow2 0 = 1" { rewrite [pow2_zero] }
  have turn "1 * j = j" { arith }
  unfold [lane_at_def, vlane_def]; rewrite [unit, turn, load_one]
qed

theorem at_cnt: !a i. i < 16 ==> lane_at 0 (lane_cnt 0 a 0 0) i 0 = wbits (lane_at 0 a i 0)
proof
  intro
  have byte "vbyte (vnum (\i. wbits (vbyte a i))) i = MOD (wbits (vbyte a i)) 256" { note g vnum_byte "\i. wbits (vbyte a i)" "i"; apply g; assumption }
  have small "!x. MOD (wbits x) 256 = wbits x" { intro; unfold [wbits_def]; arith }
  unfold [lane_cnt_def]; rewrite [look_byte, byte, small]
qed

theorem step_cnt: !d n a q f R W r z c p h nf vf P.
  f p = Wide (Wcnt d n) ==> WADD p 4 = q ==> vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_cnt 0 a 0 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }
  have same "vnum (\i. wbits (MOD (lanes r n i) 256)) = lane_cnt 0 a 0 0"
  { unfold [lane_cnt_def]; apply vnum_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have small "MOD (vbyte a i) 256 = vbyte a i" { unfold [vbyte_def]; arith }
    rewrite [x, small] }
  apply enter "Wide (Wcnt d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, vall_set, same, pc]; assumption
qed

theorem look_or: !a b i. i < 16 ==> vbyte (lane_or 0 a b 0) i = BOR (vbyte a i) (vbyte b i)
proof
  intro
  have go "lane_at 0 (lane_or 0 a b 0) i 0 = BOR (lane_at 0 a i 0) (lane_at 0 b i 0)" { apply at_or "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } { arith } }
  unfold_at go [look_byte]; assumption
qed

theorem look_past: !x c i. i < 16 ==> 0 < c ==> c < 256 ==> vbyte (lane_sub 0 x (lane_spread 0 c 0 0) 0) i = MOD (vbyte x i + DIFF 256 c) 256
proof
  intro
  have go "lane_at 0 (lane_sub 0 x (lane_spread 0 c 0 0) 0) i 0 = MOD (lane_at 0 x i 0 + DIFF 256 (lane_at 0 (lane_spread 0 c 0 0) i 0)) 256" { apply at_sub "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have own "lane_at 0 (lane_spread 0 c 0 0) i 0 = MOD c 256" { apply at_spread "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have small "MOD c 256 = c" { arith }
  unfold_at go [own, small, look_byte]; assumption
qed

theorem look_piece: !t x c i. i < 16 ==> 0 < c ==> c <= 240 ==>
  vbyte (lane_look 0 t (lane_sub 0 x (lane_spread 0 c 0 0) 0) 0) i = (if c <= vbyte x i /\ vbyte x i < c + 16 then vbyte t (DIFF (vbyte x i) c) else 0)
proof
  intro
  have go "lane_at 0 (lane_look 0 t (lane_sub 0 x (lane_spread 0 c 0 0) 0) 0) i 0 = (if lane_at 0 (lane_sub 0 x (lane_spread 0 c 0 0) 0) i 0 < 16 then lane_at 0 t (lane_at 0 (lane_sub 0 x (lane_spread 0 c 0 0) 0) i 0) 0 else 0)" { apply at_look; assumption }
  have own "vbyte (lane_sub 0 x (lane_spread 0 c 0 0) 0) i = MOD (vbyte x i + DIFF 256 c) 256" { apply look_past >> arith }
  have small "vbyte x i < 256" { unfold [vbyte_def]; arith }
  have now "vbyte (lane_look 0 t (lane_sub 0 x (lane_spread 0 c 0 0) 0) 0) i = (if MOD (vbyte x i + DIFF 256 c) 256 < 16 then vbyte t (MOD (vbyte x i + DIFF 256 c) 256) else 0)" { unfold_at go [look_byte, own]; assumption }
  rewrite [now]
  cases "c <= vbyte x i"
  { have low "c <= vbyte x i" { assumption }
    have at "MOD (vbyte x i + DIFF 256 c) 256 = DIFF (vbyte x i) c" { diffs; arith }
    rewrite [at]
    cases "vbyte x i < c + 16"
    { have most "vbyte x i < c + 16" { assumption }
      have in "DIFF (vbyte x i) c < 16" { diffs; arith }
      simp [low, most, in] }
    { have most "~(vbyte x i < c + 16)" { assumption }
      have in "~(DIFF (vbyte x i) c < 16)" { diffs; arith }
      simp [low, most, in] } }
  { have low "~(c <= vbyte x i)" { assumption }
    have in "~(MOD (vbyte x i + DIFF 256 c) 256 < 16)" { diffs; arith }
    simp [low, in] }
qed

theorem look_first: !t x i. i < 16 ==> vbyte (lane_look 0 t x 0) i = (if vbyte x i < 16 then vbyte t (vbyte x i) else 0)
proof
  intro
  have go "lane_at 0 (lane_look 0 t x 0) i 0 = (if lane_at 0 x i 0 < 16 then lane_at 0 t (lane_at 0 x i 0) 0 else 0)" { apply at_look; assumption }
  unfold_at go [look_byte]; assumption
qed

theorem look_rest: !v j. BOR 0 (vbyte v j) = vbyte v j
proof
  intro
  have small "vbyte v j < 256" { unfold [vbyte_def]; arith }
  apply or_nothing; unfold [WORD_def]; arith
qed

theorem look_none: !v j. BOR (vbyte v j) 0 = vbyte v j
proof
  intro
  have turn "BOR (vbyte v j) 0 = BOR 0 (vbyte v j)" { apply bor_comm }
  rewrite [turn]; apply look_rest
qed

theorem step_look_2: !d n m t0 t1 x q f R W r z c p h nf vf P.
  f p = Wide (Wtable 1 d n m) ==> WADD p 4 = q ==> n + 1 < 32 ==> vget r n = vall t0 ==> vget r (n + 1) = vall t1 ==> vget r m = vall x ==>
  returns f R W (Mach (setv r d (vall (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have same "setv r d (\i. MOD (if MOD (lanes r m i) 256 < 32 then MOD (lanes r (MOD (n + DIV (MOD (lanes r m i) 256) 16) 32) (MOD (MOD (lanes r m i) 256) 16)) 256 else 0) 256) = setv r d (vall (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0))"
  { apply setv_same; intro
    have y "lanes r m i = vbyte x i" { apply vget_byte >> assumption }
    have most "vbyte x i < 256" { unfold [vbyte_def]; arith }
    have small "MOD (vbyte x i) 256 = vbyte x i" { arith }
    have byte "!v j. MOD (vbyte v j) 256 = vbyte v j" { intro; unfold [vbyte_def]; arith }
    have none "!v j. BOR (vbyte v j) 0 = vbyte v j" { intro; apply look_none }
    have rest "!v j. BOR 0 (vbyte v j) = vbyte v j" { intro; apply look_rest }
    have zero "BOR 0 0 = 0" { apply or_nothing; unfold [WORD_def]; arith }
    have p0 "vbyte (lane_look 0 t0 x 0) i = (if vbyte x i < 16 then vbyte t0 (vbyte x i) else 0)" { apply look_first; assumption }
    have p1 "vbyte (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) i = (if 16 <= vbyte x i /\ vbyte x i < 16 + 16 then vbyte t1 (DIFF (vbyte x i) 16) else 0)" { apply look_piece >> { assumption | arith } }
    have o1 "vbyte (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) i = BOR (vbyte (lane_look 0 t0 x 0) i) (vbyte (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) i)" { apply look_or; assumption }
    unfold [vall_def]
    rewrite [y, small, o1, p0, p1]
    cases "vbyte x i < 16" { have low "vbyte x i < 32" { arith }; have first "(vbyte x i < 16)" { arith }; have c1 "~(16 <= vbyte x i)" { arith }; have at "MOD (n + DIV (vbyte x i) 16) 32 = n" { arith }; have spot "MOD (vbyte x i) 16 = vbyte x i" { arith }; have in "vbyte x i < 16" { arith }; have v "lanes r n (vbyte x i) = vbyte t0 (vbyte x i)" { apply vget_byte >> assumption }; simp [h1, low, first, c1, at, spot, v, byte, none, rest, zero] } { cases "vbyte x i < 32" { have low "vbyte x i < 32" { arith }; have first "~(vbyte x i < 16)" { arith }; have c1 "16 <= vbyte x i" { arith }; have e1 "vbyte x i < 32" { arith }; have at "MOD (n + DIV (vbyte x i) 16) 32 = (n + 1)" { arith }; have spot "MOD (vbyte x i) 16 = DIFF (vbyte x i) 16" { diffs; arith }; have in "DIFF (vbyte x i) 16 < 16" { diffs; arith }; have v "lanes r (n + 1) (DIFF (vbyte x i) 16) = vbyte t1 (DIFF (vbyte x i) 16)" { apply vget_byte >> assumption }; simp [h1, e1, low, first, c1, at, spot, v, byte, none, rest, zero] } { have low "~(vbyte x i < 32)" { arith }; have first "~(vbyte x i < 16)" { arith }; have c1 "~(vbyte x i < 32)" { arith }; simp [h1, low, first, c1, zero] } } }
  apply enter "Wide (Wtable 1 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, same, pc]; assumption
qed

theorem step_look_4: !d n m t0 t1 t2 t3 x q f R W r z c p h nf vf P.
  f p = Wide (Wtable 3 d n m) ==> WADD p 4 = q ==> n + 3 < 32 ==> vget r n = vall t0 ==> vget r (n + 1) = vall t1 ==> vget r (n + 2) = vall t2 ==> vget r (n + 3) = vall t3 ==> vget r m = vall x ==>
  returns f R W (Mach (setv r d (vall (lane_or 0 (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0) (lane_look 0 t3 (lane_sub 0 x (lane_spread 0 48 0 0) 0) 0) 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have same "setv r d (\i. MOD (if MOD (lanes r m i) 256 < 64 then MOD (lanes r (MOD (n + DIV (MOD (lanes r m i) 256) 16) 32) (MOD (MOD (lanes r m i) 256) 16)) 256 else 0) 256) = setv r d (vall (lane_or 0 (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0) (lane_look 0 t3 (lane_sub 0 x (lane_spread 0 48 0 0) 0) 0) 0))"
  { apply setv_same; intro
    have y "lanes r m i = vbyte x i" { apply vget_byte >> assumption }
    have most "vbyte x i < 256" { unfold [vbyte_def]; arith }
    have small "MOD (vbyte x i) 256 = vbyte x i" { arith }
    have byte "!v j. MOD (vbyte v j) 256 = vbyte v j" { intro; unfold [vbyte_def]; arith }
    have none "!v j. BOR (vbyte v j) 0 = vbyte v j" { intro; apply look_none }
    have rest "!v j. BOR 0 (vbyte v j) = vbyte v j" { intro; apply look_rest }
    have zero "BOR 0 0 = 0" { apply or_nothing; unfold [WORD_def]; arith }
    have p0 "vbyte (lane_look 0 t0 x 0) i = (if vbyte x i < 16 then vbyte t0 (vbyte x i) else 0)" { apply look_first; assumption }
    have p1 "vbyte (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) i = (if 16 <= vbyte x i /\ vbyte x i < 16 + 16 then vbyte t1 (DIFF (vbyte x i) 16) else 0)" { apply look_piece >> { assumption | arith } }
    have p2 "vbyte (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) i = (if 32 <= vbyte x i /\ vbyte x i < 32 + 16 then vbyte t2 (DIFF (vbyte x i) 32) else 0)" { apply look_piece >> { assumption | arith } }
    have p3 "vbyte (lane_look 0 t3 (lane_sub 0 x (lane_spread 0 48 0 0) 0) 0) i = (if 48 <= vbyte x i /\ vbyte x i < 48 + 16 then vbyte t3 (DIFF (vbyte x i) 48) else 0)" { apply look_piece >> { assumption | arith } }
    have o1 "vbyte (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) i = BOR (vbyte (lane_look 0 t0 x 0) i) (vbyte (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) i)" { apply look_or; assumption }
    have o2 "vbyte (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0) i = BOR (vbyte (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) i) (vbyte (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) i)" { apply look_or; assumption }
    have o3 "vbyte (lane_or 0 (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0) (lane_look 0 t3 (lane_sub 0 x (lane_spread 0 48 0 0) 0) 0) 0) i = BOR (vbyte (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0) i) (vbyte (lane_look 0 t3 (lane_sub 0 x (lane_spread 0 48 0 0) 0) 0) i)" { apply look_or; assumption }
    unfold [vall_def]
    rewrite [y, small, o3, o2, o1, p0, p1, p2, p3]
    cases "vbyte x i < 16" { have low "vbyte x i < 64" { arith }; have first "(vbyte x i < 16)" { arith }; have c1 "~(16 <= vbyte x i)" { arith }; have c2 "~(32 <= vbyte x i)" { arith }; have c3 "~(48 <= vbyte x i)" { arith }; have at "MOD (n + DIV (vbyte x i) 16) 32 = n" { arith }; have spot "MOD (vbyte x i) 16 = vbyte x i" { arith }; have in "vbyte x i < 16" { arith }; have v "lanes r n (vbyte x i) = vbyte t0 (vbyte x i)" { apply vget_byte >> assumption }; simp [h1, low, first, c1, c2, c3, at, spot, v, byte, none, rest, zero] } { cases "vbyte x i < 32" { have low "vbyte x i < 64" { arith }; have first "~(vbyte x i < 16)" { arith }; have c1 "16 <= vbyte x i" { arith }; have e1 "vbyte x i < 32" { arith }; have c2 "~(32 <= vbyte x i)" { arith }; have c3 "~(48 <= vbyte x i)" { arith }; have at "MOD (n + DIV (vbyte x i) 16) 32 = (n + 1)" { arith }; have spot "MOD (vbyte x i) 16 = DIFF (vbyte x i) 16" { diffs; arith }; have in "DIFF (vbyte x i) 16 < 16" { diffs; arith }; have v "lanes r (n + 1) (DIFF (vbyte x i) 16) = vbyte t1 (DIFF (vbyte x i) 16)" { apply vget_byte >> assumption }; simp [h1, e1, low, first, c1, c2, c3, at, spot, v, byte, none, rest, zero] } { cases "vbyte x i < 48" { have low "vbyte x i < 64" { arith }; have first "~(vbyte x i < 16)" { arith }; have c1 "~(vbyte x i < 32)" { arith }; have c2 "32 <= vbyte x i" { arith }; have e2 "vbyte x i < 48" { arith }; have c3 "~(48 <= vbyte x i)" { arith }; have at "MOD (n + DIV (vbyte x i) 16) 32 = (n + 2)" { arith }; have spot "MOD (vbyte x i) 16 = DIFF (vbyte x i) 32" { diffs; arith }; have in "DIFF (vbyte x i) 32 < 16" { diffs; arith }; have v "lanes r (n + 2) (DIFF (vbyte x i) 32) = vbyte t2 (DIFF (vbyte x i) 32)" { apply vget_byte >> assumption }; simp [h1, e2, low, first, c1, c2, c3, at, spot, v, byte, none, rest, zero] } { cases "vbyte x i < 64" { have low "vbyte x i < 64" { arith }; have first "~(vbyte x i < 16)" { arith }; have c1 "~(vbyte x i < 32)" { arith }; have c2 "~(vbyte x i < 48)" { arith }; have c3 "48 <= vbyte x i" { arith }; have e3 "vbyte x i < 64" { arith }; have at "MOD (n + DIV (vbyte x i) 16) 32 = (n + 3)" { arith }; have spot "MOD (vbyte x i) 16 = DIFF (vbyte x i) 48" { diffs; arith }; have in "DIFF (vbyte x i) 48 < 16" { diffs; arith }; have v "lanes r (n + 3) (DIFF (vbyte x i) 48) = vbyte t3 (DIFF (vbyte x i) 48)" { apply vget_byte >> assumption }; simp [h1, e3, low, first, c1, c2, c3, at, spot, v, byte, none, rest, zero] } { have low "~(vbyte x i < 64)" { arith }; have first "~(vbyte x i < 16)" { arith }; have c1 "~(vbyte x i < 32)" { arith }; have c2 "~(vbyte x i < 48)" { arith }; have c3 "~(vbyte x i < 64)" { arith }; simp [h1, low, first, c1, c2, c3, zero] } } } } }
  apply enter "Wide (Wtable 3 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, same, pc]; assumption
qed

theorem step_table_2: !d n m u1 t0 t1 x q f R W r z c p h nf vf P.
  f p = Wide (Wtable 1 d n m) ==> WADD p 4 = q ==> n + 1 < 32 ==> u1 = n + 1 ==> vget r n = vall t0 ==> vget r u1 = vall t1 ==> vget r m = vall x ==>
  returns f R W (Mach (setv r d (vall (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply step_look_2 "d" "n" "m" "t0" "t1" "x" "q" { assumption } { assumption } { assumption } { assumption } { have turn "n + 1 = u1" { arith }; rewrite [turn]; assumption } { assumption } { assumption }
qed

theorem step_table_3: !d n m u1 u2 t0 t1 t2 x q f R W r z c p h nf vf P.
  f p = Wide (Wtable 2 d n m) ==> WADD p 4 = q ==> n + 2 < 32 ==> u1 = n + 1 ==> u2 = n + 2 ==> vget r n = vall t0 ==> vget r u1 = vall t1 ==> vget r u2 = vall t2 ==> vget r m = vall x ==>
  returns f R W (Mach (setv r d (vall (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have same "setv r d (\i. MOD (if MOD (lanes r m i) 256 < 48 then MOD (lanes r (MOD (n + DIV (MOD (lanes r m i) 256) 16) 32) (MOD (MOD (lanes r m i) 256) 16)) 256 else 0) 256) = setv r d (vall (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0))"
  { apply setv_same; intro
    have y "lanes r m i = vbyte x i" { apply vget_byte >> assumption }
    have byte "!v j. MOD (vbyte v j) 256 = vbyte v j" { intro; unfold [vbyte_def]; arith }
    have zero "BOR 0 0 = 0" { apply or_nothing; unfold [WORD_def]; arith }
    have p0 "vbyte (lane_look 0 t0 x 0) i = (if vbyte x i < 16 then vbyte t0 (vbyte x i) else 0)" { apply look_first; assumption }
    have p1 "vbyte (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) i = (if 16 <= vbyte x i /\ vbyte x i < 16 + 16 then vbyte t1 (DIFF (vbyte x i) 16) else 0)" { apply look_piece >> { assumption | arith } }
    have p2 "vbyte (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) i = (if 32 <= vbyte x i /\ vbyte x i < 32 + 16 then vbyte t2 (DIFF (vbyte x i) 32) else 0)" { apply look_piece >> { assumption | arith } }
    have combined "!a b. vbyte (lane_or 0 a b 0) i = BOR (vbyte a i) (vbyte b i)" { intro; apply look_or; assumption }
    unfold [vall_def]
    rewrite [y, byte, combined, p0, p1, p2]
    cases "vbyte x i < 16"
    { have low "vbyte x i < 48" { arith }
      have first "vbyte x i < 16" { assumption }
      have c1 "~(16 <= vbyte x i)" { arith }
      have c2 "~(32 <= vbyte x i)" { arith }
      have at "MOD (n + DIV (vbyte x i) 16) 32 = n" { arith }
      have spot "MOD (vbyte x i) 16 = vbyte x i" { arith }
      have v "lanes r n (vbyte x i) = vbyte t0 (vbyte x i)" { apply vget_byte >> assumption }
      simp [first, low, c1, c2, at, spot, v, byte, look_none] }
    { have first "~(vbyte x i < 16)" { assumption }
      cases "vbyte x i < 32"
      { have low "vbyte x i < 48" { arith }
        have c1 "16 <= vbyte x i" { arith }
        have e1 "vbyte x i < 32" { assumption }
        have c2 "~(32 <= vbyte x i)" { arith }
        have at "MOD (n + DIV (vbyte x i) 16) 32 = n + 1" { arith }
        have spot "MOD (vbyte x i) 16 = DIFF (vbyte x i) 16" { diffs; arith }
        have in "DIFF (vbyte x i) 16 < 16" { diffs; arith }
        have v "lanes r (n + 1) (DIFF (vbyte x i) 16) = vbyte t1 (DIFF (vbyte x i) 16)" { have turn "n + 1 = u1" { arith }; rewrite [turn]; apply vget_byte >> assumption }
        simp [first, low, c1, e1, c2, at, spot, v, byte, look_none, look_rest] }
      { have e1 "~(vbyte x i < 32)" { assumption }
        cases "vbyte x i < 48"
        { have low "vbyte x i < 48" { assumption }
          have c2 "32 <= vbyte x i" { arith }
          have at "MOD (n + DIV (vbyte x i) 16) 32 = n + 2" { arith }
          have spot "MOD (vbyte x i) 16 = DIFF (vbyte x i) 32" { diffs; arith }
          have in "DIFF (vbyte x i) 32 < 16" { diffs; arith }
          have v "lanes r (n + 2) (DIFF (vbyte x i) 32) = vbyte t2 (DIFF (vbyte x i) 32)" { have turn "n + 2 = u2" { arith }; rewrite [turn]; apply vget_byte >> assumption }
          simp [first, low, e1, c2, at, spot, v, byte, look_rest, zero] }
        { have high "~(vbyte x i < 48)" { assumption }
          simp [first, e1, high, zero] } } } }
  apply enter "Wide (Wtable 2 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, same, pc]; assumption
qed

theorem step_table_4: !d n m u1 u2 u3 t0 t1 t2 t3 x q f R W r z c p h nf vf P.
  f p = Wide (Wtable 3 d n m) ==> WADD p 4 = q ==> n + 3 < 32 ==> u1 = n + 1 ==> u2 = n + 2 ==> u3 = n + 3 ==> vget r n = vall t0 ==> vget r u1 = vall t1 ==> vget r u2 = vall t2 ==> vget r u3 = vall t3 ==> vget r m = vall x ==>
  returns f R W (Mach (setv r d (vall (lane_or 0 (lane_or 0 (lane_or 0 (lane_look 0 t0 x 0) (lane_look 0 t1 (lane_sub 0 x (lane_spread 0 16 0 0) 0) 0) 0) (lane_look 0 t2 (lane_sub 0 x (lane_spread 0 32 0 0) 0) 0) 0) (lane_look 0 t3 (lane_sub 0 x (lane_spread 0 48 0 0) 0) 0) 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply step_look_4 "d" "n" "m" "t0" "t1" "t2" "t3" "x" "q" { assumption } { assumption } { assumption } { assumption } { have turn "n + 1 = u1" { arith }; rewrite [turn]; assumption } { have turn "n + 2 = u2" { arith }; rewrite [turn]; assumption } { have turn "n + 3 = u3" { arith }; rewrite [turn]; assumption } { assumption } { assumption }
qed

theorem opposite_nibs: !n (P:num -> bool) (Q:num -> bool). (!i. i < n ==> (Q i = ~P i)) ==> nibs n P + nibs n Q + 1 = pow2 (4 * n)
proof
  apply num_induct
  { intro; have e "4 * 0 = 0" { arith }; rewrite [nibs_def, e, pow2_zero]; arith }
  { intro
    have pair "nibs n (\i. P (i + 1)) + nibs n (\i. Q (i + 1)) + 1 = pow2 (4 * n)" { apply h1; intro; apply h2; arith }
    have next "4 * SUC n = SUC (SUC (SUC (SUC (4 * n))))" { arith }
    have other "Q 0 = ~P 0" { apply h2; arith }
    rewrite [nibs_def, next, pow2_def]
    cases "(P:num -> bool) 0" >> { simp [other, h3]; arith } }
qed

theorem inverse_bits: !v. DIFF 18446744073709551615 (lane_bits 0 v 0 0) = lane_bits 0 (lane_equal 0 v 0 0) 0 0
proof
  intro
  have pair "nibs 16 (\i. vbyte v i = 0) + nibs 16 (\i. vbyte (lane_equal 0 v 0 0) i = 0) + 1 = pow2 (4 * 16)"
  { apply opposite_nibs; intro
    have same "lane_at 0 (lane_equal 0 v 0 0) i 0 = (if lane_at 0 v i 0 = lane_at 0 0 i 0 then DIFF 256 1 else 0)" { apply at_equal "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
    unfold_at same [look_byte, zero_byte]; rewrite [h2]
    cases "vbyte v i = 0" >> { simp [h3] } }
  have e "4 * 16 = 64" { arith }
  unfold_at pair [e, pow2_64]; unfold [lane_bits_def]; diffs; arith
qed

theorem step_neg: !e d n k count a q f R W r z c p h nf vf P.
  f p = Wide (Wsign 1 e d n) ==> WADD p 4 = q ==> pow2 e = k ==> 0 < k ==> k * count = 16 ==>
  vget r n = vall a ==>
  returns f R W (Mach (setv r d (vall (lane_sub e (lane_spread e 0 0 0) a 0))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have size "pow2 e = k" { assumption }
  have fold "!f. vnum (wput k f) = vput k f" { intro; unfold [vput_def]; rewrite [reflexive] }
  have zero "!i. vlane k 0 i = 0" { intro; unfold [vlane_def]; apply load_none; intro; apply zero_byte }
  have same "vput k (\i. if 1 = 1 \/ wtop (8 * k) (wlane k (lanes r n) i) then DIFF (pow2 (8 * k)) (wlane k (lanes r n) i) else wlane k (lanes r n) i) = lane_sub e (lane_spread e 0 0 0) a 0"
  { unfold [lane_sub_def, lane_two_def]; rewrite [size, spread_none]
    apply vput_same "k" "count" { assumption } { assumption } { intro
      have x "wlane k (lanes r n) i = vlane k a i" { apply wlane_vget >> assumption }
      have add "!y. 0 + y = y" { intro; arith }
      simp [x, zero, add] } }
  apply enter "Wide (Wsign 1 e d n)" { assumption }
  rewrite [go_def, wgo_def, wset_def, wbyte_def, size, vall_set, fold, same, pc]; assumption
qed
