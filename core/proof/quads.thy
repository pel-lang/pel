define quad (r:num -> num) t = \j. vw4 (lanes r t) j;

theorem quad_apart: !(r:num -> num) t. dget r t = quad r t 0 + 4294967296 * quad r t 1 /\ hget r t = quad r t 2 + 4294967296 * quad r t 3
proof intro; unfold [dget_def, hget_def, quad_def, vw4_def]; have sum "!(a:num) b c d e f g h. a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * h)))))) = a + 256 * (b + 256 * (c + 256 * d)) + 4294967296 * (e + 256 * (f + 256 * (g + 256 * h)))" { intro; arith }; split >> { apply sum } qed

theorem quad_load: !(k:num -> num) t h a. (!j. j < 16 ==> k (64 + 16 * t + j) = h (a + j)) ==> (!j. j < 16 ==> h (a + j) < 256) ==>
  !j. j < 4 ==> quad k t j = load 4 h (a + 4 * j)
proof
  intro; unfold [quad_def, vw4_def, lanes_def, slice_def]
  have each "!i. i < 16 ==> MOD (k (64 + 16 * t + i)) 256 = h (a + i)" { intro; have e "k (64 + 16 * t + i) = h (a + i)" { apply h1; assumption }; have s "h (a + i) < 256" { apply h2; assumption }; rewrite [e]; arith }
  have a0 "MOD (k (64 + 16 * t + 4 * j)) 256 = h (a + 4 * j)" { apply each; arith }
  have a1 "MOD (k (64 + 16 * t + (4 * j + 1))) 256 = h (a + (4 * j + 1))" { apply each; arith }
  have a2 "MOD (k (64 + 16 * t + (4 * j + 2))) 256 = h (a + (4 * j + 2))" { apply each; arith }
  have a3 "MOD (k (64 + 16 * t + (4 * j + 3))) 256 = h (a + (4 * j + 3))" { apply each; arith }
  have p1 "a + 4 * j + 1 = a + (4 * j + 1)" { arith }
  have p2 "a + 4 * j + 2 = a + (4 * j + 2)" { arith }
  have p3 "a + 4 * j + 3 = a + (4 * j + 3)" { arith }
  rewrite [a0, a1, a2, a3, spread4, p1, p2, p3]
qed

theorem quad_add: !(r:num -> num) d n m j. j < 4 ==>
  quad (setv r d (\i. vb4 (MOD (vw4 (lanes r n) (DIV i 4) + vw4 (lanes r m) (DIV i 4)) 4294967296) i)) d j = MOD (quad r n j + quad r m j) 4294967296
proof
  intro; unfold [quad_def]
  have lift "setv r d (\i. vb4 (MOD (vw4 (lanes r n) (DIV i 4) + vw4 (lanes r m) (DIV i 4)) 4294967296) i) = setv r d (vquad (MOD (vw4 (lanes r n) 0 + vw4 (lanes r m) 0) 4294967296) (MOD (vw4 (lanes r n) 1 + vw4 (lanes r m) 1) 4294967296) (MOD (vw4 (lanes r n) 2 + vw4 (lanes r m) 2) 4294967296) (MOD (vw4 (lanes r n) 3 + vw4 (lanes r m) 3) 4294967296))"
  { note g vquad_lift "r" "d" "\j. MOD (vw4 (lanes r n) j + vw4 (lanes r m) j) 4294967296"; assumption }
  note same vw4_same "r" "d" "MOD (vw4 (lanes r n) 0 + vw4 (lanes r m) 0) 4294967296" "MOD (vw4 (lanes r n) 1 + vw4 (lanes r m) 1) 4294967296" "MOD (vw4 (lanes r n) 2 + vw4 (lanes r m) 2) 4294967296" "MOD (vw4 (lanes r n) 3 + vw4 (lanes r m) 3) 4294967296"
  have c "j = 0 \/ j = 1 \/ j = 2 \/ j = 3" { arith }
  rewrite [lift]
  cases c
  { have e "j = 0" { assumption }; rewrite [e, same, mod_mod32] }
  { have e "j = 1" { assumption }; rewrite [e, same, mod_mod32] }
  { have e "j = 2" { assumption }; rewrite [e, same, mod_mod32] }
  { have e "j = 3" { assumption }; rewrite [e, same, mod_mod32] }
qed

theorem store_four: !n h a v. store (SUC (SUC (SUC (SUC n)))) h a v = store n (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 1 + 1) (MOD (DIV (DIV v 256) 256) 256)) (a + 1 + 1 + 1) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 1 + 1 + 1 + 1) (DIV (DIV (DIV (DIV v 256) 256) 256) 256)
proof intro; rewrite [store_def] qed

theorem store_apart: !h a x y. x < 4294967296 ==> y < 4294967296 ==> store 8 h a (x + 4294967296 * y) = store 4 (store 4 h a x) (a + 4) y
proof
  intro
  have b0 "MOD (x + 4294967296 * y) 256 = MOD x 256" { arith }
  have d0 "DIV (x + 4294967296 * y) 256 = DIV x 256 + 16777216 * y" { arith }
  have b1 "MOD (DIV x 256 + 16777216 * y) 256 = MOD (DIV x 256) 256" { arith }
  have d1 "DIV (DIV x 256 + 16777216 * y) 256 = DIV (DIV x 256) 256 + 65536 * y" { arith }
  have b2 "MOD (DIV (DIV x 256) 256 + 65536 * y) 256 = MOD (DIV (DIV x 256) 256) 256" { arith }
  have d2 "DIV (DIV (DIV x 256) 256 + 65536 * y) 256 = DIV (DIV (DIV x 256) 256) 256 + 256 * y" { arith }
  have b3 "MOD (DIV (DIV (DIV x 256) 256) 256 + 256 * y) 256 = MOD (DIV (DIV (DIV x 256) 256) 256) 256" { arith }
  have d3 "DIV (DIV (DIV (DIV x 256) 256) 256 + 256 * y) 256 = y" { arith }
  have place "a + 1 + 1 + 1 + 1 = a + 4" { arith }
  note low store_four "0" "h" "a" "x"
  note all store_four "4" "h" "a" "x + 4294967296 * y"
  unfold_at all [b0, d0, b1, d1, b2, d2, b3, d3, place]
  unfold_at low [store_def]
  rewrite [h3, h4]
qed

theorem quad_low: !(r:num -> num) d a b c e. a < 4294967296 ==> b < 4294967296 ==> dget (setv r d (vquad a b c e)) d = a + 4294967296 * b
proof intro; rewrite [dget_q]; arith qed

theorem quad_high: !(r:num -> num) d a b c e. c < 4294967296 ==> e < 4294967296 ==> hget (setv r d (vquad a b c e)) d = c + 4294967296 * e
proof intro; rewrite [hget_q]; arith qed

theorem quad_parts: !(r:num -> num) t a b c e. dget r t = a + 4294967296 * b ==> hget r t = c + 4294967296 * e ==>
  a < 4294967296 ==> b < 4294967296 ==> c < 4294967296 ==> e < 4294967296 ==>
  vw4 (lanes r t) 0 = a /\ vw4 (lanes r t) 1 = b /\ vw4 (lanes r t) 2 = c /\ vw4 (lanes r t) 3 = e
proof
  intro
  note all quad_apart "r" "t"; unfold_at all [quad_def]
  have small "!j. vw4 (lanes r t) j < 4294967296" { intro; unfold [vw4_def]; arith }
  note s0 small "0"; note s1 small "1"; note s2 small "2"; note s3 small "3"
  have low "vw4 (lanes r t) 0 + 4294967296 * vw4 (lanes r t) 1 = a + 4294967296 * b" { arith }
  have high "vw4 (lanes r t) 2 + 4294967296 * vw4 (lanes r t) 3 = c + 4294967296 * e" { arith }
  split { arith } { split { arith } { split { arith } { arith } } }
qed

theorem quad_sum_step: !d n m a0 a1 a2 a3 b0 b1 b2 b3 q f R W r z c p h nf vf P.
  f p = Vector (Vadd4 d n m) ==> WADD p 4 = q ==>
  dget r n = a0 + 4294967296 * a1 ==> hget r n = a2 + 4294967296 * a3 ==>
  dget r m = b0 + 4294967296 * b1 ==> hget r m = b2 + 4294967296 * b3 ==>
  a0 < 4294967296 /\ a1 < 4294967296 /\ a2 < 4294967296 /\ a3 < 4294967296 ==>
  b0 < 4294967296 /\ b1 < 4294967296 /\ b2 < 4294967296 /\ b3 < 4294967296 ==>
  returns f R W (Mach (setv r d (vquad (MOD (a0 + b0) 4294967296) (MOD (a1 + b1) 4294967296) (MOD (a2 + b2) 4294967296) (MOD (a3 + b3) 4294967296))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have x "vw4 (lanes r n) 0 = a0 /\ vw4 (lanes r n) 1 = a1 /\ vw4 (lanes r n) 2 = a2 /\ vw4 (lanes r n) 3 = a3" { apply quad_parts >> assumption }
  have y "vw4 (lanes r m) 0 = b0 /\ vw4 (lanes r m) 1 = b1 /\ vw4 (lanes r m) 2 = b2 /\ vw4 (lanes r m) 3 = b3" { apply quad_parts >> assumption }
  have lift "setv r d (\i. vb4 (MOD (vw4 (lanes r n) (DIV i 4) + vw4 (lanes r m) (DIV i 4)) 4294967296) i) = setv r d (vquad (MOD (vw4 (lanes r n) 0 + vw4 (lanes r m) 0) 4294967296) (MOD (vw4 (lanes r n) 1 + vw4 (lanes r m) 1) 4294967296) (MOD (vw4 (lanes r n) 2 + vw4 (lanes r m) 2) 4294967296) (MOD (vw4 (lanes r n) 3 + vw4 (lanes r m) 3) 4294967296))"
  { note g vquad_lift "r" "d" "\j. MOD (vw4 (lanes r n) j + vw4 (lanes r m) j) 4294967296"; assumption }
  apply enter "Vector (Vadd4 d n m)" { assumption }
  rewrite [go_def, vgo_def, pc, lift, x, y]; assumption
qed

theorem quad_load_step: !t n m a q f R W r z c p h nf vf P.
  f p = Vector (Vldr 16 t n m) ==> WADD p 4 = q ==> WADD (r n) (r m) = a ==> a + 16 < WORD ==>
  (!j. j < 16 ==> R (a + j)) ==> (!j. j < 16 ==> h (a + j) < 256) ==>
  returns f R W (Mach (setv r t (vquad (load 4 h a) (load 4 h (a + 4)) (load 4 h (a + 8)) (load 4 h (a + 12)))) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have base "WADD (r n) (r m) = a" { assumption }
  have each "!j. j < 16 ==> WADD a j = a + j" { intro; apply wadd_small { simp } { arith } }
  have ok "(!i. i < 16 ==> R (WADD a i)) = T" { have yes "!i. i < 16 ==> R (WADD a i)" { intro; note e each "i"; rewrite [e]; apply h5; assumption }; simp }
  have part "!k i. k + 4 <= 16 ==> i < 4 ==> MOD (DIV (load 4 h (a + k)) (pow2 (8 * i))) 256 = h (a + (k + i))"
  { intro
    have s0 "h (a + k) < 256" { apply h6; arith }
    have s1 "h (a + k + 1) < 256" { have e "a + k + 1 = a + (k + 1)" { arith }; rewrite [e]; apply h6; arith }
    have s2 "h (a + k + 2) < 256" { have e "a + k + 2 = a + (k + 2)" { arith }; rewrite [e]; apply h6; arith }
    have s3 "h (a + k + 3) < 256" { have e "a + k + 3 = a + (k + 3)" { arith }; rewrite [e]; apply h6; arith }
    have form "load 4 h (a + k) = vw4 (\j. h (a + k + j)) 0" { unfold [vw4_def]; have z "h (a + k + 0) = h (a + k)" { rewrite [add_zero] }; simp [spread4, z, byte_value, s0, s1, s2, s3] }
    note w word_part "\j. h (a + k + j)" "0" "i"
    have every "!u. u < 4 ==> h (a + k + (4 * 0 + u)) < 256" { intro; have e "a + k + (0 + u) = a + (k + u)" { arith }; have l "h (a + (k + u)) < 256" { apply h6; arith }; rewrite [e]; assumption }
    have g "MOD (DIV (vw4 (\j. h (a + k + j)) 0) (pow2 (8 * i))) 256 = h (a + k + (4 * 0 + i))" { { apply w; assumption } | { apply w; apply every } | { simp [every, w] } }
    have e "a + k + (0 + i) = a + (k + i)" { arith }
    rewrite [form, g, e] }
  have same "setv r t (\i. if i < 16 then h (WADD a i) else 0) = setv r t (vquad (load 4 h a) (load 4 h (a + 4)) (load 4 h (a + 8)) (load 4 h (a + 12)))"
  { apply setv_same; intro; note e each "i"; have in "(i < 16) = T" { simp }; have zero "a + 0 = a" { arith }
    rewrite [in, select_yes, e]; unfold [vquad_def, vb4_def]
    have low "MOD i 4 < 4" { arith }
    cases "i < 4" { have go "MOD (DIV (load 4 h (a + 0)) (pow2 (8 * MOD i 4))) 256 = h (a + (0 + MOD i 4))" { apply part { simp } { assumption } }; unfold_at go [zero]; have f "a + MOD i 4 = a + i" { arith }; simp [h10, f] }
    { cases "i < 8" { have go "MOD (DIV (load 4 h (a + 4)) (pow2 (8 * MOD i 4))) 256 = h (a + (4 + MOD i 4))" { apply part { simp } { assumption } }; have f "a + (4 + MOD i 4) = a + i" { arith }; simp [go, f] }
      { cases "i < 12" { have go "MOD (DIV (load 4 h (a + 8)) (pow2 (8 * MOD i 4))) 256 = h (a + (8 + MOD i 4))" { apply part { simp } { assumption } }; have f "a + (8 + MOD i 4) = a + i" { arith }; simp [go, f] }
        { have go "MOD (DIV (load 4 h (a + 12)) (pow2 (8 * MOD i 4))) 256 = h (a + (12 + MOD i 4))" { apply part { simp } { assumption } }; have f "a + (12 + MOD i 4) = a + i" { arith }; simp [go, f] } } } }
  apply enter "Vector (Vldr 16 t n m)" { assumption }
  rewrite [go_def, vgo_def, base, ok, select_yes, pc, same]; assumption
qed

theorem quad_first: !R a n. permits R a n ==> 16 <= n ==> permits R a 16
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def]; intro; apply h1; arith
qed

theorem store_parts: !n m h a (g:num -> num) b. (!j. g j < 256) ==> store (n + m) h a (load (n + m) g b) = store m (store n h a (load n g b)) (a + n) (load m g (b + n))
proof
  apply num_induct
  { intro; have s "0 + m = m" { arith }; have t "a + 0 = a" { arith }; have u "b + 0 = b" { arith }; rewrite [s, t, u, store_def] }
  { intro
    have s "SUC n + m = SUC (n + m)" { arith }
    have small "g b < 256" { apply h2 }
    have low "!x. MOD (g b + 256 * x) 256 = g b" { intro; arith }
    have high "!x. DIV (g b + 256 * x) 256 = x" { intro; arith }
    have p "a + SUC n = a + 1 + n" { arith }
    have q "b + SUC n = b + 1 + n" { arith }
    note step h1 "m" "UPDATE h a (g b)" "a + 1" "g" "b + 1"
    have go "store (n + m) (UPDATE h a (g b)) (a + 1) (load (n + m) g (b + 1)) = store m (store n (UPDATE h a (g b)) (a + 1) (load n g (b + 1))) (a + 1 + n) (load m g (b + 1 + n))" { apply step; assumption }
    rewrite [s, load_def, store_def, low, high, p, q]; assumption }
qed

theorem wlane_words: !f i. load 4 (\j. MOD (f j) 256) (4 * i) = vw4 f i
proof
  intro; rewrite [spread4]; unfold [vw4_def]
  have p1 "4 * i + 1 = 4 * i + 1" { arith }
  simp
qed

theorem store_quad: !h a (f:num -> num). store 16 h a (wlane 16 f 0) = store 4 (store 4 (store 4 (store 4 h a (vw4 f 0)) (a + 4) (vw4 f 1)) (a + 8) (vw4 f 2)) (a + 12) (vw4 f 3)
proof
  intro; unfold [wlane_def]
  have small "!j. MOD (f j) 256 < 256" { intro; arith }
  have e "store 16 h a (load 16 (\j. MOD (f j) 256) 0) = store 12 (store 4 h a (load 4 (\j. MOD (f j) 256) 0)) (a + 4) (load 12 (\j. MOD (f j) 256) 4)"
  { note g store_parts "4" "12" "h" "a" "\j. MOD (f j) 256" "0"; have k "4 + 12 = 16" { arith }; have z "0 + 4 = 4" { arith }; unfold_at g [k, z]; apply h1; assumption }
  have e2 "!k. store 12 k (a + 4) (load 12 (\j. MOD (f j) 256) 4) = store 8 (store 4 k (a + 4) (load 4 (\j. MOD (f j) 256) 4)) (a + 8) (load 8 (\j. MOD (f j) 256) 8)"
  { intro; note g store_parts "4" "8" "k" "a + 4" "\j. MOD (f j) 256" "4"; have k "4 + 8 = 12" { arith }; have y "a + 4 + 4 = a + 8" { arith }; have z "4 + 4 = 8" { arith }; unfold_at g [k, y, z]; apply h1; assumption }
  have e3 "!k. store 8 k (a + 8) (load 8 (\j. MOD (f j) 256) 8) = store 4 (store 4 k (a + 8) (load 4 (\j. MOD (f j) 256) 8)) (a + 12) (load 4 (\j. MOD (f j) 256) 12)"
  { intro; note g store_parts "4" "4" "k" "a + 8" "\j. MOD (f j) 256" "8"; have k "4 + 4 = 8" { arith }; have y "a + 8 + 4 = a + 12" { arith }; have z "8 + 4 = 12" { arith }; unfold_at g [k, y, z]; apply h1; assumption }
  note w wlane_words "f"
  note w0 w "0"; note w1 w "1"; note w2 w "2"; note w3 w "3"
  have m0 "4 * 0 = 0" { arith }; have m1 "4 * 1 = 4" { arith }; have m2 "4 * 2 = 8" { arith }; have m3 "4 * 3 = 12" { arith }
  unfold_at w0 [m0]; unfold_at w1 [m1]; unfold_at w2 [m2]; unfold_at w3 [m3]
  have start "16 * 0 = 0" { arith }
  rewrite [start, e, e2, e3, h1, h2, h3, h4]
qed

theorem quad_store_step: !t n m a a0 a1 a2 a3 q f R W r z c p h nf vf P.
  f p = Wide (Wqfar 0 t n m 0) ==> WADD p 4 = q ==> ~(n = 31) ==> ~(m = 31) ==> WADD (r n) (r m) = a ==> a + 16 < WORD ==>
  (!j. j < 16 ==> W (a + j)) ==>
  dget r t = a0 + 4294967296 * a1 ==> hget r t = a2 + 4294967296 * a3 ==>
  a0 < 4294967296 /\ a1 < 4294967296 /\ a2 < 4294967296 /\ a3 < 4294967296 ==>
  returns f R W (Mach r z c q (store 4 (store 4 (store 4 (store 4 h a a0) (a + 4) a1) (a + 8) a2) (a + 12) a3) nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have x "vw4 (lanes r t) 0 = a0 /\ vw4 (lanes r t) 1 = a1 /\ vw4 (lanes r t) 2 = a2 /\ vw4 (lanes r t) 3 = a3" { apply quad_parts >> assumption }
  have spot "WADD (r n) (MOD (aget 1 r m * pow2 0) WORD) = a"
  { have one "~(1 = 0)" { arith }
    have whole "MOD (MOD (MOD (r m) WORD * 1) WORD) WORD = MOD (r m) WORD" { unfold [WORD_def]; arith }
    have sum "MOD (r n + MOD (MOD (r m) WORD * 1) WORD) WORD = MOD (r n + r m) WORD" { unfold [WORD_def]; arith }
    unfold_at h5 [WADD_def]; unfold [WADD_def, aget_def, alim_def]; rewrite [pow2_zero, h4, one, select_no, sum]; assumption }
  have ok "aok W r n a 16"
  { unfold [aok_def]; split { left; assumption } { split { arith } { assumption } } }
  have zero "~(0 = 1)" { arith }
  apply enter "Wide (Wqfar 0 t n m 0)" { assumption }
  rewrite [go_def, wgo_def, wmem_def, wstore_def, zero, select_no, spot, ok, select_yes, store_quad, x, pc]; assumption
qed
