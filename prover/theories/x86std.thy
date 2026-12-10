define xm (R:num -> bool) (W:num -> bool) (s:mach) (t:'t) (s1:mach) (t1:'t) = (s1 = xstep s R W /\ t1 = t);

define xarg i = if i = 0 then 7 else if i = 1 then 6 else if i = 2 then 2 else if i = 3 then 1 else i + 4;

define xkept y = (y = 3 \/ y = 5 \/ (12 <= y /\ y < 16));

define x86_conv code = conv
  (\s q. mpc s = q /\ fine (regs s) (memory s) /\ loaded code (memory s) q)
  (\s u. mpc u = load 8 (memory s) (regs s 4) /\ regs u 4 = regs s 4 + 8 /\ (!y. xkept y ==> regs u y = regs s y))
  (\s i. regs s (xarg i))
  (\u. regs u 0)
  memory
  (\R W s n. n <= regs s 4 /\ regs s 4 + 8 < WORD /\ (!q. regs s 4 <= q + n /\ q < regs s 4 + 8 ==> R q) /\
    (!q. regs s 4 <= q + n /\ q < regs s 4 ==> W q) /\ (!i. i < blen code ==> ~W (mpc s + i)))
  (\s n p. regs s 4 <= p + n /\ p < regs s 4 + 8);

theorem xm_step: !R W (G:'t -> bool) P s t. G t ==> evs (xm R W) G P (xstep s R W) t ==> evs (xm R W) G P s t
proof
  intro
  apply evs_rule2 >> { assumption
  | { unfold [canstep_def, xm_def]; exists "xstep s R W" "t"; simp }
  | { intro; unfold_at h3 [xm_def]; simp [h3, h4]; assumption } }
qed

theorem load_more: !n h a. load (n + 1) h a = h a + 256 * load n h (a + 1)
proof intro; simp [plus_one_suc, load_def] qed

theorem load8: !h a. load 8 h a = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * h (a + 7)))))))
proof
  intro
  have z "load 0 h (a + 8) = 0" { simp [load_def] }
  note t0 load_more "7" "h" "a + 0"
  have u0 "load 8 h a = h a + 256 * load 7 h (a + 1)" { simp_at t0 []; assumption }
  note t1 load_more "6" "h" "a + 1"
  have u1 "load 7 h (a + 1) = h (a + 1) + 256 * load 6 h (a + 2)" { simp_at t1 []; have e "a + 1 + 1 = a + 2" { arith }; have g "load 6 h (a + 1 + 1) = load 6 h (a + 2)" { rewrite [e] }; arith }
  note t2 load_more "5" "h" "a + 2"
  have u2 "load 6 h (a + 2) = h (a + 2) + 256 * load 5 h (a + 3)" { simp_at t2 []; have e "a + 2 + 1 = a + 3" { arith }; have g "load 5 h (a + 2 + 1) = load 5 h (a + 3)" { rewrite [e] }; arith }
  note t3 load_more "4" "h" "a + 3"
  have u3 "load 5 h (a + 3) = h (a + 3) + 256 * load 4 h (a + 4)" { simp_at t3 []; have e "a + 3 + 1 = a + 4" { arith }; have g "load 4 h (a + 3 + 1) = load 4 h (a + 4)" { rewrite [e] }; arith }
  note t4 load_more "3" "h" "a + 4"
  have u4 "load 4 h (a + 4) = h (a + 4) + 256 * load 3 h (a + 5)" { simp_at t4 []; have e "a + 4 + 1 = a + 5" { arith }; have g "load 3 h (a + 4 + 1) = load 3 h (a + 5)" { rewrite [e] }; arith }
  note t5 load_more "2" "h" "a + 5"
  have u5 "load 3 h (a + 5) = h (a + 5) + 256 * load 2 h (a + 6)" { simp_at t5 []; have e "a + 5 + 1 = a + 6" { arith }; have g "load 2 h (a + 5 + 1) = load 2 h (a + 6)" { rewrite [e] }; arith }
  note t6 load_more "1" "h" "a + 6"
  have u6 "load 2 h (a + 6) = h (a + 6) + 256 * load 1 h (a + 7)" { simp_at t6 []; have e "a + 6 + 1 = a + 7" { arith }; have g "load 1 h (a + 6 + 1) = load 1 h (a + 7)" { rewrite [e] }; arith }
  note t7 load_more "0" "h" "a + 7"
  have u7 "load 1 h (a + 7) = h (a + 7) + 256 * load 0 h (a + 8)" { simp_at t7 []; have e "a + 7 + 1 = a + 8" { arith }; have g "load 0 h (a + 7 + 1) = load 0 h (a + 8)" { rewrite [e] }; arith }
  rewrite [u0, u1, u2, u3, u4, u5, u6, u7, z]
  arith
qed

theorem xkept_not: !y. xkept y ==> ~(y = 4) /\ ~(y = 0)
proof
  intro
  have a "~xkept 4" { simp [xkept_def] }
  have b "~xkept 0" { simp [xkept_def] }
  split
  { intro; have c "xkept 4" { have d "xkept y" { assumption }; simp_at d [h2]; assumption }; absurd }
  { intro; have c "xkept 0" { have d "xkept y" { assumption }; simp_at d [h2]; assumption }; absurd }
qed

theorem xkept_upd: !(r:num -> num) a b y. xkept y ==> (if y = 4 then a else if y = 0 then b else r y) = r y
proof
  intro
  have kn "~(y = 4) /\ ~(y = 0)" { apply xkept_not; assumption }
  have n4 "~(y = 4)" { cases kn; assumption }
  have n0 "~(y = 0)" { cases kn; assumption }
  simp [n4, n0]
qed
