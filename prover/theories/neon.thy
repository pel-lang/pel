define only t (k:num -> num) r =
  !y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y;

define vec (r:num -> num) t f = !j. j < 16 ==> r (64 + 16 * t + j) = f j;

define eqmem (h:num -> num) x y w = !j. j < w ==> h (x + j) = h (y + j);

define allset (k:num -> num) t = !j. j < 16 ==> ~(k (64 + 16 * t + j) = 0);

theorem setv_vec: !r t f. vec (setv r t f) t f
proof
  intro; unfold [vec_def, setv_def]; intro
  apply splice_at; assumption
qed

theorem setv_only: !r t f. only t (setv r t f) r
proof
  intro; unfold [only_def, setv_def]; intro1; intro1
  apply splice_out; assumption
qed

theorem lanes_at: !r t j. lanes r t j = r (64 + 16 * t + j)
proof intro; unfold [lanes_def, slice_def]; simp qed

theorem all_lt_suc: !P n. (!j. j < n + 1 ==> P j) <=> (!j. j < n ==> P j) /\ P n
proof
  intro; split
  { intro; split { intro; apply h1; arith } { apply h1; arith } }
  { intro
    note o arith_lt_total "j" "n"
    cases o
    { apply h1; assumption }
    { have e "j = n" { arith }; rewrite [e]; assumption } }
qed

theorem all_lt_zero: !P. (!j. j < 0 ==> P j) <=> T
proof intro; simp qed

theorem min_zero: !a b. MIN a b = 0 <=> a = 0 \/ b = 0
proof
  intro; unfold [MIN_def]
  cases "a <= (b:num)"
  { have c "a <= b <=> T" { simp }
    rewrite [c, cond_true]; split
    { intro; left; assumption }
    { intro; cases h2 { assumption } { arith [arith_zero_le] } } }
  { have c "a <= b <=> F" { simp }
    have lt "b < a" { unfold_at h1 [arith_not_le]; assumption }
    rewrite [c, cond_false]; split
    { intro; right; assumption }
    { intro; cases h2 { arith [arith_zero_le] } { assumption } } }
qed

theorem all_sixteen: !P. (!j. j < 16 ==> P j) <=>
  P 0 /\ P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 /\
  P 8 /\ P 9 /\ P 10 /\ P 11 /\ P 12 /\ P 13 /\ P 14 /\ P 15
proof
  intro
  have s1 "(!j. j < 1 ==> P j) <=> (!j. j < 0 ==> P j) /\ P 0"
    { have e "0 + 1 = 1" { simp }; note t all_lt_suc "P:num -> bool" "0"; unfold_at t [e]; assumption }
  have s2 "(!j. j < 2 ==> P j) <=> (!j. j < 1 ==> P j) /\ P 1"
    { have e "1 + 1 = 2" { simp }; note t all_lt_suc "P:num -> bool" "1"; unfold_at t [e]; assumption }
  have s3 "(!j. j < 3 ==> P j) <=> (!j. j < 2 ==> P j) /\ P 2"
    { have e "2 + 1 = 3" { simp }; note t all_lt_suc "P:num -> bool" "2"; unfold_at t [e]; assumption }
  have s4 "(!j. j < 4 ==> P j) <=> (!j. j < 3 ==> P j) /\ P 3"
    { have e "3 + 1 = 4" { simp }; note t all_lt_suc "P:num -> bool" "3"; unfold_at t [e]; assumption }
  have s5 "(!j. j < 5 ==> P j) <=> (!j. j < 4 ==> P j) /\ P 4"
    { have e "4 + 1 = 5" { simp }; note t all_lt_suc "P:num -> bool" "4"; unfold_at t [e]; assumption }
  have s6 "(!j. j < 6 ==> P j) <=> (!j. j < 5 ==> P j) /\ P 5"
    { have e "5 + 1 = 6" { simp }; note t all_lt_suc "P:num -> bool" "5"; unfold_at t [e]; assumption }
  have s7 "(!j. j < 7 ==> P j) <=> (!j. j < 6 ==> P j) /\ P 6"
    { have e "6 + 1 = 7" { simp }; note t all_lt_suc "P:num -> bool" "6"; unfold_at t [e]; assumption }
  have s8 "(!j. j < 8 ==> P j) <=> (!j. j < 7 ==> P j) /\ P 7"
    { have e "7 + 1 = 8" { simp }; note t all_lt_suc "P:num -> bool" "7"; unfold_at t [e]; assumption }
  have s9 "(!j. j < 9 ==> P j) <=> (!j. j < 8 ==> P j) /\ P 8"
    { have e "8 + 1 = 9" { simp }; note t all_lt_suc "P:num -> bool" "8"; unfold_at t [e]; assumption }
  have s10 "(!j. j < 10 ==> P j) <=> (!j. j < 9 ==> P j) /\ P 9"
    { have e "9 + 1 = 10" { simp }; note t all_lt_suc "P:num -> bool" "9"; unfold_at t [e]; assumption }
  have s11 "(!j. j < 11 ==> P j) <=> (!j. j < 10 ==> P j) /\ P 10"
    { have e "10 + 1 = 11" { simp }; note t all_lt_suc "P:num -> bool" "10"; unfold_at t [e]; assumption }
  have s12 "(!j. j < 12 ==> P j) <=> (!j. j < 11 ==> P j) /\ P 11"
    { have e "11 + 1 = 12" { simp }; note t all_lt_suc "P:num -> bool" "11"; unfold_at t [e]; assumption }
  have s13 "(!j. j < 13 ==> P j) <=> (!j. j < 12 ==> P j) /\ P 12"
    { have e "12 + 1 = 13" { simp }; note t all_lt_suc "P:num -> bool" "12"; unfold_at t [e]; assumption }
  have s14 "(!j. j < 14 ==> P j) <=> (!j. j < 13 ==> P j) /\ P 13"
    { have e "13 + 1 = 14" { simp }; note t all_lt_suc "P:num -> bool" "13"; unfold_at t [e]; assumption }
  have s15 "(!j. j < 15 ==> P j) <=> (!j. j < 14 ==> P j) /\ P 14"
    { have e "14 + 1 = 15" { simp }; note t all_lt_suc "P:num -> bool" "14"; unfold_at t [e]; assumption }
  have s16 "(!j. j < 16 ==> P j) <=> (!j. j < 15 ==> P j) /\ P 15"
    { have e "15 + 1 = 16" { simp }; note t all_lt_suc "P:num -> bool" "15"; unfold_at t [e]; assumption }
  rewrite [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, all_lt_zero]
  split >> intro >> conjs >> assumption | simp
qed

theorem minv_zero: !f. ~(MINV f = 0) <=> (!j. j < 16 ==> ~(f j = 0))
proof
  intro
  note s all_sixteen "\j. ~((f:num -> num) j = 0)"
  rewrite [s, MINV_def, min_zero, nnf_not_or]
qed

theorem vldr_step: !f R W w t n m r z c p h nf vf.
  f p = Vector (Vldr w t n m) /\ p + 4 < WORD /\ r n + r m + w < WORD /\
  (!j. j < w ==> R (r n + r m + j)) ==>
  reaches f R W (Mach r z c p h nf vf)
    (Mach (setv r t (\j. if j < w then h (r n + r m + j) else 0)) z c (p + 4) h nf vf)
proof
  intro
  have i1 "f p = Vector (Vldr w t n m)" { assumption }
  have pc "WADD p 4 = p + 4" { apply wadd_small { simp } { assumption } }
  have base "WADD (r n) (r m) = r n + r m" { apply wadd_small { simp } { arith } }
  have each "!j. j < w ==> WADD (r n + r m) j = r n + r m + j"
    { intro; apply wadd_small { simp } { arith } }
  have ok "(!j. j < w ==> R (WADD (r n + r m) j)) <=> T"
    { split >> intro
      { simp }
      { note e each "j"; rewrite [e]; apply h4; assumption } }
  have same "(\j. if j < w then h (WADD (r n + r m) j) else 0) = (\j. if j < w then h (r n + r m + j) else 0)"
    { ext
      cases "(x:num) < w"
      { note e each "x"; rewrite [e] }
      { have c "x < w <=> F" { simp }
        rewrite [c, cond_false] } }
  apply reaches_rule2; rewrite [step_def, i1, go_def, vgo_def, base, ok, cond_true, same, pc]
  apply reaches_rule1
qed

define vpair w t n m i =
  Cons (Vector (Vldr w t n i)) (Cons (Vector (Vldr w (t + 1) m i))
    (Cons (Vector (Vceq t t (t + 1))) Nil));

theorem vload: !f R W w t n m r z c p h nf vf.
  f p = Vector (Vldr w t n m) /\ p + 4 < WORD /\ r n + r m + w < WORD /\
  (!j. j < w ==> R (r n + r m + j)) ==>
  ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + 4) h nf vf) /\ only t k r /\
    vec k t (\j. if j < w then h (r n + r m + j) else 0)
proof
  intro
  exists "setv r t (\j. if j < w then h (r n + r m + j) else 0)"; conjs
  { apply vldr_step >> assumption }
  { apply setv_only }
  { apply setv_vec }
qed

theorem vop: !f R W v d g r z c p h nf vf.
  f p = Vector v /\ p + 4 < WORD /\
  vgo v R r z c p h nf vf = Mach (setv r d g) z c (WADD p 4) h nf vf ==>
  ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + 4) h nf vf) /\ only d k r /\ vec k d g
proof
  intro
  have i1 "f p = Vector v" { assumption }
  have go "vgo v R r z c p h nf vf = Mach (setv r d g) z c (WADD p 4) h nf vf" { assumption }
  have pc "WADD p 4 = p + 4" { apply wadd_small { simp } { assumption } }
  exists "setv r d g"; conjs
  { apply reaches_rule2; rewrite [step_def, i1, go_def, go, pc]
    apply reaches_rule1 }
  { apply setv_only }
  { apply setv_vec }
qed

theorem only_low: !t k r y. only t k r /\ y < 64 ==> k y = r y
proof
  intro; unfold_at h1 [only_def]; apply h1; intro; arith
qed

theorem only_out: !t k r y. only t k r /\ ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y
proof intro; unfold_at h1 [only_def]; apply h1; assumption qed

theorem same_num: !(x:num). x = x <=> T
proof intro; simp qed

theorem only_lane: !t k r u j. only t k r /\ ~(u = t) /\ j < 16 ==>
  k (64 + 16 * u + j) = r (64 + 16 * u + j)
proof
  intro; unfold_at h1 [only_def]; apply h1; intro
  note o arith_lt_total "u" "t"
  cases o
  { arith }
  { note o2 arith_lt_total "t" "u"
    cases o2
    { arith }
    { have e "u = (t:num)" { arith }; absurd } }
qed

define both (k:num -> num) t r =
  !y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 32) ==> k y = r y;

theorem vpair_correct: !w t n m i f R W r z c p h nf vf.
  installed (vpair w t n m i) f p /\ p + 12 < WORD /\ w <= 16 /\
  n < 64 /\ m < 64 /\ i < 64 /\
  r n + r i + w < WORD /\ (!j. j < w ==> R (r n + r i + j)) /\
  r m + r i + w < WORD /\ (!j. j < w ==> R (r m + r i + j)) ==>
  ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + 12) h nf vf) /\ both k t r /\
    (allset k t <=> eqmem h (r n + r i) (r m + r i) w)
proof
  intro
  unfold_at h1 [vpair_def, installed_def]
  have i1 "f p = Vector (Vldr w t n i)" { assumption }
  have i2 "f (p + 4) = Vector (Vldr w (t + 1) m i)" { assumption }
  have i3 "f (p + 4 + 4) = Vector (Vceq t t (t + 1))" { assumption }
  obtain "?u. reaches f R W (Mach r z c p h nf vf) (Mach u z c (p + 4) h nf vf) /\ only t u r /\ vec u t (\j. if j < w then h (r n + r i + j) else 0)"
    { apply vload >> assumption | arith }
  note um only_low "t" "u" "r" "m"
  note ui only_low "t" "u" "r" "i"
  obtain "?v. reaches f R W (Mach u z c (p + 4) h nf vf) (Mach v z c (p + 4 + 4) h nf vf) /\ only (t + 1) v u /\ vec v (t + 1) (\j. if j < w then h (u m + u i + j) else 0)"
    { apply vload
      { assumption } { arith } { rewrite [um, ui]; assumption } { rewrite [um, ui]; assumption } }
  obtain "?k. reaches f R W (Mach v z c (p + 4 + 4) h nf vf) (Mach k z c (p + 4 + 4 + 4) h nf vf) /\ only t k v /\ vec k t (\j. if lanes v t j = lanes v (t + 1) j then 255 else 0)"
    { apply vop "f" "R" "W" "Vceq t t (t + 1)" { assumption } { arith } { rewrite [vgo_def] } }
  have pc "p + 4 + 4 + 4 = p + 12" { arith }
  have va "!j. j < 16 ==> v (64 + 16 * t + j) = (if j < w then h (r n + r i + j) else 0)"
    { intro
      have ne "~(t = t + 1)" { intro; arith }
      note e only_lane "t + 1" "v" "u" "t" "j"
      have a "vec u t (\j. if j < w then h (r n + r i + j) else 0)" { assumption }
      unfold_at a [vec_def]
      rewrite [e]; apply h23; assumption }
  have vb "!j. j < 16 ==> v (64 + 16 * (t + 1) + j) = (if j < w then h (r m + r i + j) else 0)"
    { intro
      have b "vec v (t + 1) (\j. if j < w then h (u m + u i + j) else 0)" { assumption }
      unfold_at b [vec_def, um, ui]
      apply h23; assumption }
  have kk "!j. j < 16 ==> k (64 + 16 * t + j) = (if v (64 + 16 * t + j) = v (64 + 16 * (t + 1) + j) then 255 else 0)"
    { have g "vec k t (\j. if lanes v t j = lanes v (t + 1) j then 255 else 0)" { assumption }
      unfold_at g [vec_def, lanes_at]; assumption }
  have big "~(255 = 0)" { simp }
  exists "k"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + 4) h nf vf" { assumption }
    apply reaches_trans "f" "R" "W" "Mach u z c (p + 4) h nf vf" "Mach v z c (p + 4 + 4) h nf vf" { assumption }
    have last "reaches f R W (Mach v z c (p + 4 + 4) h nf vf) (Mach k z c (p + 4 + 4 + 4) h nf vf)" { assumption }
    unfold_at last [pc]; assumption }
  { unfold [both_def]; intro1; intro1
    have out "~(64 + 16 * t <= y /\ y < 64 + 16 * t + 32)" { assumption }
    have n1 "~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16)"
      { intro; have b "64 + 16 * t <= y /\ y < 64 + 16 * t + 32" { split >> arith }; absurd }
    have n2 "~(64 + 16 * (t + 1) <= y /\ y < 64 + 16 * (t + 1) + 16)"
      { intro; have b "64 + 16 * t <= y /\ y < 64 + 16 * t + 32" { split >> arith }; absurd }
    note e1 only_out "t" "k" "v" "y"
    note e2 only_out "t + 1" "v" "u" "y"
    note e3 only_out "t" "u" "r" "y"
    rewrite [e1, e2, e3] }
  { unfold [allset_def, eqmem_def]; split
    { intro1; intro1; intro1
      have all "!j. j < 16 ==> ~(k (64 + 16 * t + j) = 0)" { assumption }
      have lt "j < 16" { arith }
      have jw "j < w" { assumption }
      note a va "j"; note b vb "j"; note g kk "j"; note nf all "j"
      have c "j < w <=> T" { simp }
      have g2 "k (64 + 16 * t + j) = (if h (r n + r i + j) = h (r m + r i + j) then 255 else 0)"
        { rewrite [g, a, b, c, cond_true] }
      cases "(h:num -> num) (r n + r i + j) = h (r m + r i + j)"
      { assumption }
      { have c2 "h (r n + r i + j) = h (r m + r i + j) <=> F" { simp }
        have z "k (64 + 16 * t + j) = 0" { rewrite [g2, c2, cond_false] }
        absurd } }
    { intro1; intro1; intro1
      have all "!j. j < w ==> h (r n + r i + j) = h (r m + r i + j)" { assumption }
      have lt "j < 16" { assumption }
      note a va "j"; note b vb "j"; note g kk "j"
      have z "k (64 + 16 * t + j) = 255"
        { cases "(j:num) < w"
          { note e all "j"
            rewrite [g, a, b, e, same_num, cond_true] }
          { have c "j < w <=> F" { simp }
            rewrite [g, a, b, c, cond_false, same_num, cond_true] } }
      rewrite [z]; simp } }
qed

define vkeep (k:num -> num) r = !y. y < 64 \/ 192 <= y ==> k y = r y;

define keep (k:num -> num) r = !y. y < 64 /\ ~(y = 8) \/ 192 <= y ==> k y = r y;

theorem both_vkeep: !k t r. both k t r /\ t <= 6 ==> vkeep k r
proof
  intro; unfold_at h1 [both_def]
  unfold [vkeep_def]; intro1; intro1
  have side "y < 64 \/ 192 <= y" { assumption }
  apply h1; intro
  cases side >> arith
qed

theorem vkeep_trans: !a b c. vkeep a b /\ vkeep b c ==> vkeep a c
proof
  intro; unfold_at h1 [vkeep_def]; unfold_at h2 [vkeep_def]
  unfold [vkeep_def]; intro1; intro1
  note one h1 "y"; note two h2 "y"; rewrite [one, two]
qed

theorem only_vkeep: !t k r. only t k r /\ t < 8 ==> vkeep k r
proof
  intro; unfold_at h1 [only_def]
  unfold [vkeep_def]; intro1; intro1
  have side "y < 64 \/ 192 <= y" { assumption }
  apply h1; intro
  cases side >> arith
qed

theorem vkeep_low: !k r y. vkeep k r /\ y < 64 ==> k y = r y
proof intro; unfold_at h1 [vkeep_def]; apply h1; left; assumption qed

define more t n m i = app (vpair 16 t n m i) (Cons (Vector (Vmin 0 0 t)) Nil);

theorem vpair_size: !w t n m i. size (vpair w t n m i) = 12
proof intro; simp [vpair_def] qed

theorem more_size: !t n m i. size (more t n m i) = 16
proof intro; simp [more_def, vpair_size] qed

theorem more_correct: !t n m i f R W r z c p h nf vf.
  installed (more t n m i) f p /\ p + 16 < WORD /\ 1 <= t /\ t <= 6 /\
  n < 64 /\ m < 64 /\ i < 64 /\
  r n + r i + 16 < WORD /\ (!j. j < 16 ==> R (r n + r i + j)) /\
  r m + r i + 16 < WORD /\ (!j. j < 16 ==> R (r m + r i + j)) ==>
  ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + 16) h nf vf) /\ vkeep k r /\
    (allset k 0 <=> allset r 0 /\ eqmem h (r n + r i) (r m + r i) 16)
proof
  intro
  unfold_at h1 [more_def, installed_app, vpair_size, installed_def]
  obtain "?u. reaches f R W (Mach r z c p h nf vf) (Mach u z c (p + 12) h nf vf) /\ both u t r /\ (allset u t <=> eqmem h (r n + r i) (r m + r i) 16)"
    { apply vpair_correct >> assumption | arith }
  obtain "?k. reaches f R W (Mach u z c (p + 12) h nf vf) (Mach k z c (p + 12 + 4) h nf vf) /\ only 0 k u /\ vec k 0 (\j. MIN (lanes u 0 j) (lanes u t j))"
    { apply vop "f" "R" "W" "Vmin 0 0 t" { assumption } { arith } { rewrite [vgo_def] } }
  have pc "p + 12 + 4 = p + 16" { arith }
  have mask "allset u t <=> eqmem h (r n + r i) (r m + r i) 16" { assumption }
  have kk "!j. j < 16 ==> k (64 + j) = MIN (u (64 + j)) (u (64 + 16 * t + j))"
    { have g "vec k 0 (\j. MIN (lanes u 0 j) (lanes u t j))" { assumption }
      unfold_at g [vec_def, lanes_at]; assumption }
  have old "!j. j < 16 ==> u (64 + j) = r (64 + j)"
    { intro
      have bb "both u t r" { assumption }
      have bs "!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 32) ==> u y = r y" { unfold_at bb [both_def]; assumption }
      apply bs; intro; arith }
  have pm "!j. j < 16 ==> (~(k (64 + j) = 0) <=> ~(r (64 + j) = 0) /\ ~(u (64 + 16 * t + j) = 0))"
    { intro; note a kk "j"; note b old "j"; rewrite [a, b, min_zero, nnf_not_or] }
  exists "k"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + 12) h nf vf" { assumption }
    have last "reaches f R W (Mach u z c (p + 12) h nf vf) (Mach k z c (p + 12 + 4) h nf vf)" { assumption }
    unfold_at last [pc]; assumption }
  { apply vkeep_trans "k" "u" "r"
    { apply only_vkeep "0" { assumption } { simp } }
    { apply both_vkeep "u" "t" >> assumption } }
  { have back "eqmem h (r n + r i) (r m + r i) 16 <=> allset u t" { rewrite [mask] }
    rewrite [back]
    unfold [allset_def]; split
    { intro1; conjs >> intro1 >> intro1
      { note a h19 "j"; note p1 pm "j"; unfold_at a [p1]; assumption }
      { note a h19 "j"; note p1 pm "j"; unfold_at a [p1]; assumption } }
    { intro1; intro1; intro1; note p1 pm "j"; rewrite [p1]; split
      { apply h19; assumption }
      { apply h20; assumption } } }
qed

define finish = Cons (Vector (Vminv 0 0)) (Cons (Vector (Vmov 8 0)) Nil);

theorem finish_correct: !f R W r z c p h nf vf.
  installed finish f p /\ p + 8 < WORD ==>
  ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + 8) h nf vf) /\
    (k 8 = 0 <=> ~allset r 0) /\ keep k r
proof
  intro
  unfold_at h1 [finish_def, installed_def]
  obtain "?u. reaches f R W (Mach r z c p h nf vf) (Mach u z c (p + 4) h nf vf) /\ only 0 u r /\ vec u 0 (\j. if j = 0 then MINV (lanes r 0) else 0)"
    { apply vop "f" "R" "W" "Vminv 0 0" { assumption } { arith } { rewrite [vgo_def] } }
  have i2 "f (p + 4) = Vector (Vmov 8 0)" { assumption }
  have pc "WADD (p + 4) 4 = p + 8" { apply wadd_small { arith } { assumption } }
  have first "lanes u 0 0 = MINV (lanes r 0)"
    { have g "vec u 0 (\j. if j = 0 then MINV (lanes r 0) else 0)" { assumption }
      have g2 "!j. j < 16 ==> u (64 + j) = (if j = 0 then MINV (lanes r 0) else 0)"
        { unfold_at g [vec_def]; assumption }
      have small "0 < 16" { simp }
      note e g2 "0"
      simp_at e
      unfold [lanes_at]; simp }
  exists "UPDATE u 8 (MINV (lanes r 0))"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + 4) h nf vf" { assumption }
    apply reaches_rule2; rewrite [step_def, i2, go_def, vgo_def, first, pc]
    apply reaches_rule1 }
  { rewrite [update_at]
    note mz minv_zero "lanes r 0"
    have as2 "allset r 0 <=> ~(MINV (lanes r 0) = 0)"
      { rewrite [mz]; unfold [allset_def, lanes_at]; simp }
    rewrite [as2, not_not] }
  { unfold [keep_def]; intro1; intro1
    have side "y < 64 /\ ~(y = 8) \/ 192 <= y" { assumption }
    have ne "~(y = 8)" { cases side { assumption } { intro; arith } }
    have out "~(64 + 16 * 0 <= y /\ y < 64 + 16 * 0 + 16)" { intro; cases side >> arith }
    note e1 update_same "u" "8" "MINV (lanes r 0)" "y"
    note e2 only_out "0" "u" "r" "y"
    rewrite [e1, e2] }
qed

define small w i = app (vpair w 0 0 2 i) finish;

define big i = app (vpair 16 0 0 2 i)
  (app (more 2 11 14 i) (app (more 4 12 15 i) (app (more 6 13 7 i) finish)));

define canread R (a:num) b n =
  a + n < WORD /\ b + n < WORD /\ (!j. j < n ==> R (a + j)) /\ (!j. j < n ==> R (b + j));

define tests blk K P f R W h a b n =
  !i r z c p nf vf. (i = 4 \/ i = 5) /\ installed (blk i) f p /\ p + size (blk i) < WORD /\
    P r /\ r i + K <= n ==>
    ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + size (blk i)) h nf vf) /\
      (k 8 = 0 <=> ~eqmem h (a + r i) (b + r i) K) /\ keep k r;

theorem small_size: !w i. size (small w i) = 20
proof intro; simp [small_def, vpair_size, finish_def] qed

theorem big_size: !i. size (big i) = 68
proof intro; simp [big_def, vpair_size, more_size, finish_def] qed

theorem keep_vkeep: !k u r. keep k u /\ vkeep u r ==> keep k r
proof
  intro; unfold_at h1 [keep_def]; unfold_at h2 [vkeep_def]
  unfold [keep_def]; intro1; intro1
  have side "y < 64 /\ ~(y = 8) \/ 192 <= y" { assumption }
  note one h1 "y"
  have s2 "y < 64 \/ 192 <= y" { cases side { left; assumption } { right; assumption } }
  note two h2 "y"
  rewrite [one, two]
qed

theorem read_at: !R a b n o w. canread R a b n /\ o + w <= n ==>
  a + o + w < WORD /\ b + o + w < WORD /\
  (!j. j < w ==> R (a + o + j)) /\ (!j. j < w ==> R (b + o + j))
proof
  intro; unfold_at h1 [canread_def]; conjs
  { arith }
  { arith }
  { intro; have l "o + j < n" { arith }; note x h4 "o + j"; unfold [add_assoc]; assumption }
  { intro; have l "o + j < n" { arith }; note x h5 "o + j"; unfold [add_assoc]; assumption }
qed

theorem small_tests: !w f R W h a b n.
  w <= 16 /\ canread R a b n ==>
  tests (small w) w (\r. r 0 = a /\ r 2 = b) f R W h a b n
proof
  intro
  unfold [tests_def, small_size]; intro
  have low "i < 64" { cases h3 >> arith }
  unfold_at h4 [small_def, installed_app, vpair_size]
  have r0 "(r:num -> num) 0 = a" { assumption }
  have r2 "(r:num -> num) 2 = b" { assumption }
  note rd read_at "R" "a" "b" "n" "(r:num -> num) i" "w"
  obtain "?u. reaches f R W (Mach r z c p h nf vf) (Mach u z c (p + 12) h nf vf) /\ both u 0 r /\ (allset u 0 <=> eqmem h (r 0 + r i) (r 2 + r i) w)"
    { apply vpair_correct "w" "0" "0" "2" "i"
      { assumption } { arith } { assumption } { simp } { simp } { assumption }
      { rewrite [r0]; simp } { rewrite [r0]; simp } { rewrite [r2]; simp } { rewrite [r2]; simp } }
  obtain "?k. reaches f R W (Mach u z c (p + 12) h nf vf) (Mach k z c (p + 12 + 8) h nf vf) /\ (k 8 = 0 <=> ~allset u 0) /\ keep k u"
    { apply finish_correct >> assumption | arith }
  have mask "allset u 0 <=> eqmem h (r 0 + r i) (r 2 + r i) w" { assumption }
  have fin "k 8 = 0 <=> ~allset u 0" { assumption }
  have pc "p + 12 + 8 = p + 20" { arith }
  exists "k"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + 12) h nf vf" { assumption }
    have last "reaches f R W (Mach u z c (p + 12) h nf vf) (Mach k z c (p + 12 + 8) h nf vf)" { assumption }
    unfold_at last [pc]; assumption }
  { rewrite [fin, mask, r0, r2] }
  { apply keep_vkeep "k" "u" "r" { assumption } { apply both_vkeep "u" "0" { assumption } { simp } } }
qed

theorem eqmem_add: !h x y v w. eqmem h x y (v + w) <=>
  eqmem h x y v /\ eqmem h (x + v) (y + v) w
proof
  intro; unfold [eqmem_def]; split
  { intro1; split >> intro
    { apply h1; arith }
    { have l "v + j < v + w" { arith }
      note e h1 "v + j"; rewrite [add_assoc]; assumption } }
  { intro
    note o arith_lt_total "j" "v"
    cases o
    { apply h1; assumption }
    { note d diff_spec "j" "v"
      have l "DIFF j v < w" { arith }
      note e h2 "DIFF j v"
      have back "v + DIFF j v = j" { arith }
      unfold_at e [add_assoc, back]; assumption } }
qed

define pointers a b (r:num -> num) =
  r 0 = a /\ r 2 = b /\ r 11 = a + 16 /\ r 12 = a + 32 /\ r 13 = a + 48 /\
  r 14 = b + 16 /\ r 15 = b + 32 /\ r 7 = b + 48;

theorem pointers_vkeep: !a b k r. pointers a b r /\ vkeep k r ==> pointers a b k
proof
  intro; unfold_at h1 [pointers_def]; unfold_at h2 [vkeep_def]
  have e "!y. y < 64 ==> k y = r y" { intro; apply h2; left; assumption }
  have s "0 < 64 /\ 2 < 64 /\ 7 < 64 /\ 11 < 64 /\ 12 < 64 /\ 13 < 64 /\ 14 < 64 /\ 15 < 64" { simp }
  note e0 e "0"; note e2 e "2"; note e7 e "7"; note e11 e "11"
  note e12 e "12"; note e13 e "13"; note e14 e "14"; note e15 e "15"
  unfold [pointers_def]
  simp
qed

theorem read_chunk: !R a b n o x y w. canread R a b n /\ o + w <= n /\ x = a + o /\ y = b + o ==>
  x + w < WORD /\ (!j. j < w ==> R (x + j)) /\ y + w < WORD /\ (!j. j < w ==> R (y + j))
proof
  intro
  note rd read_at "R" "a" "b" "n" "o" "w"
  rewrite [h3, h4]
  simp
qed

theorem more_chunk: !R a b n o t v m i f W r z c p h nf vf.
  canread R a b n /\ o + 16 <= n /\ r v + r i = a + o /\ r m + r i = b + o /\
  installed (more t v m i) f p /\ p + 16 < WORD /\ 1 <= t /\ t <= 6 /\
  v < 64 /\ m < 64 /\ i < 64 ==>
  ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + 16) h nf vf) /\ vkeep k r /\
    (allset k 0 <=> allset r 0 /\ eqmem h (a + o) (b + o) 16)
proof
  intro
  have ea "r v + r i = a + o" { assumption }
  have eb "r m + r i = b + o" { assumption }
  note rd read_chunk "R" "a" "b" "n" "o" "a + o" "b + o" "16"
  note go more_correct "t" "v" "m" "i" "f" "R" "W" "r" "z" "c" "p" "h" "nf" "vf"
  unfold_at go [ea, eb]
  apply h12 >> assumption | simp
qed

theorem big_tests: !f R W h a b n.
  canread R a b n ==> tests big 64 (pointers a b) f R W h a b n
proof
  intro
  unfold [tests_def, big_size]; intro
  have low "i < 64" { cases h2 >> arith }
  have ptr "pointers a b r" { assumption }
  have r0 "(r:num -> num) 0 = a" { unfold_at ptr [pointers_def]; assumption }
  have r2 "(r:num -> num) 2 = b" { unfold_at ptr [pointers_def]; assumption }
  unfold_at h3 [big_def, installed_app, vpair_size, more_size]
  have fits "r i + 64 <= (n:num)" { assumption }
  have f0 "r i + 16 <= (n:num)" { arith }
  note rd read_at "R" "a" "b" "n" "(r:num -> num) i" "16"
  have ptrs "!k. vkeep k r ==> pointers a b k" { intro; apply pointers_vkeep "a" "b" "k" "r" >> assumption }
  obtain "?u. reaches f R W (Mach r z c p h nf vf) (Mach u z c (p + 12) h nf vf) /\ both u 0 r /\ (allset u 0 <=> eqmem h (r 0 + r i) (r 2 + r i) 16)"
    { apply vpair_correct "16" "0" "0" "2" "i"
      { assumption } { arith } { simp } { simp } { simp } { assumption }
      { rewrite [r0]; simp } { rewrite [r0]; simp } { rewrite [r2]; simp } { rewrite [r2]; simp } }
  have ku "vkeep u r" { apply both_vkeep "u" "0" { assumption } { simp } }
  note ptr_u ptrs "u"
  note low_u vkeep_low "u" "r" "i"
  have pa_u "u 11 = a + 16" { have t "pointers a b u" { assumption }; unfold_at t [pointers_def]; assumption }
  have pb_u "u 14 = b + 16" { have t "pointers a b u" { assumption }; unfold_at t [pointers_def]; assumption }
  obtain "?v. reaches f R W (Mach u z c (p + 12) h nf vf) (Mach v z c (p + 12 + 16) h nf vf) /\ vkeep v u /\ (allset v 0 <=> allset u 0 /\ eqmem h (a + (r i + 16)) (b + (r i + 16)) 16)"
    { apply more_chunk "R" "a" "b" "n" "(r:num -> num) i + 16" "2" "11" "14" "i"
      { assumption } { arith } { arith } { arith } { assumption } { arith }
      { simp } { simp } { simp } { simp } { assumption } }
  have kv "vkeep v r" { apply vkeep_trans "v" "u" "r" >> assumption }
  have mv "allset v 0 <=> allset u 0 /\ eqmem h (a + (r i + 16)) (b + (r i + 16)) 16" { assumption }
  note ptr_v ptrs "v"
  note low_v vkeep_low "v" "r" "i"
  have pa_v "v 12 = a + 32" { have t "pointers a b v" { assumption }; unfold_at t [pointers_def]; assumption }
  have pb_v "v 15 = b + 32" { have t "pointers a b v" { assumption }; unfold_at t [pointers_def]; assumption }
  obtain "?x. reaches f R W (Mach v z c (p + 12 + 16) h nf vf) (Mach x z c (p + 12 + 16 + 16) h nf vf) /\ vkeep x v /\ (allset x 0 <=> allset v 0 /\ eqmem h (a + (r i + 32)) (b + (r i + 32)) 16)"
    { apply more_chunk "R" "a" "b" "n" "(r:num -> num) i + 32" "4" "12" "15" "i"
      { assumption } { arith } { arith } { arith } { assumption } { arith }
      { simp } { simp } { simp } { simp } { assumption } }
  have kx "vkeep x r" { apply vkeep_trans "x" "v" "r" >> assumption }
  have mx "allset x 0 <=> allset v 0 /\ eqmem h (a + (r i + 32)) (b + (r i + 32)) 16" { assumption }
  note ptr_x ptrs "x"
  note low_x vkeep_low "x" "r" "i"
  have pa_x "x 13 = a + 48" { have t "pointers a b x" { assumption }; unfold_at t [pointers_def]; assumption }
  have pb_x "x 7 = b + 48" { have t "pointers a b x" { assumption }; unfold_at t [pointers_def]; assumption }
  obtain "?y. reaches f R W (Mach x z c (p + 12 + 16 + 16) h nf vf) (Mach y z c (p + 12 + 16 + 16 + 16) h nf vf) /\ vkeep y x /\ (allset y 0 <=> allset x 0 /\ eqmem h (a + (r i + 48)) (b + (r i + 48)) 16)"
    { apply more_chunk "R" "a" "b" "n" "(r:num -> num) i + 48" "6" "13" "7" "i"
      { assumption } { arith } { arith } { arith } { assumption } { arith }
      { simp } { simp } { simp } { simp } { assumption } }
  have ky "vkeep y r" { apply vkeep_trans "y" "x" "r" >> assumption }
  have my "allset y 0 <=> allset x 0 /\ eqmem h (a + (r i + 48)) (b + (r i + 48)) 16" { assumption }
  have mu "allset u 0 <=> eqmem h (r 0 + r i) (r 2 + r i) 16" { assumption }
  obtain "?k. reaches f R W (Mach y z c (p + 12 + 16 + 16 + 16) h nf vf) (Mach k z c (p + 12 + 16 + 16 + 16 + 8) h nf vf) /\ (k 8 = 0 <=> ~allset y 0) /\ keep k y"
    { apply finish_correct >> assumption | arith }
  have fin "k 8 = 0 <=> ~allset y 0" { assumption }
  have pc "p + 12 + 16 + 16 + 16 + 8 = p + 68" { arith }
  have s1 "eqmem h (a + r i) (b + r i) 64 <=> eqmem h (a + r i) (b + r i) 48 /\ eqmem h (a + (r i + 48)) (b + (r i + 48)) 16"
    { have e "48 + 16 = 64" { simp }
      note t eqmem_add "h" "a + r (i:num)" "b + r (i:num)" "48" "16"; unfold_at t [e, add_assoc]; assumption }
  have s2 "eqmem h (a + r i) (b + r i) 48 <=> eqmem h (a + r i) (b + r i) 32 /\ eqmem h (a + (r i + 32)) (b + (r i + 32)) 16"
    { have e "32 + 16 = 48" { simp }
      note t eqmem_add "h" "a + r (i:num)" "b + r (i:num)" "32" "16"; unfold_at t [e, add_assoc]; assumption }
  have s3 "eqmem h (a + r i) (b + r i) 32 <=> eqmem h (a + r i) (b + r i) 16 /\ eqmem h (a + (r i + 16)) (b + (r i + 16)) 16"
    { have e "16 + 16 = 32" { simp }
      note t eqmem_add "h" "a + r (i:num)" "b + r (i:num)" "16" "16"; unfold_at t [e, add_assoc]; assumption }
  exists "k"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + 12) h nf vf" { assumption }
    apply reaches_trans "f" "R" "W" "Mach u z c (p + 12) h nf vf" "Mach v z c (p + 12 + 16) h nf vf" { assumption }
    apply reaches_trans "f" "R" "W" "Mach v z c (p + 12 + 16) h nf vf" "Mach x z c (p + 12 + 16 + 16) h nf vf" { assumption }
    apply reaches_trans "f" "R" "W" "Mach x z c (p + 12 + 16 + 16) h nf vf" "Mach y z c (p + 12 + 16 + 16 + 16) h nf vf" { assumption }
    have last "reaches f R W (Mach y z c (p + 12 + 16 + 16 + 16) h nf vf) (Mach k z c (p + 12 + 16 + 16 + 16 + 8) h nf vf)" { assumption }
    unfold_at last [pc]; assumption }
  { rewrite [fin, my, mx, mv, mu, r0, r2, s1, s2, s3] }
  { apply keep_vkeep "k" "y" "r" >> assumption }
qed

define stable (P:(num -> num) -> bool) =
  !r k. P r /\ (!y. y < 64 /\ ~(y = 4) /\ ~(y = 8) ==> k y = r y) ==> P k;

theorem eqmem_take: !h a b v w. eqmem h a b w /\ v <= w ==> eqmem h a b v
proof
  intro; unfold_at h1 [eqmem_def]; unfold [eqmem_def]; intro
  apply h1; arith
qed

theorem eqmem_drop: !h a b o v w. eqmem h a b w /\ o + v <= w ==> eqmem h (a + o) (b + o) v
proof
  intro; unfold_at h1 [eqmem_def]; unfold [eqmem_def]; intro
  have l "o + j < w" { arith }
  note e h1 "o + j"
  unfold [add_assoc]; assumption
qed

theorem eqmem_cover: !h a b o w v n. eqmem h a b o /\ eqmem h (a + w) (b + w) v /\
  w <= o /\ w + v = n ==> eqmem h a b n
proof
  intro
  have back "w + v = n" { assumption }
  note t eqmem_take "h" "a" "b" "w" "o"
  note s eqmem_add "h" "a" "b" "w" "v"
  unfold_at s [back]
  rewrite [h5]; split >> assumption
qed

theorem abi_trans: !a b c. abi a b /\ abi b c ==> abi a c
proof
  intro; unfold_at h1 [abi_def]; unfold_at h2 [abi_def]
  unfold [abi_def]; intro1; intro1
  note one h1 "y"; note two h2 "y"; rewrite [one, two]
qed

theorem abi_refl: !a. abi a a
proof intro; unfold [abi_def]; intro; simp qed

theorem abi_update: !k x v. x < 16 ==> abi (UPDATE k x v) k
proof
  intro; unfold [abi_def]; intro1; intro1
  apply update_same; intro; cases h2 >> arith
qed

theorem keep_abi: !k r. keep k r ==> abi k r
proof
  intro; unfold_at h1 [keep_def]
  unfold [abi_def]; intro1; intro1
  apply h1
  cases h2
  { left; split { assumption } { intro; arith } }
  { right; assumption }
qed

theorem keep_low: !k r y. keep k r /\ y < 64 /\ ~(y = 8) ==> k y = r y
proof intro; unfold_at h1 [keep_def]; apply h1; left; split >> assumption qed

define loop_code blk d1 d2 f L s e =
  installed (blk 4) f L /\ installed (blk 5) f (L + s + 16) /\
  size (blk 4) = s /\ size (blk 5) = s /\
  f (L + s) = Cbz 8 d1 /\ WADD (L + s) d1 = e /\
  f (L + s + 4) = Add 4 4 10 /\
  f (L + s + 8) = Cmp 4 5 /\
  f (L + s + 12) = Blo (BACK (s + 12)) /\
  f (L + s + 16 + s) = Cbz 8 d2 /\ WADD (L + s + 16 + s) d2 = e /\
  L + s + 16 + s + 4 < WORD;

theorem run_block: !blk K P f R W h a b n i r z c p q s nf vf.
  tests blk K P f R W h a b n /\ (i = 4 \/ i = 5) /\ installed (blk i) f p /\
  size (blk i) = s /\ q = p + s /\ q < WORD /\ P r /\ r i + K <= n ==>
  ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c q h nf vf) /\
    (k 8 = 0 <=> ~eqmem h (a + r i) (b + r i) K) /\ keep k r
proof
  intro
  have sz "size (blk i) = s" { assumption }
  have qq "q = p + s" { assumption }
  have lim "q < WORD" { assumption }
  unfold_at h1 [tests_def, sz]
  unfold_at lim [qq]
  rewrite [qq]
  note t h1 "i" "r" "z" "c" "p"
  unfold_at t [sz]
  apply h10 >> assumption
qed

theorem loop_correct: !blk K P f R W h a b n d1 d2 L s e.
  tests blk K P f R W h a b n /\ stable P /\ loop_code blk d1 d2 f L s e /\
  1 <= K /\ K <= n /\ n < WORD ==>
  !g r z c nf vf. g = DIFF n (r 4) ==>
    P r /\ r 4 <= n /\ r 5 + K = n /\ r 10 = K /\ eqmem h a b (r 4) ==>
    ?k z1 c1 q nf1 vf1. reaches f R W (Mach r z c (L + s + 8) h nf vf) (Mach k z1 c1 q h nf1 vf1) /\ abi k r /\
      (if eqmem h a b n then q = L + s + 16 + s + 4 else q = e)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro1
  apply wf_induct
  intro
  have pr "P r" { assumption }
  have r5 "r 5 + K = n" { assumption }
  have r10 "r 10 = K" { assumption }
  have le "r 4 <= n" { assumption }
  have st "!r k. P r /\ (!y. y < 64 /\ ~(y = 4) /\ ~(y = 8) ==> k y = r y) ==> P k"
    { have t "stable P" { assumption }; unfold_at t [stable_def]; assumption }
  have code "loop_code blk d1 d2 f L s e" { assumption }
  unfold_at code [loop_code_def]
  have i3 "f (L + s + 8) = Cmp 4 5" { assumption }
  have i4 "f (L + s + 12) = Blo (BACK (s + 12))" { assumption }
  have i1 "f (L + s) = Cbz 8 d1" { assumption }
  have i2 "f (L + s + 4) = Add 4 4 10" { assumption }
  have i5 "f (L + s + 16 + s) = Cbz 8 d2" { assumption }
  have e1 "WADD (L + s) d1 = e" { assumption }
  have e2 "WADD (L + s + 16 + s) d2 = e" { assumption }
  have end "L + s + 16 + s + 4 < WORD" { assumption }
  have z4 "size (blk 4) = s" { assumption }
  have z5 "size (blk 5) = s" { assumption }
  have w0 "WADD (L + s) 4 = L + s + 4" { apply wadd_small { arith } { arith } }
  have w1 "WADD (L + s + 4) 4 = L + s + 8" { apply wadd_small { arith } { arith } }
  have w2 "WADD (L + s + 8) 4 = L + s + 12" { apply wadd_small { arith } { arith } }
  have w3 "WADD (L + s + 12) 4 = L + s + 16" { apply wadd_small { arith } { arith } }
  have w4 "WADD (L + s + 12) (BACK (s + 12)) = L" { apply wadd_back >> arith }
  have w5 "WADD (L + s + 16 + s) 4 = L + s + 16 + s + 4" { apply wadd_small { arith } { arith } }
  have te "tests blk K P f R W h a b n" { assumption }
  have enter "!t. reaches f R W (Mach r (r 4 = r 5) (r 5 <= r 4) (L + s + 12) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)) t ==> reaches f R W (Mach r z c (L + s + 8) h nf vf) t"
    { intro; apply reaches_rule2; rewrite [step_def, i3, go_def, w2]; assumption }
  cases "r 5 <= (r:num -> num) 4"
  { have done "r 5 <= r 4 <=> T" { simp }
    obtain "?k. reaches f R W (Mach r (r 4 = r 5) T (L + s + 16) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)) (Mach k (r 4 = r 5) T (L + s + 16 + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)) /\ (k 8 = 0 <=> ~eqmem h (a + r 5) (b + r 5) K) /\ keep k r"
      { apply run_block "blk" "K" "P" "f" "R" "W" "h" "a" "b" "n" "5" "r" "r 4 = r 5" "T" "L + s + 16" "L + s + 16 + s" "s" "aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))" "aov 1 1 (r 4) (r 5) T" >> assumption | arith | simp }
    have ka "abi k r" { apply keep_abi; assumption }
    have flag "k 8 = 0 <=> ~eqmem h (a + r 5) (b + r 5) K" { assumption }
    have there "reaches f R W (Mach r z c (L + s + 8) h nf vf) (Mach k (r 4 = r 5) T (L + s + 16 + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T))"
      { apply enter
        apply reaches_rule2; rewrite [step_def, i4, go_def, done, cond_true, w3]
        assumption }
    cases "eqmem h (a + r 5) (b + r 5) K"
    { have nf "k 8 = 0 <=> F" { rewrite [flag]; simp }
      have all "eqmem h a b n" { apply eqmem_cover "h" "a" "b" "(r:num -> num) 4" "(r:num -> num) 5" "K" >> assumption }
      have yes "eqmem h a b n <=> T" { simp }
      exists "k" "(r:num -> num) 4 = r 5" "T" "L + s + 16 + s + 4" "aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))" "aov 1 1 (r 4) (r 5) T"; conjs
      { apply reaches_trans "f" "R" "W" "Mach r z c (L + s + 8) h nf vf" "Mach k (r 4 = r 5) T (L + s + 16 + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)" { assumption }
        apply reaches_rule2; rewrite [step_def, i5, go_def, nf, cond_false, w5]
        apply reaches_rule1 }
      { assumption }
      { rewrite [yes, cond_true, same_num] } }
    { have nf "k 8 = 0 <=> T" { rewrite [flag]; simp }
      have no "~eqmem h a b n"
        { intro; note d eqmem_drop "h" "a" "b" "(r:num -> num) 5" "K" "n"
          have l "r 5 + K <= n" { arith }
          note d2 eqmem_drop "h" "a" "b" "(r:num -> num) 5" "K" "n"
          absurd }
      have nn "eqmem h a b n <=> F" { simp }
      exists "k" "(r:num -> num) 4 = r 5" "T" "e" "aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))" "aov 1 1 (r 4) (r 5) T"; conjs
      { apply reaches_trans "f" "R" "W" "Mach r z c (L + s + 8) h nf vf" "Mach k (r 4 = r 5) T (L + s + 16 + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)" { assumption }
        apply reaches_rule2; rewrite [step_def, i5, go_def, nf, cond_true, e2]
        apply reaches_rule1 }
      { assumption }
      { rewrite [nn, cond_false, same_num] } } }
  { have more_ "r 5 <= r 4 <=> F" { simp }
    have lt "r 4 < r 5" { arith }
    obtain "?k. reaches f R W (Mach r (r 4 = r 5) F L h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)) (Mach k (r 4 = r 5) F (L + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)) /\ (k 8 = 0 <=> ~eqmem h (a + r 4) (b + r 4) K) /\ keep k r"
      { apply run_block "blk" "K" "P" "f" "R" "W" "h" "a" "b" "n" "4" "r" "r 4 = r 5" "F" "L" "L + s" "s" "aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))" "aov 1 1 (r 4) (r 5) T" >> assumption | arith | simp }
    have ka "abi k r" { apply keep_abi; assumption }
    have kp "keep k r" { assumption }
    have flag "k 8 = 0 <=> ~eqmem h (a + r 4) (b + r 4) K" { assumption }
    have there "reaches f R W (Mach r z c (L + s + 8) h nf vf) (Mach k (r 4 = r 5) F (L + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T))"
      { apply enter
        apply reaches_rule2; rewrite [step_def, i4, go_def, more_, cond_false, w4]
        assumption }
    cases "eqmem h (a + r 4) (b + r 4) K"
    { have nf "k 8 = 0 <=> F" { rewrite [flag]; simp }
      have k4 "(k:num -> num) 4 = r 4" { apply keep_low >> assumption | simp }
      have k5 "(k:num -> num) 5 = r 5" { apply keep_low >> assumption | simp }
      have k10 "(k:num -> num) 10 = r 10" { apply keep_low >> assumption | simp }
      have sum "WADD (k 4) (k 10) = r 4 + K" { rewrite [k4, k10, r10]; apply wadd_small { simp } { arith } }
      note g eqmem_add "h" "a" "b" "(r:num -> num) 4" "K"
      have eq2 "eqmem h a b (r 4 + K)" { rewrite [g]; split >> assumption }
      have pk "P (UPDATE k 4 (r 4 + K))"
        { apply st "r"
          { assumption }
          { intro1; intro1
            have ne4 "~(y = 4)" { assumption }
            note u4 update_same "k" "4" "(r:num -> num) 4 + K" "y"
            note ky keep_low "k" "r" "y"
            rewrite [u4, ky] } }
      have at4 "UPDATE k 4 (r 4 + K) 4 = r 4 + K" { simp }
      have at5 "UPDATE k 4 (r 4 + K) 5 = k 5" { apply update_same; simp }
      have at10 "UPDATE k 4 (r 4 + K) 10 = k 10" { apply update_same; simp }
      note d0 diff_spec "n" "(r:num -> num) 4"
      have l1 "r 4 + K <= n" { arith }
      note d1 diff_spec "n" "(r:num -> num) 4 + K"
      obtain "?m z1 c1 q nf1 vf1. reaches f R W (Mach (UPDATE k 4 (r 4 + K)) (r 4 = r 5) F (L + s + 8) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)) (Mach m z1 c1 q h nf1 vf1) /\ abi m (UPDATE k 4 (r 4 + K)) /\ (if eqmem h a b n then q = L + s + 16 + s + 4 else q = e)"
        { apply h7 "DIFF n (r 4 + K)"
          { arith }
          { rewrite [at4] }
          { assumption }
          { rewrite [at4]; assumption }
          { rewrite [at5, k5]; assumption }
          { rewrite [at10, k10]; assumption }
          { rewrite [at4]; assumption } }
      exists "m" "z1" "c1" "q" "nf1" "vf1"; conjs
      { apply reaches_trans "f" "R" "W" "Mach r z c (L + s + 8) h nf vf" "Mach k (r 4 = r 5) F (L + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)" { assumption }
        apply reaches_rule2; rewrite [step_def, i1, go_def, nf, cond_false, w0]
        apply reaches_rule2; rewrite [step_def, i2, go_def, sum, w1]
        assumption }
      { apply abi_trans "m" "UPDATE k 4 (r 4 + K)" "r" { assumption }
        { apply abi_trans "UPDATE k 4 (r 4 + K)" "k" "r" { apply abi_update; simp } { assumption } } }
      { assumption } }
    { have nf "k 8 = 0 <=> T" { rewrite [flag]; simp }
      have l "r 4 + K <= n" { arith }
      have no "~eqmem h a b n"
        { intro; note d2 eqmem_drop "h" "a" "b" "(r:num -> num) 4" "K" "n"
          absurd }
      have nn "eqmem h a b n <=> F" { simp }
      exists "k" "(r:num -> num) 4 = r 5" "F" "e" "aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))" "aov 1 1 (r 4) (r 5) T"; conjs
      { apply reaches_trans "f" "R" "W" "Mach r z c (L + s + 8) h nf vf" "Mach k (r 4 = r 5) F (L + s) h (aneg 1 (MOD (asum 1 1 (r 4) (r 5) T) (alim 1))) (aov 1 1 (r 4) (r 5) T)" { assumption }
        apply reaches_rule2; rewrite [step_def, i1, go_def, nf, cond_true, e1]
        apply reaches_rule1 }
      { assumption }
      { rewrite [nn, cond_false, same_num] } } }
qed

define scan blk K setup s v d1 d2 =
  Cons (Movz 10 K) (Cons (Cmp 1 10) (Cons (Blo (44 + v + 2 * s))
  (Cons (Subi 5 1 K) (Cons (Movz 4 0)
  (app setup (Cons (Branch (s + 12))
  (app (blk 4) (Cons (Cbz 8 d1) (Cons (Add 4 4 10) (Cons (Cmp 4 5) (Cons (Blo (BACK (s + 12)))
  (app (blk 5) (Cons (Cbz 8 d2) (Cons (Movz 0 1) (Cons Ret Nil)))))))))))))));

define sets setup v P f R W (h:num -> num) (a:num) (b:num) =
  !r z c p nf vf. installed setup f p /\ p + v < WORD /\ r 0 = a /\ r 2 = b ==>
    ?k. reaches f R W (Mach r z c p h nf vf) (Mach k z c (p + v) h nf vf) /\ P k /\ abi k r /\
      k 4 = r 4 /\ k 5 = r 5 /\ k 10 = r 10;

theorem wsub_spec: !n k. k <= n /\ n < WORD ==> WSUB n k + k = n
proof
  intro
  note d diff_spec "n" "k"
  have l "k <= WORD" { arith }
  note e diff_spec "WORD" "k"
  have m "WSUB n k = DIFF n k"
    { unfold [WSUB_def]; apply arith_mod "n + DIFF WORD k" "WORD" "1" "DIFF n k" { arith } { arith } }
  rewrite [m]; arith
qed

theorem scan_size: !blk K setup s v d1 d2.
  size setup = v /\ size (blk 4) = s /\ size (blk 5) = s ==>
  size (scan blk K setup s v d1 d2) = 52 + v + 2 * s
proof
  intro; unfold [scan_def, size_app, size_def]; rewrite [h1, h2, h3]; arith
qed

theorem scan_skip: !blk K setup s v d1 d2 f R W h p q r z c n nf vf.
  installed (scan blk K setup s v d1 d2) f p /\ q = p + 52 + v + 2 * s /\ q < WORD /\
  r 1 = n /\ n < K ==>
  ?k z1 c1 nf1 vf1. reaches f R W (Mach r z c p h nf vf) (Mach k z1 c1 q h nf1 vf1) /\ abi k r /\
    k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2
proof
  intro
  unfold_at h1 [scan_def, installed_def]
  have i1 "f p = Movz 10 K" { assumption }
  have i2 "f (p + 4) = Cmp 1 10" { assumption }
  have i3 "f (p + 4 + 4) = Blo (44 + v + 2 * s)" { assumption }
  have w1 "WADD p 4 = p + 4" { apply wadd_small { simp } { arith } }
  have w2 "WADD (p + 4) 4 = p + 4 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (p + 4 + 4) (44 + v + 2 * s) = q" { apply wadd_small { arith } { assumption } }
  have u1 "UPDATE r 10 K 1 = r 1" { apply update_same; simp }
  have flag "K <= r 1 <=> F" { have e "r 1 = (n:num)" { assumption }; rewrite [e]; have nk "~(K <= n)" { unfold [arith_not_le]; assumption }; simp }
  exists "UPDATE r 10 K" "r 1 = (K:num)" "F" "aneg 1 (MOD (asum 1 1 (r 1) K T) (alim 1))" "aov 1 1 (r 1) K T"; conjs
  { apply reaches_rule2; rewrite [step_def, i1, go_def, w1]
    apply reaches_rule2; rewrite [step_def, i2, go_def, w2, u1, update_at]
    apply reaches_rule2; rewrite [step_def, i3, go_def, flag, cond_false, w3]
    apply reaches_rule1 }
  { apply abi_update; simp }
  { apply update_same; simp }
  { apply update_same; simp }
  { apply update_same; simp }
qed

theorem scan_run: !blk K P setup s v d1 d2 f R W h a b n p e r z c nf vf.
  installed (scan blk K setup s v d1 d2) f p /\
  size setup = v /\ size (blk 4) = s /\ size (blk 5) = s /\
  tests blk K P f R W h a b n /\ stable P /\ sets setup v P f R W h a b /\
  WADD (p + 24 + v + s) d1 = e /\ WADD (p + 24 + v + s + 16 + s) d2 = e /\
  f e = Movz 0 0 /\ f (e + 4) = Ret /\ e + 4 < WORD /\
  p + 52 + v + 2 * s < WORD /\ 1 <= K /\ K <= n /\ n < WORD /\
  r 0 = a /\ r 1 = n /\ r 2 = b ==>
  ?k z1 c1 nf1 vf1. reaches f R W (Mach r z c p h nf vf) (Mach k z1 c1 (r 30) h nf1 vf1) /\ abi k r /\
    k 0 = (if eqmem h a b n then 1 else 0)
proof
  intro
  have zv "size setup = v" { assumption }
  have z4 "size (blk 4) = s" { assumption }
  have z5 "size (blk 5) = s" { assumption }
  unfold_at h1 [scan_def, installed_def, installed_app, zv, z4, z5]
  have a8 "p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 8 = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4" { arith }
  have a12 "p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 12 = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4 + 4" { arith }
  have a16 "p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 16 = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4 + 4 + 4" { arith }
  have t1 "WADD (p + 4 + 4 + 4 + 4 + 4 + v + 4 + s) d1 = e"
    { have x "p + 4 + 4 + 4 + 4 + 4 + v + 4 + s = p + 24 + v + s" { arith }; rewrite [x]; assumption }
  have t2 "WADD (p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 16 + s) d2 = e"
    { have x "p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 16 + s = p + 24 + v + s + 16 + s" { arith }; rewrite [x]; assumption }
  have code "loop_code blk d1 d2 f (p + 4 + 4 + 4 + 4 + 4 + v + 4) s e"
    { unfold [loop_code_def]; conjs
      { assumption }
      { rewrite [a16]; assumption }
      { assumption } { assumption } { assumption } { assumption } { assumption }
      { rewrite [a8]; assumption }
      { rewrite [a12]; assumption }
      { rewrite [a16]; assumption }
      { assumption }
      { arith } }
  have i1 "f p = Movz 10 K" { assumption }
  have i2 "f (p + 4) = Cmp 1 10" { assumption }
  have i3 "f (p + 4 + 4) = Blo (44 + v + 2 * s)" { assumption }
  have i4 "f (p + 4 + 4 + 4) = Subi 5 1 K" { assumption }
  have i5 "f (p + 4 + 4 + 4 + 4) = Movz 4 0" { assumption }
  have i6 "f (p + 4 + 4 + 4 + 4 + 4 + v) = Branch (s + 12)" { assumption }
  have i7 "f (p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4 + 4 + 4 + s + 4) = Movz 0 1" { assumption }
  have i8 "f (p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4 + 4 + 4 + s + 4 + 4) = Ret" { assumption }
  have i9 "f e = Movz 0 0" { assumption }
  have i10 "f (e + 4) = Ret" { assumption }
  have w1 "WADD p 4 = p + 4" { apply wadd_small { simp } { arith } }
  have w2 "WADD (p + 4) 4 = p + 4 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (p + 4 + 4) 4 = p + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
  have w4 "WADD (p + 4 + 4 + 4) 4 = p + 4 + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
  have w5 "WADD (p + 4 + 4 + 4 + 4) 4 = p + 4 + 4 + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
  have w6 "WADD (p + 4 + 4 + 4 + 4 + 4 + v) (s + 12) = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 8" { apply wadd_small { arith } { arith } }
  have w7 "WADD (p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4 + 4 + 4 + s + 4) 4 = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4 + 4 + 4 + s + 4 + 4"
    { apply wadd_small { simp } { arith } }
  have w8 "WADD e 4 = e + 4" { apply wadd_small { simp } { assumption } }
  have rn "r 1 = (n:num)" { assumption }
  have u1 "UPDATE r 10 K 1 = n" { have x "UPDATE r 10 K 1 = r 1" { apply update_same; simp }; rewrite [x, rn] }
  have ge "K <= n <=> T" { simp }
  have s0 "(UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 0 = a" { simp [UPDATE_def] }
  have s2 "(UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 2 = b" { simp [UPDATE_def] }
  have s4 "(UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 4 = 0" { simp }
  have s5 "(UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 5 = WSUB n K" { simp [UPDATE_def] }
  have s10 "(UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 10 = K" { simp [UPDATE_def] }
  have ra "abi (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) r"
    { apply abi_trans "UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0" "UPDATE (UPDATE r 10 K) 5 (WSUB n K)" "r" { apply abi_update; simp }
      { apply abi_trans "UPDATE (UPDATE r 10 K) 5 (WSUB n K)" "UPDATE r 10 K" "r" { apply abi_update; simp }
        { apply abi_update; simp } } }
  have pre "reaches f R W (Mach r z c p h nf vf) (Mach (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) (n = K) T (p + 4 + 4 + 4 + 4 + 4) h (aneg 1 (MOD (asum 1 1 n K T) (alim 1))) (aov 1 1 n K T))"
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1]
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, u1, update_at]
      apply reaches_rule2; rewrite [step_def, i3, go_def, ge, cond_true, w3]
      apply reaches_rule2; rewrite [step_def, i4, go_def, u1, w4]
      apply reaches_rule2; rewrite [step_def, i5, go_def, w5]
      apply reaches_rule1 }
  obtain "?k. reaches f R W (Mach (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) (n = K) T (p + 4 + 4 + 4 + 4 + 4) h (aneg 1 (MOD (asum 1 1 n K T) (alim 1))) (aov 1 1 n K T)) (Mach k (n = K) T (p + 4 + 4 + 4 + 4 + 4 + v) h (aneg 1 (MOD (asum 1 1 n K T) (alim 1))) (aov 1 1 n K T)) /\ P k /\ abi k (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) /\ k 4 = (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 4 /\ k 5 = (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 5 /\ k 10 = (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 10"
    { have t "sets setup v P f R W h a b" { assumption }
      unfold_at t [sets_def]
      apply h35 >> assumption | arith }
  have kr "abi k r" { apply abi_trans "k" "UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0" "r" >> assumption }
  have k4 "k 4 = 0" { have x "k 4 = (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 4" { assumption }; rewrite [x, s4] }
  have k5 "k 5 = WSUB n K" { have x "k 5 = (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 5" { assumption }; rewrite [x, s5] }
  have k10 "k 10 = K" { have x "k 10 = (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) 10" { assumption }; rewrite [x, s10] }
  note ws wsub_spec "n" "K"
  note loop loop_correct "blk" "K" "P" "f" "R" "W" "h" "a" "b" "n" "d1" "d2" "p + 4 + 4 + 4 + 4 + 4 + v + 4" "s" "e"
  obtain "?m z1 c1 q nf1 vf1. reaches f R W (Mach k (n = K) T (p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 8) h (aneg 1 (MOD (asum 1 1 n K T) (alim 1))) (aov 1 1 n K T)) (Mach m z1 c1 q h nf1 vf1) /\ abi m k /\ (if eqmem h a b n then q = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 16 + s + 4 else q = e)"
    { apply loop "DIFF n (k 4)"
      { simp }
      { assumption }
      { rewrite [k4]; apply arith_zero_le }
      { rewrite [k5]; assumption }
      { assumption }
      { rewrite [k4]; unfold [eqmem_def]; intro; note no not_lt_zero "j"; absurd } }
  have mr "abi m r" { apply abi_trans "m" "k" "r" >> assumption }
  have mb "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> m y = r y"
    { have x "abi m r" { assumption }; unfold_at x [abi_def]; assumption }
  have link "m 30 = r 30" { apply mb; left; split >> simp }
  have l1 "UPDATE m 0 1 30 = r 30" { have x "UPDATE m 0 1 30 = m 30" { apply update_same; simp }; rewrite [x, link] }
  have l0 "UPDATE m 0 0 30 = r 30" { have x "UPDATE m 0 0 30 = m 30" { apply update_same; simp }; rewrite [x, link] }
  have there "reaches f R W (Mach r z c p h nf vf) (Mach m z1 c1 q h nf1 vf1)"
    { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) (n = K) T (p + 4 + 4 + 4 + 4 + 4) h (aneg 1 (MOD (asum 1 1 n K T) (alim 1))) (aov 1 1 n K T)" { assumption }
      apply reaches_trans "f" "R" "W" "Mach (UPDATE (UPDATE (UPDATE r 10 K) 5 (WSUB n K)) 4 0) (n = K) T (p + 4 + 4 + 4 + 4 + 4) h (aneg 1 (MOD (asum 1 1 n K T) (alim 1))) (aov 1 1 n K T)" "Mach k (n = K) T (p + 4 + 4 + 4 + 4 + 4 + v) h (aneg 1 (MOD (asum 1 1 n K T) (alim 1))) (aov 1 1 n K T)" { assumption }
      apply reaches_rule2; rewrite [step_def, i6, go_def, w6]
      assumption }
  have which "if eqmem h a b n then q = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 16 + s + 4 else q = e" { assumption }
  cases "eqmem h a b n"
  { have yes "eqmem h a b n <=> T" { simp }
    have q1 "q = p + 4 + 4 + 4 + 4 + 4 + v + 4 + s + 4 + 4 + 4 + 4 + s + 4"
      { unfold_at which [yes, cond_true]; arith }
    exists "UPDATE m 0 1" "z1" "c1" "nf1" "vf1"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach m z1 c1 q h nf1 vf1" { assumption }
      rewrite [q1]
      apply reaches_rule2; rewrite [step_def, i7, go_def, w7]
      apply reaches_rule2; rewrite [step_def, i8, go_def, l1]
      apply reaches_rule1 }
    { apply abi_trans "UPDATE m 0 1" "m" "r" { apply abi_update; simp } { assumption } }
    { rewrite [yes, cond_true, update_at] } }
  { have no "eqmem h a b n <=> F" { simp }
    have q1 "q = e" { unfold_at which [no, cond_false]; assumption }
    exists "UPDATE m 0 0" "z1" "c1" "nf1" "vf1"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach m z1 c1 q h nf1 vf1" { assumption }
      rewrite [q1]
      apply reaches_rule2; rewrite [step_def, i9, go_def, w8]
      apply reaches_rule2; rewrite [step_def, i10, go_def, l0]
      apply reaches_rule1 }
    { apply abi_trans "UPDATE m 0 0" "m" "r" { apply abi_update; simp } { assumption } }
    { rewrite [no, cond_false, update_at] } }
qed

define aim =
  Cons (Addi 11 0 16) (Cons (Addi 12 0 32) (Cons (Addi 13 0 48)
  (Cons (Addi 14 2 16) (Cons (Addi 15 2 32) (Cons (Addi 7 2 48) Nil)))));

define same_neon =
  Cons (Cmp 1 3) (Cons (Bne 592)
  (app (scan big 64 aim 68 24 472 388)
  (app (scan (small 16) 16 Nil 20 0 332 296)
  (app (scan (small 8) 8 Nil 20 0 240 204)
  (app (scan (small 4) 4 Nil 20 0 148 112)
  (app (scan (small 1) 1 Nil 20 0 56 20)
  (Cons (Movz 0 1) (Cons Ret (Cons (Movz 0 0) (Cons Ret Nil))))))))));

theorem none_sets: !f R W h a b. sets Nil 0 (\r. r 0 = a /\ r 2 = b) f R W h a b
proof
  intro; unfold [sets_def]; intro
  have z "p + 0 = p" { simp }
  exists "r"; rewrite [z]; conjs
  { apply reaches_rule1 } { assumption } { assumption } { apply abi_refl }
  { simp } { simp } { simp }
qed

theorem low_stable: !a b. stable (\r. r 0 = a /\ r 2 = b)
proof
  intro; unfold [stable_def]; intro
  have e "!y. y < 64 /\ ~(y = 4) /\ ~(y = 8) ==> k y = r y" { assumption }
  have e0 "(k:num -> num) 0 = r 0" { apply e >> simp }
  have e2 "(k:num -> num) 2 = r 2" { apply e >> simp }
  rewrite [e0, e2]; split >> assumption
qed

theorem pointers_stable: !a b. stable (pointers a b)
proof
  intro; unfold [stable_def]; intro
  have e "!y. y < 64 /\ ~(y = 4) /\ ~(y = 8) ==> k y = r y" { assumption }
  unfold_at h1 [pointers_def]
  have e0 "(k:num -> num) 0 = r 0" { apply e >> simp }
  have e2 "(k:num -> num) 2 = r 2" { apply e >> simp }
  have e7 "(k:num -> num) 7 = r 7" { apply e >> simp }
  have e11 "(k:num -> num) 11 = r 11" { apply e >> simp }
  have e12 "(k:num -> num) 12 = r 12" { apply e >> simp }
  have e13 "(k:num -> num) 13 = r 13" { apply e >> simp }
  have e14 "(k:num -> num) 14 = r 14" { apply e >> simp }
  have e15 "(k:num -> num) 15 = r 15" { apply e >> simp }
  unfold [pointers_def]; rewrite [e0, e2, e7, e11, e12, e13, e14, e15]
  conjs >> assumption
qed

theorem aim_size: size aim = 24
proof simp [aim_def] qed

theorem aim_sets: !f R W h a b. a + 48 < WORD /\ b + 48 < WORD ==>
  sets aim 24 (pointers a b) f R W h a b
proof
  intro; unfold [sets_def]; intro
  unfold_at h3 [aim_def, installed_def]
  have ra "(r:num -> num) 0 = a" { assumption }
  have rb "(r:num -> num) 2 = b" { assumption }
  have w1 "WADD p 4 = p + 4" { apply wadd_small { simp } { arith } }
  have w2 "WADD (p + 4) 4 = p + 4 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (p + 4 + 4) 4 = p + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
  have w4 "WADD (p + 4 + 4 + 4) 4 = p + 4 + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
  have w5 "WADD (p + 4 + 4 + 4 + 4) 4 = p + 4 + 4 + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
  have w6 "WADD (p + 4 + 4 + 4 + 4 + 4) 4 = p + 24" { apply wadd_small { arith } { arith } }
  have sa16 "WADD a 16 = a + 16" { apply wadd_small { simp } { arith } }
  have sb16 "WADD b 16 = b + 16" { apply wadd_small { simp } { arith } }
  have sa32 "WADD a 32 = a + 32" { apply wadd_small { simp } { arith } }
  have sb32 "WADD b 32 = b + 32" { apply wadd_small { simp } { arith } }
  have sa48 "WADD a 48 = a + 48" { apply wadd_small { simp } { arith } }
  have sb48 "WADD b 48 = b + 48" { apply wadd_small { simp } { arith } }
  have r1 "UPDATE r 11 (a + 16) 0 = a" { simp [UPDATE_def] }
  have r2 "UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32) 0 = a" { simp [UPDATE_def] }
  have r3 "UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48) 2 = b" { simp [UPDATE_def] }
  have r4 "UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16) 2 = b" { simp [UPDATE_def] }
  have r5 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16)) 15 (b + 32) 2 = b" { simp [UPDATE_def] }
  have j0 "f (p) = Addi 11 0 16" { assumption }
  have j1 "f (p + 4) = Addi 12 0 32" { assumption }
  have j2 "f (p + 4 + 4) = Addi 13 0 48" { assumption }
  have j3 "f (p + 4 + 4 + 4) = Addi 14 2 16" { assumption }
  have j4 "f (p + 4 + 4 + 4 + 4) = Addi 15 2 32" { assumption }
  have j5 "f (p + 4 + 4 + 4 + 4 + 4) = Addi 7 2 48" { assumption }
  exists "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16)) 15 (b + 32)) 7 (b + 48)"; conjs
  { apply reaches_rule2; rewrite [step_def, j0, go_def, ra, sa16, w1]
    apply reaches_rule2; rewrite [step_def, j1, go_def, r1, sa32, w2]
    apply reaches_rule2; rewrite [step_def, j2, go_def, r2, sa48, w3]
    apply reaches_rule2; rewrite [step_def, j3, go_def, r3, sb16, w4]
    apply reaches_rule2; rewrite [step_def, j4, go_def, r4, sb32, w5]
    apply reaches_rule2; rewrite [step_def, j5, go_def, r5, sb48, w6]
    apply reaches_rule1 }
  { unfold [pointers_def]; conjs >> simp [UPDATE_def] }
  { apply abi_trans "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16)) 15 (b + 32)) 7 (b + 48)" "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16)) 15 (b + 32)" "r" { apply abi_update; simp }
    apply abi_trans "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16)) 15 (b + 32)" "UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16)" "r" { apply abi_update; simp }
    apply abi_trans "UPDATE (UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)) 14 (b + 16)" "UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)" "r" { apply abi_update; simp }
    apply abi_trans "UPDATE (UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)) 13 (a + 48)" "UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)" "r" { apply abi_update; simp }
    apply abi_trans "UPDATE (UPDATE r 11 (a + 16)) 12 (a + 32)" "UPDATE r 11 (a + 16)" "r" { apply abi_update; simp }
    apply abi_update; simp }
  { simp [UPDATE_def] }
  { simp [UPDATE_def] }
  { simp [UPDATE_def] }
qed

theorem chain: !blk K P setup s v d1 d2 f R W h a b n p q e r z c res t nf vf.
  installed (scan blk K setup s v d1 d2) f p /\
  size setup = v /\ size (blk 4) = s /\ size (blk 5) = s /\
  (K <= n ==> tests blk K P f R W h a b n /\ sets setup v P f R W h a b) /\ stable P /\
  WADD (p + 24 + v + s) d1 = e /\ WADD (p + 24 + v + s + 16 + s) d2 = e /\
  f e = Movz 0 0 /\ f (e + 4) = Ret /\ e + 4 < WORD /\
  q = p + 52 + v + 2 * s /\ q < WORD /\ 1 <= K /\ n < WORD /\
  r 0 = a /\ r 1 = n /\ r 2 = b /\ res = (if eqmem h a b n then 1 else 0) /\
  abi r t /\
  (!k z1 c1 nf1 vf1. n < K /\ abi k t /\ k 0 = a /\ k 1 = n /\ k 2 = b ==>
    ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 q h nf1 vf1) (Mach m z2 c2 (t 30) h nf2 vf2) /\ abi m t /\ m 0 = res) ==>
  ?m z2 c2 nf2 vf2. reaches f R W (Mach r z c p h nf vf) (Mach m z2 c2 (t 30) h nf2 vf2) /\ abi m t /\ m 0 = res
proof
  intro
  have qq "q = p + 52 + v + 2 * s" { assumption }
  have rr "res = (if eqmem h a b n then 1 else 0)" { assumption }
  have r0 "(r:num -> num) 0 = a" { assumption }
  have r1 "(r:num -> num) 1 = n" { assumption }
  have r2 "(r:num -> num) 2 = b" { assumption }
  note o arith_lt_total "n" "K"
  cases o
  { obtain "?k z1 c1 nf1 vf1. reaches f R W (Mach r z c p h nf vf) (Mach k z1 c1 q h nf1 vf1) /\ abi k r /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2"
      { apply scan_skip "blk" "K" "setup" "s" "v" "d1" "d2" "f" "R" "W" "h" "p" "q" "r" "z" "c" "n" "nf" "vf" >> assumption }
    have k0 "(k:num -> num) 0 = a" { have x "(k:num -> num) 0 = r 0" { assumption }; rewrite [x, r0] }
    have k1 "(k:num -> num) 1 = n" { have x "(k:num -> num) 1 = r 1" { assumption }; rewrite [x, r1] }
    have k2 "(k:num -> num) 2 = b" { have x "(k:num -> num) 2 = r 2" { assumption }; rewrite [x, r2] }
    have rest "!k z1 c1 nf1 vf1. n < K /\ abi k t /\ k 0 = a /\ k 1 = n /\ k 2 = b ==> ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 q h nf1 vf1) (Mach m z2 c2 (t 30) h nf2 vf2) /\ abi m t /\ m 0 = res"
      { assumption }
    obtain "?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 q h nf1 vf1) (Mach m z2 c2 (t 30) h nf2 vf2) /\ abi m t /\ m 0 = res"
      { have kt "abi k t" { apply abi_trans "k" "r" "t" >> assumption }
        apply rest >> assumption }
    exists "m" "z2" "c2" "nf2" "vf2"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach k z1 c1 q h nf1 vf1" >> assumption }
    { assumption }
    { assumption } }
  { have both_ok "K <= n ==> tests blk K P f R W h a b n /\ sets setup v P f R W h a b" { assumption }
    use both_ok
    have room "p + 52 + v + 2 * s < WORD" { arith }
    obtain "?m z2 c2 nf2 vf2. reaches f R W (Mach r z c p h nf vf) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { apply scan_run "blk" "K" "P" "setup" "s" "v" "d1" "d2" "f" "R" "W" "h" "a" "b" "n" "p" "e" "r" "z" "c" "nf" "vf" >> assumption }
    have l30 "(r:num -> num) 30 = t 30"
      { have x "abi r t" { assumption }
        have y "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> r y = t y" { unfold_at x [abi_def]; assumption }
        apply y; left; split >> simp }
    exists "m" "z2" "c2" "nf2" "vf2"; conjs
    { have x "reaches f R W (Mach r z c p h nf vf) (Mach m z2 c2 (r 30) h nf2 vf2)" { assumption }
      unfold_at x [l30]; assumption }
    { apply abi_trans "m" "r" "t" >> assumption }
    { rewrite [rr]; assumption } }
qed

theorem same_neon_run: !f R W h p r z c a b n nf vf.
  installed same_neon f p /\ p + 604 < WORD /\ r 0 = a /\ r 1 = n /\ r 2 = b /\
  (r 3 = n ==> canread R a b n) /\ n < WORD ==>
  ?m z1 c1 nf1 vf1. reaches f R W (Mach r z c p h nf vf) (Mach m z1 c1 (r 30) h nf1 vf1) /\ abi m r /\
    m 0 = (if r 1 = r 3 /\ eqmem h a b n then 1 else 0)
proof
  intro
  have aims "size aim = 24" { apply aim_size }
  have nils "size Nil = 0" { simp }
  have sz64 "size (scan big 64 aim 68 24 472 388) = 212"
    { have x "size (scan big 64 aim 68 24 472 388) = 52 + 24 + 2 * 68" { apply scan_size { apply aim_size } { apply big_size } { apply big_size } }; simp_at x; assumption }
  have sz16 "size (scan (small 16) 16 Nil 20 0 332 296) = 92"
    { have x "size (scan (small 16) 16 Nil 20 0 332 296) = 52 + 0 + 2 * 20" { apply scan_size { simp } { apply small_size } { apply small_size } }; simp_at x; assumption }
  have sz8 "size (scan (small 8) 8 Nil 20 0 240 204) = 92"
    { have x "size (scan (small 8) 8 Nil 20 0 240 204) = 52 + 0 + 2 * 20" { apply scan_size { simp } { apply small_size } { apply small_size } }; simp_at x; assumption }
  have sz4 "size (scan (small 4) 4 Nil 20 0 148 112) = 92"
    { have x "size (scan (small 4) 4 Nil 20 0 148 112) = 52 + 0 + 2 * 20" { apply scan_size { simp } { apply small_size } { apply small_size } }; simp_at x; assumption }
  have sz1 "size (scan (small 1) 1 Nil 20 0 56 20) = 92"
    { have x "size (scan (small 1) 1 Nil 20 0 56 20) = 52 + 0 + 2 * 20" { apply scan_size { simp } { apply small_size } { apply small_size } }; simp_at x; assumption }
  unfold_at h1 [same_neon_def, installed_def, installed_app, sz64, sz16, sz8, sz4, sz1]
  have i1 "f p = Cmp 1 3" { assumption }
  have i2 "f (p + 4) = Bne 592" { assumption }
  have i3 "f (p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4) = Movz 0 0" { assumption }
  have i4 "f (p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4 + 4) = Ret" { assumption }
  have i5 "f (p + 4 + 4 + 212 + 92 + 92 + 92 + 92) = Movz 0 1" { assumption }
  have i6 "f (p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4) = Ret" { assumption }
  have w1 "WADD p 4 = p + 4" { apply wadd_small { simp } { arith } }
  have w2 "WADD (p + 4) 4 = p + 4 + 4" { apply wadd_small { simp } { arith } }
  have w3 "WADD (p + 4) 592 = p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4" { apply wadd_small { arith } { arith } }
  have w4 "WADD (p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4) 4 = p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
  have w5 "WADD (p + 4 + 4 + 212 + 92 + 92 + 92 + 92) 4 = p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4" { apply wadd_small { simp } { arith } }
  have r1n "(r:num -> num) 1 = n" { assumption }
  cases "(r:num -> num) 1 = r 3"
  { have eq "r 1 = r 3 <=> T" { split { intro; simp } { intro; assumption } }
    have r3n "(r:num -> num) 3 = n" { arith }
    have can "canread R a b n" { apply h6; assumption }
    have good "(r 1 = r 3 /\ eqmem h a b n) <=> eqmem h a b n" { rewrite [eq]; simp }
    rewrite [good]
    have low "n < WORD" { assumption }
    have rd "a + n < WORD /\ b + n < WORD" { have t "canread R a b n" { assumption }; unfold_at t [canread_def]; split >> assumption }
    have s5 "!k z1 c1 nf1 vf1. n < 1 /\ abi k r /\ k 0 = a /\ k 1 = n /\ k 2 = b ==> ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 (p + 4 + 4 + 212 + 92 + 92 + 92 + 92) h nf1 vf1) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { intro
        have kr "abi k r" { assumption }
        have kb "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = r y" { have x "abi k r" { assumption }; unfold_at x [abi_def]; assumption }
        have link "k 30 = r 30" { apply kb; left; split >> simp }
        have l "UPDATE k 0 1 30 = r 30" { have x "UPDATE k 0 1 30 = k 30" { apply update_same; simp }; rewrite [x, link] }
        have empty "eqmem h a b n <=> T"
          { split >> intro
            { simp }
            { unfold [eqmem_def]; intro; have bad "1 <= 0" { arith [arith_zero_le] }; simp_at bad } }
        exists "UPDATE k 0 1" "z1" "c1" "nf1" "vf1"; conjs
        { apply reaches_rule2; rewrite [step_def, i5, go_def, w5]
          apply reaches_rule2; rewrite [step_def, i6, go_def, l]
          apply reaches_rule1 }
        { apply abi_trans "UPDATE k 0 1" "k" "r" { apply abi_update; simp } { assumption } }
        { rewrite [empty, cond_true, update_at] } }
    have s4 "!k z1 c1 nf1 vf1. n < 4 /\ abi k r /\ k 0 = a /\ k 1 = n /\ k 2 = b ==> ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 (p + 4 + 4 + 212 + 92 + 92 + 92) h nf1 vf1) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { intro
        apply chain "(small 1)" "1" "\r. r 0 = a /\ r 2 = b" "Nil" "20" "0" "56" "20" "f" "R" "W" "h" "a" "b" "n" "p + 4 + 4 + 212 + 92 + 92 + 92" "p + 4 + 4 + 212 + 92 + 92 + 92 + 92" "p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4" "k" "z1" "c1" "(if eqmem h a b n then 1 else 0)" "r" "nf1" "vf1"
          { assumption } { simp } { apply small_size } { apply small_size }
          { intro; split { apply small_tests { simp } { assumption } } { apply none_sets } }
          { apply low_stable }
          { apply wadd_small { arith } { arith } }
          { apply wadd_small { arith } { arith } }
          { assumption } { assumption } { arith }
          { arith } { arith } { simp } { assumption }
          { assumption } { assumption } { assumption } { simp }
          { assumption } { apply s5 } }
    have s3 "!k z1 c1 nf1 vf1. n < 8 /\ abi k r /\ k 0 = a /\ k 1 = n /\ k 2 = b ==> ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 (p + 4 + 4 + 212 + 92 + 92) h nf1 vf1) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { intro
        apply chain "(small 4)" "4" "\r. r 0 = a /\ r 2 = b" "Nil" "20" "0" "148" "112" "f" "R" "W" "h" "a" "b" "n" "p + 4 + 4 + 212 + 92 + 92" "p + 4 + 4 + 212 + 92 + 92 + 92" "p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4" "k" "z1" "c1" "(if eqmem h a b n then 1 else 0)" "r" "nf1" "vf1"
          { assumption } { simp } { apply small_size } { apply small_size }
          { intro; split { apply small_tests { simp } { assumption } } { apply none_sets } }
          { apply low_stable }
          { apply wadd_small { arith } { arith } }
          { apply wadd_small { arith } { arith } }
          { assumption } { assumption } { arith }
          { arith } { arith } { simp } { assumption }
          { assumption } { assumption } { assumption } { simp }
          { assumption } { apply s4 } }
    have s2 "!k z1 c1 nf1 vf1. n < 16 /\ abi k r /\ k 0 = a /\ k 1 = n /\ k 2 = b ==> ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 (p + 4 + 4 + 212 + 92) h nf1 vf1) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { intro
        apply chain "(small 8)" "8" "\r. r 0 = a /\ r 2 = b" "Nil" "20" "0" "240" "204" "f" "R" "W" "h" "a" "b" "n" "p + 4 + 4 + 212 + 92" "p + 4 + 4 + 212 + 92 + 92" "p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4" "k" "z1" "c1" "(if eqmem h a b n then 1 else 0)" "r" "nf1" "vf1"
          { assumption } { simp } { apply small_size } { apply small_size }
          { intro; split { apply small_tests { simp } { assumption } } { apply none_sets } }
          { apply low_stable }
          { apply wadd_small { arith } { arith } }
          { apply wadd_small { arith } { arith } }
          { assumption } { assumption } { arith }
          { arith } { arith } { simp } { assumption }
          { assumption } { assumption } { assumption } { simp }
          { assumption } { apply s3 } }
    have s1 "!k z1 c1 nf1 vf1. n < 64 /\ abi k r /\ k 0 = a /\ k 1 = n /\ k 2 = b ==> ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 (p + 4 + 4 + 212) h nf1 vf1) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { intro
        apply chain "(small 16)" "16" "\r. r 0 = a /\ r 2 = b" "Nil" "20" "0" "332" "296" "f" "R" "W" "h" "a" "b" "n" "p + 4 + 4 + 212" "p + 4 + 4 + 212 + 92" "p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4" "k" "z1" "c1" "(if eqmem h a b n then 1 else 0)" "r" "nf1" "vf1"
          { assumption } { simp } { apply small_size } { apply small_size }
          { intro; split { apply small_tests { simp } { assumption } } { apply none_sets } }
          { apply low_stable }
          { apply wadd_small { arith } { arith } }
          { apply wadd_small { arith } { arith } }
          { assumption } { assumption } { arith }
          { arith } { arith } { simp } { assumption }
          { assumption } { assumption } { assumption } { simp }
          { assumption } { apply s2 } }
    have s0 "!k z1 c1 nf1 vf1. abi k r /\ k 0 = a /\ k 1 = n /\ k 2 = b ==> ?m z2 c2 nf2 vf2. reaches f R W (Mach k z1 c1 (p + 4 + 4) h nf1 vf1) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { intro
        apply chain "big" "64" "pointers a b" "aim" "68" "24" "472" "388" "f" "R" "W" "h" "a" "b" "n" "p + 4 + 4" "p + 4 + 4 + 212" "p + 4 + 4 + 212 + 92 + 92 + 92 + 92 + 4 + 4" "k" "z1" "c1" "(if eqmem h a b n then 1 else 0)" "r" "nf1" "vf1"
          { assumption } { apply aim_size } { apply big_size } { apply big_size }
          { intro; split { apply big_tests; assumption } { apply aim_sets >> arith } }
          { apply pointers_stable }
          { apply wadd_small { arith } { arith } }
          { apply wadd_small { arith } { arith } }
          { assumption } { assumption } { arith }
          { arith } { arith } { simp } { assumption }
          { assumption } { assumption } { assumption } { simp }
          { assumption } { apply s1 } }
    obtain "?m z2 c2 nf2 vf2. reaches f R W (Mach r T (r 3 <= r 1) (p + 4 + 4) h (aneg 1 (MOD (asum 1 1 (r 1) (r 3) T) (alim 1))) (aov 1 1 (r 1) (r 3) T)) (Mach m z2 c2 (r 30) h nf2 vf2) /\ abi m r /\ m 0 = (if eqmem h a b n then 1 else 0)"
      { apply s0 { apply abi_refl } { assumption } { assumption } { assumption } }
    exists "m" "z2" "c2" "nf2" "vf2"; conjs
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, eq]
      apply reaches_rule2; rewrite [step_def, i2, go_def, cond_true, w2]
      assumption }
    { assumption }
    { assumption } }
  { have eq "r 1 = r 3 <=> F" { split { intro; absurd } { intro; absurd } }
    have good "(r 1 = r 3 /\ eqmem h a b n) <=> F" { rewrite [eq]; simp }
    exists "UPDATE r 0 0" "F" "r 3 <= (r:num -> num) 1" "aneg 1 (MOD (asum 1 1 (r 1) (r 3) T) (alim 1))" "aov 1 1 (r 1) (r 3) T"; conjs
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w1, eq]
      apply reaches_rule2; rewrite [step_def, i2, go_def, cond_false, w3]
      apply reaches_rule2; rewrite [step_def, i3, go_def, w4]
      have l "UPDATE r 0 0 30 = r 30" { apply update_same; simp }
      apply reaches_rule2; rewrite [step_def, i4, go_def, l]
      apply reaches_rule1 }
    { apply abi_update; simp }
    { rewrite [good, cond_false, update_at] } }
qed
