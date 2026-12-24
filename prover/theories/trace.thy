datatype trace = Quiet | Got num (num -> num) trace | Put num (num -> num) trace | Exit num trace | Sys num num (num -> num) trace;

primrec closed:
  (closed Quiet <=> F) /\
  (!n (b:num -> num) t. closed (Got n b t) <=> F) /\
  (!n (b:num -> num) t. closed (Put n b t) <=> F) /\
  (!c t. closed (Exit c t) <=> T) /\
  (!k n (b:num -> num) t. closed (Sys k n b t) <=> F);

define pp_mask (h:num -> num) p i = load 2 h (p + 8 * i + 6);

theorem pp_count_exists: ?g. (!(h:num -> num) (p:num). g 0 h p = 0) /\
  (!n h p. g (SUC n) h p = g n h p + (if pp_mask h p n = 0 then 0 else 1))
proof
  use num_rec "\(h:num -> num) (p:num). 0" "\(g:(num -> num) -> num -> num) (n:num) h p. g h p + (if pp_mask h p n = 0 then 0 else 1)"
  exists "g"; split >> intro >> simp
qed

specify pp_count_def pp_count pp_count_exists;

theorem pp_count_bound: !n h p. pp_count n h p <= n
proof
  apply num_induct
  { intro; rewrite [pp_count_def]; arith }
  { intro; use h1 "h" "p"; rewrite [pp_count_def]
    cases "pp_mask h p n = 0" >> { simp; arith } }
qed

define pp_disjoint p n q = (p + 8 * n <= q \/ q + 16 <= p);

define pp_mutable p n q x =
  ((?k. k < n /\ p + 8 * k + 6 <= x /\ x < p + 8 * k + 8) \/ (q <= x /\ x < q + 16));

define pp_timeout (h:num -> num) q =
  (load 8 h q < 9223372036854775808 /\ load 8 h (q + 8) < 1000000000);

define pp_args (r:num -> num) h (R:num -> bool) (W:num -> bool) =
  (r 3 = 0 /\ r 4 = 8 /\ r 1 <= 2147483647 /\ r 0 + 8 * r 1 <= WORD /\
   0 < r 2 /\ r 2 + 16 <= WORD /\ pp_disjoint (r 0) (r 1) (r 2) /\ pp_timeout h (r 2) /\
   (!j. j < 8 * r 1 ==> R (r 0 + j)) /\ (!j. j < 16 ==> R (r 2 + j)) /\
   (!x. pp_mutable (r 0) (r 1) (r 2) x ==> W x));

define pp_frame p n q (h:num -> num) (m:num -> num) =
  ((!x. ~pp_mutable p n q x ==> m x = h x) /\ (!x. pp_mutable p n q x ==> m x < 256));

define pp_success p n q (h:num -> num) (m:num -> num) v =
  (v = pp_count n m p /\ pp_timeout m q /\
   (load 8 m q < load 8 h q \/ (load 8 m q = load 8 h q /\ load 8 m (q + 8) <= load 8 h (q + 8))) /\
   (!i. i < n /\ 2147483648 <= load 4 h (p + 8 * i) ==> pp_mask m p i = 0));

define pp_return p n q h m v =
  (pp_frame p n q h m /\ (pp_success p n q h m v \/ (WORD <= v + 4095 /\ v < WORD)));

theorem pp_fixed: !p n q h m i x.
  pp_disjoint p n q /\ pp_frame p n q h m /\ i < n /\ p + 8 * i <= x /\ x < p + 8 * i + 6 ==>
  m x = h x
proof
  intro
  have apart "pp_disjoint p n q" { assumption }; unfold_at apart [pp_disjoint_def]
  have outside "~pp_mutable p n q x"
    { intro; have wr "pp_mutable p n q x" { assumption }; unfold_at wr [pp_mutable_def]
      have range "(?k. k < n /\ p + 8 * k + 6 <= x /\ x < p + 8 * k + 8) \/ (q <= x /\ x < q + 16)" { assumption }
      have ab "p + 8 * n <= q \/ q + 16 <= p" { assumption }
      cases range { cases "k < i" >> arith } { cases ab >> arith } }
  have fr "pp_frame p n q h m" { assumption }; unfold_at fr [pp_frame_def]
  have same "!x. ~pp_mutable p n q x ==> m x = h x" { assumption }
  apply same; assumption
qed

theorem pp_row: !p n q h m v i.
  pp_disjoint p n q /\ pp_return p n q h m v /\ i < n ==>
  load 4 m (p + 8 * i) = load 4 h (p + 8 * i) /\
  load 2 m (p + 8 * i + 4) = load 2 h (p + 8 * i + 4)
proof
  intro; have ret "pp_return p n q h m v" { assumption }; unfold_at ret [pp_return_def]
  split >> { apply load_same; intro; apply pp_fixed "p" "n" "q" "h" "m" "i" >> { assumption | arith } }
qed

theorem pp_outside: !r h m v R W x.
  pp_args r h R W /\ pp_return (r 0) (r 1) (r 2) h m v /\ ~W x ==> m x = h x
proof
  intro; unfold_at h1 [pp_args_def]; unfold_at h2 [pp_return_def, pp_frame_def]
  have same "!x. ~pp_mutable (r 0) (r 1) (r 2) x ==> m x = h x" { assumption }
  have can "!x. pp_mutable (r 0) (r 1) (r 2) x ==> W x" { assumption }
  apply same; intro
  have ok "W x" { apply can; assumption }; absurd
qed

theorem pp_exact_count: !p n q h m v. pp_return p n q h m v /\ v + 4095 < WORD ==>
  v = pp_count n m p /\ v <= n
proof
  intro; unfold_at h1 [pp_return_def]
  have result "pp_success p n q h m v \/ (WORD <= v + 4095 /\ v < WORD)" { assumption }
  cases result
  { have ok "pp_success p n q h m v" { assumption }; unfold_at ok [pp_success_def]
    have eq "v = pp_count n m p" { assumption }
    split { assumption } { rewrite [eq]; apply pp_count_bound } }
  { split >> arith }
qed

define pp_record (r:num -> num) h m v i =
  (if i = 0 then v else if i = 1 then r 1 else
   if i = 2 then load 8 h (r 2) else if i = 3 then load 8 h (r 2 + 8) else
   if i = 4 then load 8 m (r 2) else if i = 5 then load 8 m (r 2 + 8) else
   if i < 6 + r 1 then load 8 h (r 0 + 8 * DIFF i 6) else
   if i < 6 + 2 * r 1 then load 8 m (r 0 + 8 * DIFF i (6 + r 1)) else 0);

theorem pp_record_end: !r h m v i.
  6 + 2 * r 1 <= i ==> pp_record r h m v i = 0
proof
  intro; rewrite [pp_record_def]; ifs; simp
qed

theorem pp_keeps: !r h m v R W.
  pp_args r h R W /\ pp_return (r 0) (r 1) (r 2) h m v ==>
  (!q. ~W q ==> m q = h q) /\ ((!q. h q < 256) ==> (!q. m q < 256)) /\ v < WORD
proof
  intro
  have input "pp_args r h R W" { assumption }; unfold_at input [pp_args_def]
  have ret "pp_return (r 0) (r 1) (r 2) h m v" { assumption }; unfold_at ret [pp_return_def, pp_frame_def]
  conjs
  { intro; apply pp_outside "r" "h" "m" "v" "R" "W" >> assumption }
  { intro; intro1
    have old "!x. ~pp_mutable (r 0) (r 1) (r 2) x ==> m x = h x" { assumption }
    have new "!x. pp_mutable (r 0) (r 1) (r 2) x ==> m x < 256" { assumption }
    cases "pp_mutable (r 0) (r 1) (r 2) q"
    { apply new; assumption }
    { have eq "m q = h q" { apply old; assumption }
      have small "!j. h j < 256" { assumption }; rewrite [eq]; apply small } }
  { have retv "pp_success (r 0) (r 1) (r 2) h m v \/ (WORD <= v + 4095 /\ v < WORD)" { assumption }
    cases retv
    { have ok "pp_success (r 0) (r 1) (r 2) h m v" { assumption }; unfold_at ok [pp_success_def]
      have max "pp_count (r 1) m (r 0) <= r 1" { apply pp_count_bound }
      arith [WORD_def] }
    { assumption } }
qed

define sysop (c:num) (r:num -> num) (h:num -> num) (R:num -> bool) (W:num -> bool) (v:num) (d:num) (n:num) (b:num -> num) (m1:num -> num) =
  ((c = 64 /\ ~(r 0 = 1) /\ v = n /\ n <= r 2 /\ (!i. i < n ==> R (r 1 + i)) /\ d = 16 * r 0 + 1 /\ b = (\i. h (r 1 + i)) /\ m1 = h) \/
   (c = 63 /\ ~(r 0 = 0) /\ v = n /\ n <= r 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (r 1 + i)) /\ d = 16 * r 0 /\
    m1 = (\q. if r 1 <= q /\ q < r 1 + n then b (DIFF q (r 1)) else h q)) \/
   (c = 56 /\ v + 4095 < WORD /\ d = 16 * v + 2 /\ m1 = h /\
    (?l. n = l + 3 /\ r 1 + l < WORD /\ (!i. i <= l ==> R (r 1 + i)) /\
      h (r 1 + l) = 0 /\ (!i. i < l ==> ~(h (r 1 + i) = 0)) /\ b = (\i. if i < l then h (r 1 + i) else if i = l then r 2 else if i = l + 1 then r 3 else r 0))) \/
   (c = 57 /\ v = 0 /\ n = 0 /\ d = 16 * r 0 + 3 /\ b = (\i. 0) /\ m1 = h) \/
   (c = 80 /\ v = 0 /\ n = 16 /\ d = 16 * r 0 + 4 /\ (!i. b i < 256) /\ (!i. i < 128 ==> W (r 1 + i)) /\
    m1 = (\q. if r 1 <= q /\ q < r 1 + 128 then b (DIFF q (r 1)) else h q)) \/
   (c = 46 /\ v = 0 /\ n = 1 /\ d = 16 * r 0 + 5 /\ b = (\i. r 1) /\ m1 = h) \/
   (c = 73 /\ pp_args r h R W /\ pp_return (r 0) (r 1) (r 2) h m1 v /\
    d = 6 /\ n = 6 + 2 * r 1 /\ b = pp_record r h m1 v));

primrec fdheld:
  (!d. fdheld Quiet d <=> F) /\
  (!n (b:num -> num) t d. fdheld (Got n b t) d <=> fdheld t d) /\
  (!n (b:num -> num) t d. fdheld (Put n b t) d <=> fdheld t d) /\
  (!c t d. fdheld (Exit c t) d <=> fdheld t d) /\
  (!k n (b:num -> num) t d. fdheld (Sys k n b t) d <=> (k = 16 * d + 2 \/ (~(k = 16 * d + 3) /\ fdheld t d)));

primrec fdbound:
  (!d. fdbound Quiet d <=> F) /\
  (!n (b:num -> num) t d. fdbound (Got n b t) d <=> fdbound t d) /\
  (!n (b:num -> num) t d. fdbound (Put n b t) d <=> fdbound t d) /\
  (!c t d. fdbound (Exit c t) d <=> fdbound t d) /\
  (!k n (b:num -> num) t d. fdbound (Sys k n b t) d <=> (k = 16 * d + 4 \/ (~(k = 16 * d + 3) /\ ~(k = 16 * d + 2) /\ fdbound t d)));

primrec fdino:
  (!d j. fdino Quiet d j = 0) /\
  (!n (b:num -> num) t d j. fdino (Got n b t) d j = fdino t d j) /\
  (!n (b:num -> num) t d j. fdino (Put n b t) d j = fdino t d j) /\
  (!c t d j. fdino (Exit c t) d j = fdino t d j) /\
  (!k n (b:num -> num) t d j. fdino (Sys k n b t) d j = (if k = 16 * d + 4 then b j else fdino t d j));

define sysrun (c:num) (r:num -> num) (h:num -> num) (R:num -> bool) (W:num -> bool) z cy (p:num) nf vf (t:trace) (s1:mach) (t1:trace) =
  ((?v d n b m1. sysop c r h R W v d n b m1 /\ (c = 56 ==> ~fdheld t v) /\ (c = 80 ==> fdbound t (r 0) ==> (!j. j < 16 ==> b j = fdino t (r 0) j)) /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf /\ t1 = Sys d n b t) \/
   ((c = 56 \/ c = 80 \/ c = 46) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf /\ t1 = t)) \/
   (c = 57 /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf /\ t1 = Sys (16 * r 0 + 3) 1 (\i. 0) t)));

primrec tnext:
  (!r z c p h (R:num -> bool) (W:num -> bool) t s1 t1 nf vf. tnext (Mach r z c p h nf vf) R W t s1 t1 <=>
    (~svc h p /\ s1 = go (fetch h p) R W r z c p h nf vf /\ t1 = t) \/
    (svc h p /\ r 8 = 63 /\ r 0 = 0 /\ (?n b. n <= r 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (r 1 + i)) /\
      s1 = Mach (UPDATE r 0 n) z c (p + 4) (\q. if r 1 <= q /\ q < r 1 + n then b (DIFF q (r 1)) else h q) nf vf /\
      t1 = Got n b t)) \/
    (svc h p /\ r 8 = 64 /\ r 0 = 1 /\ (?n. n <= r 2 /\ (!i. i < n ==> R (r 1 + i)) /\
      s1 = Mach (UPDATE r 0 n) z c (p + 4) h nf vf /\ t1 = Put n (\i. h (r 1 + i)) t)) \/
    (svc h p /\ (r 8 = 63 \/ r 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\
      s1 = Mach (UPDATE r 0 v) z c (p + 4) h nf vf /\ t1 = t)) \/
    (svc h p /\ r 8 = 93 /\ ~closed t /\ s1 = Mach r z c p h nf vf /\ t1 = Exit (r 0) t) \/
    (svc h p /\ sysrun (r 8) r h R W z c p nf vf t s1 t1));

theorem sysop_other: !c r h R W v d n b m1. sysop c r h R W v d n b m1 ==>
  ~(c = 93) /\ ~(c = 63 /\ r 0 = 0) /\ ~(c = 64 /\ r 0 = 1)
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { have c8 "c = 64" { assumption }
    have f1 "~(r 0 = 1)" { assumption }
    conjs { intro; arith } { intro; arith } { intro; absurd } }
  { have c8 "c = 63" { assumption }
    have f1 "~(r 0 = 0)" { assumption }
    conjs { intro; arith } { intro; absurd } { intro; arith } }
  { have c8 "c = 56" { assumption }
    conjs { intro; arith } { intro; arith } { intro; arith } }
  { have c8 "c = 57" { assumption }
    conjs { intro; arith } { intro; arith } { intro; arith } }
  { have c8 "c = 80" { assumption }
    conjs { intro; arith } { intro; arith } { intro; arith } }
  { have c8 "c = 46" { assumption }
    conjs { intro; arith } { intro; arith } { intro; arith } }
  { have c8 "c = 73" { assumption }
    conjs { intro; arith } { intro; arith } { intro; arith } }
qed

theorem sysop_out: !r h R W v d n b m1. sysop 64 r h R W v d n b m1 ==>
  ~(r 0 = 1) /\ v = n /\ n <= r 2 /\ (!i. i < n ==> R (r 1 + i)) /\ d = 16 * r 0 + 1 /\ b = (\i. h (r 1 + i)) /\ m1 = h
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { conjs >> assumption }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
qed

theorem sysop_out_i: !r h R W n. ~(r 0 = 1) /\ n <= r 2 /\ (!i. i < n ==> R (r 1 + i)) ==>
  sysop 64 r h R W n (16 * r 0 + 1) n (\i. h (r 1 + i)) h
proof
  intro; unfold [sysop_def]; left; conjs >> { assumption | { simp [] } }
qed

theorem sysop_in: !r h R W v d n b m1. sysop 63 r h R W v d n b m1 ==>
  ~(r 0 = 0) /\ v = n /\ n <= r 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (r 1 + i)) /\ d = 16 * r 0 /\
  m1 = (\q. if r 1 <= q /\ q < r 1 + n then b (DIFF q (r 1)) else h q)
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { absurd | { contradiction; arith } }
  { conjs >> assumption }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
qed

theorem sysop_in_i: !r h R W n b. ~(r 0 = 0) /\ n <= r 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (r 1 + i)) ==>
  sysop 63 r h R W n (16 * r 0) n b (\q. if r 1 <= q /\ q < r 1 + n then b (DIFF q (r 1)) else h q)
proof
  intro; unfold [sysop_def]; right; left; conjs >> { assumption | { simp [] } }
qed

theorem sysop_keeps: !c r h R W v d n b m1. sysop c r h R W v d n b m1 ==>
  (!q. ~W q ==> m1 q = h q) /\ ((!q. h q < 256) ==> (!q. m1 q < 256)) /\ ((!y. r y < WORD) ==> v < WORD)
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { have me "m1 = h" { assumption }
    have ve "v = n" { assumption }
    have nl "n <= r 2" { assumption }
    rewrite [me, ve]; conjs { intro; simp [] } { intro; have hb "!x. (h:num -> num) x < 256" { assumption }; apply hb } { intro; have wd "!y. (r:num -> num) y < WORD" { assumption }; have a "r 2 < WORD" { apply wd }; arith } }
  { have me "m1 = (\q. if r 1 <= q /\ q < r 1 + n then (b:num -> num) (DIFF q (r 1)) else h q)" { assumption }
    have ve "v = n" { assumption }
    have nl "n <= r 2" { assumption }
    have ww "!i. i < n ==> W (r 1 + i)" { assumption }
    have bb "!i. (b:num -> num) i < 256" { assumption }
    rewrite [me, ve]; conjs
    { intro; have no "~(r 1 <= q /\ q < r 1 + n)"
        { intro; have dd "q = r 1 + DIFF q (r 1)" { apply diff_spec; arith }; have w "W (r 1 + DIFF q (r 1))" { apply ww; arith }; have e2 "r 1 + DIFF q (r 1) = q" { arith }; unfold_at w [e2]; absurd }
      simp [no] }
    { intro; intro1; cases "r 1 <= q /\ q < r 1 + n" { have cc "r 1 <= q /\ q < r 1 + n" { split >> assumption }; simp [cc]; apply bb } { have cc "~(r 1 <= q /\ q < r 1 + n)" { assumption }; simp [cc]; have hb "!x. (h:num -> num) x < 256" { assumption }; apply hb } }
    { intro; have wd "!y. (r:num -> num) y < WORD" { assumption }; have a "r 2 < WORD" { apply wd }; arith } }
  { have me "m1 = h" { assumption }
    have vv "v + 4095 < WORD" { assumption }
    rewrite [me]; conjs { intro; simp [] } { intro; have hb "!x. (h:num -> num) x < 256" { assumption }; apply hb } { intro; arith } }
  { have me "m1 = h" { assumption }
    have ve "v = 0" { assumption }
    rewrite [me, ve]; conjs { intro; simp [] } { intro; have hb "!x. (h:num -> num) x < 256" { assumption }; apply hb } { intro; unfold [WORD_def]; arith } }
  { have me "m1 = (\q. if r 1 <= q /\ q < r 1 + 128 then (b:num -> num) (DIFF q (r 1)) else h q)" { assumption }
    have ve "v = 0" { assumption }
    have ww "!i. i < 128 ==> W (r 1 + i)" { assumption }
    have bb "!i. (b:num -> num) i < 256" { assumption }
    rewrite [me, ve]; conjs
    { intro; have no "~(r 1 <= q /\ q < r 1 + 128)"
        { intro; have dd "q = r 1 + DIFF q (r 1)" { apply diff_spec; arith }; have w "W (r 1 + DIFF q (r 1))" { apply ww; arith }; have e2 "r 1 + DIFF q (r 1) = q" { arith }; unfold_at w [e2]; absurd }
      simp [no] }
    { intro; intro1; cases "r 1 <= q /\ q < r 1 + 128" { have cc "r 1 <= q /\ q < r 1 + 128" { split >> assumption }; simp [cc]; apply bb } { have cc "~(r 1 <= q /\ q < r 1 + 128)" { assumption }; simp [cc]; have hb "!x. (h:num -> num) x < 256" { assumption }; apply hb } }
    { intro; unfold [WORD_def]; arith } }
  { have me "m1 = h" { assumption }
    have ve "v = 0" { assumption }
    rewrite [me, ve]; conjs { intro; simp [] } { intro; have hb "!x. (h:num -> num) x < 256" { assumption }; apply hb } { intro; unfold [WORD_def]; arith } }
  { have keep "(!q. ~W q ==> m1 q = h q) /\ ((!q. h q < 256) ==> (!q. m1 q < 256)) /\ v < WORD"
      { apply pp_keeps "r" "h" "m1" "v" "R" >> assumption }
    cases keep; conjs { assumption } { assumption } { intro; assumption } }
qed

theorem sysrun_other: !c r h R W z cy p nf vf t s1 t1. sysrun c r h R W z cy p nf vf t s1 t1 ==>
  ~(c = 93) /\ ~(c = 63 /\ r 0 = 0) /\ ~(c = 64 /\ r 0 = 1)
proof
  intro; unfold_at h1 [sysrun_def]
  cases h1
  { apply sysop_other "c" "r" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
  { have cc "c = 56 \/ c = 80 \/ c = 46" { assumption }; cases cc >> { conjs { intro; arith } { intro; arith } { intro; arith } } }
  { have cc "c = 57" { assumption }; conjs { intro; arith } { intro; arith } { intro; arith } }
qed

theorem sysrun_main: !c r h R W z cy p nf vf t s1 t1. sysrun c r h R W z cy p nf vf t s1 t1 /\ ~(c = 56) /\ ~(c = 57) /\ ~(c = 80) /\ ~(c = 46) ==>
  ?v d n b m1. sysop c r h R W v d n b m1 /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf /\ t1 = Sys d n b t
proof
  intro; unfold_at h1 [sysrun_def]
  cases h1
  { exists "v" "d" "n" "b" "m1"; conjs >> assumption }
  { have cc "c = 56 \/ c = 80 \/ c = 46" { assumption }; cases cc >> { absurd } }
  { absurd }
qed

theorem sysop_open: !r h R W v d n b m1. sysop 56 r h R W v d n b m1 ==>
  v + 4095 < WORD /\ d = 16 * v + 2 /\ m1 = h /\ (?l. n = l + 3 /\ h (r 1 + l) = 0 /\ (!i. i < l ==> ~(h (r 1 + i) = 0)) /\ b = (\i. if i < l then h (r 1 + i) else if i = l then r 2 else if i = l + 1 then r 3 else r 0))
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { conjs >> { assumption | { exists "l"; conjs >> assumption } } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
qed

theorem sysop_open_access: !r h R W v d n b m1. sysop 56 r h R W v d n b m1 ==>
  ?l. n = l + 3 /\ r 1 + l < WORD /\ (!i. i <= l ==> R (r 1 + i)) /\ h (r 1 + l) = 0
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { exists "l"; conjs >> assumption }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
qed

theorem sysop_open_i: !r h R W v l. v + 4095 < WORD /\ r 1 + l < WORD /\ (!i. i <= l ==> R (r 1 + i)) /\
  h (r 1 + l) = 0 /\ (!i. i < l ==> ~(h (r 1 + i) = 0)) ==>
  sysop 56 r h R W v (16 * v + 2) (l + 3) (\i. if i < l then h (r 1 + i) else if i = l then r 2 else if i = l + 1 then r 3 else r 0) h
proof
  intro; unfold [sysop_def]; right; right; left; conjs >> { assumption | { simp [] } | { exists "l"; conjs >> { assumption | { simp [] } } } }
qed

theorem sysop_close: !r h R W v d n b m1. sysop 57 r h R W v d n b m1 ==> v = 0 /\ n = 0 /\ d = 16 * r 0 + 3 /\ b = (\i. 0) /\ m1 = h
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { conjs >> assumption }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
qed

theorem sysop_close_i: !r h R W. sysop 57 r h R W 0 (16 * r 0 + 3) 0 (\i. 0) h
proof
  intro; unfold [sysop_def]; right; right; right; left; conjs >> { assumption | { simp [] } }
qed

theorem sysrun_log: !c r h R W z cy p nf vf t s1 t1. sysrun c r h R W z cy p nf vf t s1 t1 ==> t1 = t \/ (?d n b. t1 = Sys d n b t)
proof
  intro; unfold_at h1 [sysrun_def]; cases h1
  { right; exists "d" "n" "b"; assumption }
  { left; assumption }
  { right; exists "16 * r 0 + 3" "1" "\i:num. 0"; assumption }
qed

theorem sysrun_open: !R W r h z cy p nf vf t s1 t1. sysrun 56 r h R W z cy p nf vf t s1 t1 ==>
  (?v l. v + 4095 < WORD /\ ~fdheld t v /\ h (r 1 + l) = 0 /\ (!i. i < l ==> ~(h (r 1 + i) = 0)) /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf /\
     t1 = Sys (16 * v + 2) (l + 3) (\i. if i < l then h (r 1 + i) else if i = l then r 2 else if i = l + 1 then r 3 else r 0) t) \/
  (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf /\ t1 = t)
proof
  intro; unfold_at h1 [sysrun_def]; cases h1
  { left; have sp "sysop 56 r h R W v d n b m1" { assumption }
    have iv "v + 4095 < WORD /\ d = 16 * v + 2 /\ m1 = h /\ (?l. n = l + 3 /\ h (r 1 + l) = 0 /\ (!i. i < l ==> ~(h (r 1 + i) = 0)) /\ b = (\i. if i < l then h (r 1 + i) else if i = l then r 2 else if i = l + 1 then r 3 else r 0))" { apply sysop_open "r" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
    cases iv
    have de "d = 16 * v + 2" { assumption }
    have ne "n = l + 3" { assumption }
    have be "b = (\i. if i < l then h (r 1 + i) else if i = l then r 2 else if i = l + 1 then r 3 else r 0)" { assumption }
    have me "m1 = h" { assumption }
    have se "s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf" { assumption }
    have te "t1 = Sys d n b t" { assumption }
    have nh "~fdheld t v" { have x "56 = 56 ==> ~fdheld t v" { assumption }; apply x; arith }
    exists "v" "l"; conjs >> { assumption | { rewrite [se, me] } | { rewrite [te, de, be, ne] } } }
  { right; exists "v"; conjs >> assumption }
  { absurd | { contradiction; arith } }
qed

theorem sysrun_close: !R W r h z cy p nf vf t s1 t1. sysrun 57 r h R W z cy p nf vf t s1 t1 ==>
  (s1 = Mach (UPDATE r 0 0) z cy (p + 4) h nf vf /\ t1 = Sys (16 * r 0 + 3) 0 (\i. 0) t) \/
  (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf /\ t1 = Sys (16 * r 0 + 3) 1 (\i. 0) t)
proof
  intro; unfold_at h1 [sysrun_def]; cases h1
  { left; have sp "sysop 57 r h R W v d n b m1" { assumption }
    have iv "v = 0 /\ n = 0 /\ d = 16 * r 0 + 3 /\ b = (\i:num. 0) /\ m1 = h" { apply sysop_close "r" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
    cases iv
    have ve "v = 0" { assumption }
    have ne "n = 0" { assumption }
    have de "d = 16 * r 0 + 3" { assumption }
    have be "b = (\i:num. 0)" { assumption }
    have me "m1 = h" { assumption }
    have se "s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf" { assumption }
    have te "t1 = Sys d n b t" { assumption }
    split { rewrite [se, me, ve] } { rewrite [te, de, be, ne] } }
  { cases h1 >> { contradiction; assumption } }
  { right; exists "v"; conjs >> assumption }
qed

theorem sysrun_fail: !r h R W z cy p nf vf t v. WORD <= v + 4095 /\ v < WORD ==>
  sysrun 56 r h R W z cy p nf vf t (Mach (UPDATE r 0 v) z cy (p + 4) h nf vf) t
proof
  intro; unfold [sysrun_def]; right; left; split { simp [] } { exists "v"; conjs >> { assumption | { simp [] } } }
qed

theorem sysrun_fail_close: !r h R W z cy p nf vf t v. WORD <= v + 4095 /\ v < WORD ==>
  sysrun 57 r h R W z cy p nf vf t (Mach (UPDATE r 0 v) z cy (p + 4) h nf vf) (Sys (16 * r 0 + 3) 1 (\i. 0) t)
proof
  intro; unfold [sysrun_def]; right; right; split { simp [] } { exists "v"; conjs >> { assumption | { simp [] } } }
qed

inductive treaches:
  (!(R:num -> bool) (W:num -> bool) (s:mach) (t:trace). treaches R W s t s t) /\
  (!R W s t s1 t1 s2 t2. tnext s R W t s1 t1 /\ treaches R W s1 t1 s2 t2 ==> treaches R W s t s2 t2);

theorem runs_trans: !R W s t. runs R W s t ==> !u. runs R W t u ==> runs R W s u
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem runs_back: !R W s u. runs R W s u ==> u = s \/ runs R W (dstep s R W) u
proof
  apply runs_induct
  { intro; left; simp }
  { intro; right; cases h1
    { have e "t = dstep s R W" { assumption }; rewrite [e]; apply runs_rule1 }
    { apply runs_rule2; assumption } }
qed

theorem runs_stuck: !R W s u. runs R W s u ==> dstep s R W = s ==> u = s
proof
  apply runs_induct
  { intro; simp }
  { intro; have e "dstep s R W = s" { assumption }; unfold_at h1 [e]; apply h1; simp }
qed

theorem treaches_keeps: !R W (I:mach -> trace -> bool).
  (!s t s1 t1. I s t /\ tnext s R W t s1 t1 ==> I s1 t1) ==>
  !s t s2 t2. treaches R W s t s2 t2 ==> I s t ==> I s2 t2
proof
  intro1; intro1; intro1; intro1
  have step "!s t s1 t1. I s t /\ tnext s R W t s1 t1 ==> (I:mach -> trace -> bool) s1 t1" { assumption }
  have all "!R1 W1 s t s2 t2. treaches R1 W1 s t s2 t2 ==> R1 = R /\ W1 = W ==> I s t ==> (I:mach -> trace -> bool) s2 t2"
    { apply treaches_induct
      { intro; assumption }
      { intro
        have tn "tnext s R' W' t s1 t1" { assumption }
        unfold_at tn [h4, h5]
        have i1 "(I:mach -> trace -> bool) s1 t1" { apply step "s" "t" "s1" "t1" >> assumption }
        apply h3 >> assumption } }
  intro; apply all "R" "W" "s" "t" "s2" "t2" >> { assumption | simp }
qed

define waits R W (At:mach -> trace -> bool) s t = (?u. runs R W s u /\ At u t);

theorem stations_step: !R W (At:mach -> trace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ tnext s R W t s1 t1 ==> waits R W At s1 t1) ==>
  !s t s1 t1. waits R W At s t /\ tnext s R W t s1 t1 ==> waits R W At s1 t1
proof
  intro1; intro1; intro1; intro1; intro1
  have stop "!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p" { assumption }
  have move "!s t s1 t1. At s t /\ tnext s R W t s1 t1 ==> waits R W At s1 t1" { assumption }
  intro1; intro1; intro1; intro1; intro
  have wt "waits R W At s t" { assumption }
  unfold_at wt [waits_def]
  have ru "runs R W s u" { assumption }
  have au "(At:mach -> trace -> bool) u t" { assumption }
  have tn "tnext s R W t s1 t1" { assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  cases "svc x4 x3"
  { have sv "svc x4 x3" { assumption }
    have st "dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W = Mach x0 x1 x2 x3 x4 x5 x6" { apply svc_stuck; assumption }
    unfold_at ru [se]
    have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { apply runs_stuck "R" "W" >> assumption }
    have as "(At:mach -> trace -> bool) s t" { rewrite [se]; have a2 "(At:mach -> trace -> bool) u t" { assumption }; unfold_at a2 [ue]; assumption }
    apply move "s" "t" "s1" "t1" >> assumption }
  { have ns "~svc x4 x3" { assumption }
    unfold_at ru [se]
    have bk "u = Mach x0 x1 x2 x3 x4 x5 x6 \/ runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { apply runs_back; assumption }
    cases bk
    { have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
      have a2 "(At:mach -> trace -> bool) u t" { assumption }
      unfold_at a2 [ue]
      have sv "svc x4 x3" { apply stop "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6"; assumption }
      absurd }
    { have r1 "runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { assumption }
      unfold_at r1 [dstep_def]
      unfold_at tn [se, tnext_def]
      cases h12
      { have e1 "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6" { assumption }
        have e2 "t1 = t" { assumption }
        rewrite [e1, e2]; unfold [waits_def]; exists "u"; split >> assumption }
      { absurd }
      { absurd }
      { absurd }
      { absurd }
      { absurd } } }
qed

theorem stations: !R W (At:mach -> trace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ tnext s R W t s1 t1 ==> waits R W At s1 t1) ==>
  !s t s2 t2. treaches R W s t s2 t2 ==> waits R W At s t ==> waits R W At s2 t2
proof
  intro1; intro1; intro1; intro1; intro1
  have step "!s t s1 t1. waits R W At s t /\ tnext s R W t s1 t1 ==> waits R W At s1 t1"
    { apply stations_step >> assumption }
  apply treaches_keeps "R" "W" "waits R W At"; assumption
qed

primrec heard:
  (!n (b:num -> num). heard Quiet n b <=> n = 0) /\
  (!k (x:num -> num) t n (b:num -> num). heard (Got k x t) n b <=> (?m. n = m + k /\ (!i. i < k ==> b (m + i) = x i) /\ heard t m b)) /\
  (!k (x:num -> num) t n (b:num -> num). heard (Put k x t) n b <=> F) /\
  (!c t n (b:num -> num). heard (Exit c t) n b <=> F) /\
  (!k m (x:num -> num) t n (b:num -> num). heard (Sys k m x t) n b <=> F);

primrec said:
  (!n (b:num -> num) j (y:num -> num). said Quiet n b j y <=> j = 0 /\ n = 0) /\
  (!k (x:num -> num) t n (b:num -> num) j (y:num -> num). said (Got k x t) n b j y <=> j = 0 /\ heard (Got k x t) n b) /\
  (!k (x:num -> num) t n (b:num -> num) j (y:num -> num). said (Put k x t) n b j y <=> (?m. j = m + k /\ (!i. i < k ==> y (m + i) = x i) /\ said t n b m y)) /\
  (!c t n (b:num -> num) j (y:num -> num). said (Exit c t) n b j y <=> ~closed t /\ said t n b j y) /\
  (!k m (x:num -> num) t n (b:num -> num) j (y:num -> num). said (Sys k m x t) n b j y <=> F);

primrec ended:
  (ended Quiet <=> F) /\
  (!n (b:num -> num) t. ended (Got n b t) <=> F) /\
  (!n (b:num -> num) t. ended (Put n b t) <=> F) /\
  (!c t. ended (Exit c t) <=> c = 0) /\
  (!k n (b:num -> num) t. ended (Sys k n b t) <=> F);

define told (E:num -> (num -> num) -> num -> (num -> num) -> bool) t =
  (?n b j y k. said t n b j y /\ j <= k /\ (0 < j \/ ended t ==> E n b k y) /\ (ended t ==> j = k));

theorem heard_same: !t n b. heard t n b ==> !b1. (!i. i < n ==> b1 i = b i) ==> heard t n b1
proof
  apply trace_induct
  { intro; unfold_at h1 [heard_def]; unfold [heard_def]; assumption }
  { intro
    have hg "heard (Got x0 x1 x2) n b" { assumption }
    unfold_at hg [heard_def]
    have same "!i. i < n ==> b1 i = (b:num -> num) i" { assumption }
    have ne "n = m + x0" { assumption }
    have fr "!i. i < x0 ==> (b:num -> num) (m + i) = x1 i" { assumption }
    unfold [heard_def]; exists "m"; conjs
    { assumption }
    { intro; have e "b1 (m + i) = (b:num -> num) (m + i)" { apply same; arith }; rewrite [e]; apply fr; assumption }
    { apply h1 "m" "b" { assumption } { intro; apply same; arith } } }
  { intro; unfold_at h2 [heard_def]; absurd }
  { intro; unfold_at h2 [heard_def]; absurd }
  { intro; unfold_at h2 [heard_def]; absurd }
qed

theorem heard_open: !t n b. heard t n b ==> ~closed t /\ ~ended t
proof
  apply trace_induct
  { intro; simp [closed_def, ended_def] }
  { intro; simp [closed_def, ended_def] }
  { intro; unfold_at h2 [heard_def]; absurd }
  { intro; unfold_at h2 [heard_def]; absurd }
  { intro; unfold_at h2 [heard_def]; absurd }
qed

theorem heard_said: !t n b y. heard t n b ==> said t n b 0 y
proof
  apply trace_induct
  { intro; unfold_at h1 [heard_def]; unfold [said_def]; simp; assumption }
  { intro; unfold [said_def]; simp; assumption }
  { intro; unfold_at h2 [heard_def]; absurd }
  { intro; unfold_at h2 [heard_def]; absurd }
  { intro; unfold_at h2 [heard_def]; absurd }
qed

theorem ended_closed: !t. ended t ==> closed t
proof
  apply trace_induct >> { intro; simp [closed_def] | { intro; unfold_at h2 [ended_def]; absurd } | { intro; unfold_at h1 [ended_def]; absurd } }
qed

theorem told_heard: !E t n b. heard t n b ==> told E t
proof
  intro
  obtain "?e. e = 0 /\ ~closed t /\ ~ended t" { exists "0"; split { simp } { apply heard_open "t" "n" "b"; assumption } }
  have ne "~ended t" { assumption }
  unfold [told_def]; exists "n" "b" "0" "\i:num. 0" "0"; conjs
  { apply heard_said; assumption }
  { arith }
  { intro1; cases "ended t" { absurd } { have x "0 < 0" { auto }; arith } }
  { intro; absurd }
qed

theorem told_said: !E t n b j y k. said t n b j y /\ j <= k /\ E n b k y /\ ~closed t ==> told E t
proof
  intro
  unfold [told_def]; exists "n" "b" "j" "y" "k"; conjs
  { assumption } { assumption } { intro; assumption }
  { intro; have cl "closed t" { apply ended_closed; assumption }; absurd }
qed

theorem told_done: !E t n b y k. said t n b k y /\ E n b k y /\ ~closed t ==> told E (Exit 0 t)
proof
  intro
  unfold [told_def]; exists "n" "b" "k" "y" "k"; conjs
  { unfold [said_def]; split >> assumption } { arith } { intro; assumption } { intro; simp }
qed

theorem told_fail: !E t c. told E t /\ ~closed t /\ ~(c = 0) ==> told E (Exit c t)
proof
  intro
  have td "told E t" { assumption }
  unfold_at td [told_def]
  have ne "~ended t" { intro; have cl "closed t" { apply ended_closed; assumption }; absurd }
  have ok1 "0 < j \/ ended t ==> (E:num -> (num -> num) -> num -> (num -> num) -> bool) n b k y" { assumption }
  unfold [told_def]; exists "n" "b" "j" "y" "k"; conjs
  { unfold [said_def]; split >> assumption }
  { assumption }
  { intro; cases h8 { apply ok1; left; assumption } { have x "ended (Exit c t)" { assumption }; unfold_at x [ended_def]; absurd } }
  { intro; have x "ended (Exit c t)" { assumption }; unfold_at x [ended_def]; absurd }
qed

define start_split off =
  Cons (Adr 19 off) (Cons (Movz 21 1024) (Cons (Mul 21 21 21) (Cons (Movz 20 0)
  (Cons (Movz 0 0) (Cons (Add 1 19 20) (Cons (Sub 2 21 20) (Cons (Movz 8 63) (Cons Undefined
  (Cons (Cmp 2 0) (Cons (Blo 20) (Cons (Cbz 0 28) (Cons (Add 20 20 0) (Cons (Cmp 20 21) (Cons (Blo 18446744073709551576)
  (Cons (Movz 0 2) (Cons (Movz 8 93) (Cons Undefined
  (Cons (Mov 0 19) (Cons (Mov 1 20) (Cons (Add 24 19 21) (Cons (Mov 2 24) (Cons (Mov 3 21) (Cons (Adr 9 80) (Cons (Blr 9)
  (Cons (Mov 22 0) (Cons (Cmp 21 22) (Cons (Blo 18446744073709551568) (Cons (Movz 23 0)
  (Cons (Cmp 23 22) (Cons (Bhs 40) (Cons (Movz 0 1) (Cons (Add 1 24 23) (Cons (Sub 2 22 23) (Cons (Movz 8 64) (Cons Undefined
  (Cons (Cmp 2 0) (Cons (Blo 18446744073709551528) (Cons (Add 23 23 0) (Cons (Branch 18446744073709551576)
  (Cons (Movz 0 0) (Cons (Movz 8 93) (Cons Undefined Nil))))))))))))))))))))))))))))))))))))))))));

theorem start_first: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ WADD p off = B /\ B + 2097152 < WORD ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = p + 32 /\ h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 19 = B /\ k 21 = 1048576 /\ k 20 = 0 /\ k 1 = B /\ k 2 = 1048576))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_split off) f p" { assumption }
  unfold_at t [start_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  run_to "p + 32" [] >> { at_pc "p + 32"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]
    repeat { apply upd_small { arith } }; assumption } }
qed

theorem start_more: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 2 + r 20 = 1048576 /\ r 0 <= r 2 /\ 0 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\
    ((p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 19 = B /\ k 21 = 1048576 /\ k 20 = r 20 + r 0 /\ k 20 < 1048576 /\ k 1 = B + k 20 /\ k 2 + k 20 = 1048576) \/
     (p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_split off) f p" { assumption }
  unfold_at t [start_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have nf "~(r 0 = 0)" { intro; arith }
  run_to "p + 32" "p + 68" [] >> {
    { at_pc "p + 32"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } }
  | { at_pc "p + 68"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem start_bad: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\
    p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_split off) f p" { assumption }
  unfold_at t [start_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have no "~(r 0 <= r 2)" { intro; arith }
  run_to "p + 68" [] >> { { at_pc "p + 68"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem start_bad2: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 144) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\
    p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_split off) f p" { assumption }
  unfold_at t [start_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have no "~(r 0 <= r 2)" { intro; arith }
  run_to "p + 68" [] >> { { at_pc "p + 68"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem start_call: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 0 = 0 /\ 0 <= r 2 ==>
  ?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\
    p1 = p + 172 /\ k 30 = p + 100 /\ k 0 = B /\ k 1 = r 20 /\ k 2 = B + 1048576 /\ k 3 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_split off) f p" { assumption }
  unfold_at t [start_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have le "r 0 <= r 2" { arith }
  run_to "p + 172" [] >> { { at_pc "p + 172"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem start_back: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 21 = 1048576 /\ r 24 = B + 1048576 ==>
  ?u. reaches f R W (Mach r z c (p + 100) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\
    ((p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2) \/ (p1 = p + 168 /\ k 8 = 93 /\ k 0 = 0 /\ r 0 = 0) \/ (p1 = p + 140 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 /\ k 2 = k 22))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_split off) f p" { assumption }
  unfold_at t [start_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  run_to "p + 68" "p + 168" "p + 140" [] >> { { at_pc "p + 68"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 168"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 140"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem start_wrote: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?u. reaches f R W (Mach r z c (p + 144) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\
    ((p1 = p + 168 /\ k 8 = 93 /\ k 0 = 0 /\ r 23 + r 0 = r 22) \/ (p1 = p + 140 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 22 /\ k 23 = r 23 + r 0 /\ k 23 < k 22 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_split off) f p" { assumption }
  unfold_at t [start_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  run_to "p + 168" "p + 140" [] >> { { at_pc "p + 168"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 140"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem start_more_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 2 + r 20 = 1048576 /\ r 0 <= r 2 /\ 0 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\
    ((pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = r 20 + r 0 /\ kk 20 < 1048576 /\ kk 1 = B + kk 20 /\ kk 2 + kk 20 = 1048576) \/
     (pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ ((p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 19 = B /\ k 21 = 1048576 /\ k 20 = r 20 + r 0 /\ k 20 < 1048576 /\ k 1 = B + k 20 /\ k 2 + k 20 = 1048576) \/ (p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2))))" { apply start_more "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = r 20 + r 0 /\ kk 20 < 1048576 /\ kk 1 = B + kk 20 /\ kk 2 + kk 20 = 1048576) \/ (pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2))" { apply at_reach "f" "R" "W" "Mach r z c (p + 36) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem start_bad_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\
    pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2))" { apply start_bad "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 36) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem start_bad2_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\
    pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 144) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2))" { apply start_bad2 "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 144) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem start_call_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 0 = 0 /\ 0 <= r 2 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\
    pp = p + 172 /\ kk 30 = p + 100 /\ kk 0 = B /\ kk 1 = r 20 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 172 /\ k 30 = p + 100 /\ k 0 = B /\ k 1 = r 20 /\ k 2 = B + 1048576 /\ k 3 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576))" { apply start_call "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 172 /\ kk 30 = p + 100 /\ kk 0 = B /\ kk 1 = r 20 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576" { apply at_reach "f" "R" "W" "Mach r z c (p + 36) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem start_back_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 21 = 1048576 /\ r 24 = B + 1048576 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 100) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\
    ((pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2) \/ (pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 0 = 0) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B + 1048576 /\ kk 2 = kk 22))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 100) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ ((p1 = p + 68 /\ k 8 = 93 /\ k 0 = 2) \/ (p1 = p + 168 /\ k 8 = 93 /\ k 0 = 0 /\ r 0 = 0) \/ (p1 = p + 140 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 /\ k 2 = k 22))))" { apply start_back "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 100) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2) \/ (pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 0 = 0) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B + 1048576 /\ kk 2 = kk 22))" { apply at_reach "f" "R" "W" "Mach r z c (p + 100) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 100) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem start_wrote_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\
    ((pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 23 + r 0 = r 22) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 144) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ ((p1 = p + 168 /\ k 8 = 93 /\ k 0 = 0 /\ r 23 + r 0 = r 22) \/ (p1 = p + 140 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 22 /\ k 23 = r 23 + r 0 /\ k 23 < k 22 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22))))" { apply start_wrote "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 23 + r 0 = r 22) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))" { apply at_reach "f" "R" "W" "Mach r z c (p + 144) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem start_first_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_split off) f p /\ p + 176 < WORD /\ (!y. r y < WORD) /\ WADD p off = B /\ B + 2097152 < WORD ==>
  ?kk zz cc nff vff. reaches f R W (Mach r z c p h nf vf) (Mach kk zz cc (p + 32) h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = 0 /\ kk 1 = B /\ kk 2 = 1048576
proof
  intro
  obtain "?u. reaches f R W (Mach r z c p h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = p + 32 /\ h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 19 = B /\ k 21 = 1048576 /\ k 20 = 0 /\ k 1 = B /\ k 2 = 1048576))" { apply start_first "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c p h nf vf) (Mach kk zz cc pp hh nff vff) /\ pp = p + 32 /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = 0 /\ kk 1 = B /\ kk 2 = 1048576" { apply at_reach "f" "R" "W" "Mach r z c p h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have pe "pp = p + 32" { assumption }
  have rr "reaches f R W (Mach r z c p h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he, pe]
  exists "kk" "zz" "cc" "nff" "vff"; conjs >> assumption
qed

theorem heard_got: !t m (h:num -> num) B n (b:num -> num) (g:num -> num).
  heard t m (\i. h (B + i)) /\ (!i. i < m ==> g (B + i) = h (B + i)) /\ (!i. i < n ==> g (B + m + i) = b i) ==>
  heard (Got n b t) (m + n) (\i. g (B + i))
proof
  intro
  have old "!i. i < m ==> (g:num -> num) (B + i) = h (B + i)" { assumption }
  have new "!i. i < n ==> (g:num -> num) (B + m + i) = b i" { assumption }
  unfold [heard_def]; exists "m"; conjs
  { simp }
  { intro; have e "B + (m + i) = B + m + i" { arith }; rewrite [e]; apply new; assumption }
  { apply heard_same "t" "m" "\i. (h:num -> num) (B + i)" { assumption } { intro; simp []; apply old; assumption } }
qed

theorem said_put: !t n0 (b0:num -> num) j (y:num -> num) n (x:num -> num).
  said t n0 b0 j y /\ (!i. i < n ==> y (j + i) = x i) ==> said (Put n x t) n0 b0 (j + n) y
proof
  intro; unfold [said_def]; exists "j"; conjs >> { simp | assumption }
qed

theorem told_open: !E c t. told E (Exit c t) ==> told E t
proof
  intro
  have td "told E (Exit c t)" { assumption }
  unfold_at td [told_def, said_def]
  have nc "~closed t" { assumption }
  have ne "~ended t" { intro; have cl "closed t" { apply ended_closed; assumption }; absurd }
  have ok1 "0 < j \/ ended (Exit c t) ==> (E:num -> (num -> num) -> num -> (num -> num) -> bool) n b k y" { assumption }
  unfold [told_def]; exists "n" "b" "j" "y" "k"; conjs
  { assumption }
  { assumption }
  { intro1; cases "ended t" { absurd } { apply ok1; left; auto } }
  { intro; absurd }
qed

theorem svc_kept: !W p e (h0:num -> num) (h:num -> num) a.
  untouched W p e /\ (!q. ~W q ==> h q = h0 q) /\ p <= a /\ a + 4 <= e /\ svc h0 a ==> svc h a
proof
  intro
  have u "untouched W p e" { assumption }
  unfold_at u [untouched_def]
  have un "!q. p <= q /\ q < e ==> ~W q" { assumption }
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  apply svc_same "h0" "h" "a" { intro; apply same; apply un >> arith } { assumption }
qed

define start_env R W p e off B sp fp (E:num -> (num -> num) -> num -> (num -> num) -> bool) (h0:num -> num) =
  (installed (start_split off) (within p e (fetch h0)) p /\
   svc h0 (p + 32) /\ svc h0 (p + 68) /\ svc h0 (p + 140) /\ svc h0 (p + 168) /\
   untouched W p e /\ p + 176 <= e /\ e < WORD /\ WADD p off = B /\ B + 2097152 < WORD /\
   (!i. i < 2097152 ==> R (B + i) /\ W (B + i)) /\
   (!h r z w nf vf. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\ r 32 = fp /\ r 30 = p + 100 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 ==>
     ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w (p + 172) h nf vf) (Mach k z1 w1 (p + 100) h1 nf1 vf1) /\ E (r 1) (\i. h (B + i)) (k 0) (\i. h1 (B + 1048576 + i)) /\ abi k r /\ (!q. ~W q ==> h1 q = h q)));

define at_read p B (t:trace) (k:num -> num) pc (h:num -> num) =
  (pc = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 19 = B /\ k 21 = 1048576 /\ k 20 < 1048576 /\ k 1 = B + k 20 /\ k 2 + k 20 = 1048576 /\ heard t (k 20) (\i. h (B + i)));

define at_write p B (E:num -> (num -> num) -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc (h:num -> num) =
  (pc = p + 140 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 23 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22 /\ ~closed t /\
   (?n0 b0. said t n0 b0 (k 23) (\i. h (B + 1048576 + i)) /\ E n0 b0 (k 22) (\i. h (B + 1048576 + i))));

define at_exit p (E:num -> (num -> num) -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc =
  ((pc = p + 68 \/ pc = p + 168) /\ k 8 = 93 /\ (closed t /\ told E t \/ ~closed t /\ told E (Exit (k 0) t)));

define start_at p B sp fp (E:num -> (num -> num) -> num -> (num -> num) -> bool) (W:num -> bool) (h0:num -> num) s t =
  at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\
    (at_read p B t k pc h \/ at_write p B E t k pc h \/ at_exit p E t k pc));

theorem start_stop: !R W p e off B sp fp E h0 r z c pc h t nf vf.
  start_env R W p e off B sp fp E h0 ==> start_at p B sp fp E W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro
  have env "start_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [start_env_def]
  have sa "start_at p B sp fp E W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at sa [start_at_def, at_def]
  have st "at_read p B t r pc h \/ at_write p B E t r pc h \/ at_exit p E t r pc" { assumption }
  cases st
  { have x "at_read p B t r pc h" { assumption }; unfold_at x [at_read_def]
    have pe "pc = p + 32" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "at_write p B E t r pc h" { assumption }; unfold_at x [at_write_def]
    have pe "pc = p + 140" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "at_exit p E t r pc" { assumption }; unfold_at x [at_exit_def]
    have pd "pc = p + 68 \/ pc = p + 168" { assumption }
    cases pd
    { have pe "pc = p + 68" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 168" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } } }
qed

theorem start_told: !p B sp fp E W h0 s t. start_at p B sp fp E W h0 s t ==> told E t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t. at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ (at_read p B t k pc h \/ at_write p B E t k pc h \/ at_exit p E t k pc)) ==> told E t"
    { apply mach_induct; intro
      have sa "at (Mach x0 x1 x2 x3 x4 x5 x6) (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ (at_read p B t k pc h \/ at_write p B E t k pc h \/ at_exit p E t k pc))" { assumption }
      unfold_at sa [at_def]
      have st "at_read p B t x0 x3 x4 \/ at_write p B E t x0 x3 x4 \/ at_exit p E t x0 x3" { assumption }
      cases st
      { have x "at_read p B t x0 x3 x4" { assumption }; unfold_at x [at_read_def]
        apply told_heard "E" "t" "x0 20" "\i. x4 (B + i)"; assumption }
      { have x "at_write p B E t x0 x3 x4" { assumption }; unfold_at x [at_write_def]
        apply told_said "E" "t" "n0" "b0" "x0 23" "\i. x4 (B + 1048576 + i)" "x0 22" >> { assumption | arith } }
      { have x "at_exit p E t x0 x3" { assumption }; unfold_at x [at_exit_def]
        have cd "closed t /\ told E t \/ ~closed t /\ told E (Exit (x0 0) t)" { assumption }
        cases cd { assumption } { apply told_open "E" "x0 0" "t"; assumption } } }
  intro; apply all "s" "t"; have sa "start_at p B sp fp E W h0 s t" { assumption }; unfold_at sa [start_at_def]; assumption
qed

theorem start_wait: !R W p B sp fp E h0 s k z c pc h t nf vf.
  runs R W s (Mach k z c pc h nf vf) /\ (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\
  (at_read p B t k pc h \/ at_write p B E t k pc h \/ at_exit p E t k pc) ==> waits R W (start_at p B sp fp E W h0) s t
proof
  intro; unfold [waits_def]; exists "Mach k z c pc h nf vf"; split { assumption } { unfold [start_at_def, at_def]; conjs >> assumption }
qed

theorem exit_fail: !p E t (k:num -> num) pc. pc = p + 68 /\ k 8 = 93 /\ k 0 = 2 /\ told E t /\ ~closed t ==> at_exit p E t k pc
proof
  intro
  have e2 "(k:num -> num) 0 = 2" { assumption }
  unfold [at_exit_def]; conjs
  { left; assumption }
  { assumption }
  { right; split { assumption } { rewrite [e2]; apply told_fail >> { assumption | arith } } }
qed

theorem start_fail36: !R W p e off B sp fp E h0 r z c h t nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\ r 2 < r 0 /\ told E t /\ ~closed t ==>
  waits R W (start_at p B sp fp E W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "start_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [start_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply start_bad_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply start_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 36) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply exit_fail >> assumption } }
qed

theorem start_fail144: !R W p e off B sp fp E h0 r z c h t nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\ r 2 < r 0 /\ told E t /\ ~closed t ==>
  waits R W (start_at p B sp fp E W h0) (Mach r z c (p + 144) h nf vf) t
proof
  intro
  have env "start_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [start_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply start_bad2_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply start_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 144) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply exit_fail >> assumption } }
qed

theorem start_again: !R W p e off B sp fp E h0 r z c h t nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 2 + r 20 = 1048576 /\ r 0 <= r 2 /\ 0 < r 0 /\ heard t (r 20 + r 0) (\i. h (B + i)) ==>
  waits R W (start_at p B sp fp E W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "start_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [start_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = r 20 + r 0 /\ kk 20 < 1048576 /\ kk 1 = B + kk 20 /\ kk 2 + kk 20 = 1048576) \/ (pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2))"
    { apply start_more_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have way "(pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = r 20 + r 0 /\ kk 20 < 1048576 /\ kk 1 = B + kk 20 /\ kk 2 + kk 20 = 1048576) \/ (pp = p + 68 /\ kk 8 = 93 /\ kk 0 = 2)" { assumption }
  apply start_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 36) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { cases way
      { left; have e "kk 20 = r 20 + r 0" { assumption }; unfold [at_read_def]; conjs >> { assumption | { rewrite [e]; assumption } } }
      { right; right; obtain "?x. x = 0 /\ ~closed t /\ ~ended t" { exists "0"; split { simp } { apply heard_open "t" "r 20 + r 0" "\i. (h:num -> num) (B + i)"; assumption } }
        apply exit_fail >> { assumption | { apply told_heard "E" "t" "r 20 + r 0" "\i. (h:num -> num) (B + i)"; assumption } } } } }
qed

theorem start_wrote_on: !R W p e off B sp fp E h0 r z c h t nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\
  r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 /\ ~closed t /\
  (?n b. said t n b (r 23 + r 0) (\i. h (B + 1048576 + i)) /\ E n b (r 22) (\i. h (B + 1048576 + i))) ==>
  waits R W (start_at p B sp fp E W h0) (Mach r z c (p + 144) h nf vf) t
proof
  intro
  have env "start_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [start_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 23 + r 0 = r 22) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))"
    { apply start_wrote_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 144) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have way "(pp = p + 168 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 23 + r 0 = r 22) \/ (pp = p + 140 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22)" { assumption }
  have sd "said t n b (r 23 + r 0) (\i. (h:num -> num) (B + 1048576 + i))" { assumption }
  apply start_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 144) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { cases way
      { right; right; have e0 "kk 0 = 0" { assumption }; have ee "r 23 + r 0 = r 22" { assumption }
        unfold_at sd [ee]
        unfold [at_exit_def]; conjs
        { right; assumption } { assumption }
        { right; split { assumption } { rewrite [e0]; apply told_done "E" "t" "n" "b" "\i. (h:num -> num) (B + 1048576 + i)" "r 22" >> assumption } } }
      { right; left; have e23 "kk 23 = r 23 + r 0" { assumption }; have e22 "kk 22 = r 22" { assumption }
        unfold [at_write_def]; conjs >> { assumption | arith | { exists "n" "b"; rewrite [e23, e22]; split >> assumption } } } } }
qed

theorem start_main: !R W p e off B sp fp E h0 r z c h t nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\
  r 19 = B /\ r 21 = 1048576 /\ r 20 < 1048576 /\ r 0 = 0 /\ heard t (r 20) (\i. h (B + i)) ==>
  waits R W (start_at p B sp fp E W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "start_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [start_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have main "!g r z w nf vf. (!q. ~W q ==> g q = (h0:num -> num) q) /\ fine r g /\ r 31 = sp /\ r 32 = fp /\ r 30 = p + 100 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 ==> (?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 172) g nf vf) (Mach k z1 w1 (p + 100) g1 nf1 vf1) /\ (E:num -> (num -> num) -> num -> (num -> num) -> bool) (r 1) (\i. g (B + i)) (k 0) (\i. g1 (B + 1048576 + i)) /\ abi k r /\ (!q. ~W q ==> g1 q = g q))" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 172 /\ kk 30 = p + 100 /\ kk 0 = B /\ kk 1 = r 20 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576"
    { apply start_call_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have pe "pp = p + 172" { assumption }
  have ru0 "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  unfold_at ru0 [pe]
  have ru1 "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc (p + 172) h nff vff)" { assumption }
  obtain "?k2 z2 w2 g2 nf2 vf2. runs R W (Mach kk zz cc (p + 172) h nff vff) (Mach k2 z2 w2 (p + 100) g2 nf2 vf2) /\ (E:num -> (num -> num) -> num -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 kk /\ (!q. ~W q ==> g2 q = h q)"
    { apply main "h" "kk" "zz" "cc" >> { assumption | arith | { unfold [fine_def]; split >> assumption } } }
  have ru2 "runs R W (Mach kk zz cc (p + 172) h nff vff) (Mach k2 z2 w2 (p + 100) g2 nf2 vf2)" { assumption }
  have fs "fines (Mach k2 z2 w2 (p + 100) g2 nf2 vf2)" { apply runs_fine "R" "W" "Mach kk zz cc (p + 172) h nff vff" { assumption } { unfold [fines_def, fine_def]; split >> assumption } }
  unfold_at fs [fines_def, fine_def]
  have ab "abi k2 kk" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k2 y = kk y" { assumption }
  have a21 "k2 21 = kk 21" { apply keep; left; split >> arith }
  have a24 "k2 24 = kk 24" { apply keep; left; split >> arith }
  have a31 "k2 31 = kk 31" { apply keep; left; split >> arith }
  have a32 "k2 32 = kk 32" { apply keep; left; split >> arith }
  have m2 "!q. ~W q ==> (g2:num -> num) q = h q" { assumption }
  have same2 "!q. ~W q ==> (g2:num -> num) q = h0 q" { intro; have a "(g2:num -> num) q = h q" { apply m2; assumption }; rewrite [a]; apply same; assumption }
  obtain "?k3 z3 c3 p3 nf3 vf3. reaches (within p e (fetch h0)) R W (Mach k2 z2 w2 (p + 100) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3) /\ (!y. k3 y < WORD) /\ k3 31 = k2 31 /\ k3 32 = k2 32 /\ ((p3 = p + 68 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 168 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 140 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22))"
    { apply start_back_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "k2" "z2" "w2" "g2" "nf2" "vf2" >> { assumption | arith } }
  have ru3 "runs R W (Mach k2 z2 w2 (p + 100) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same2; assumption } }
  have ru23 "runs R W (Mach kk zz cc (p + 172) h nff vff) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply runs_trans "R" "W" "Mach kk zz cc (p + 172) h nff vff" "Mach k2 z2 w2 (p + 100) g2 nf2 vf2" { assumption } { assumption } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply runs_trans "R" "W" "Mach r z c (p + 36) h nf vf" "Mach kk zz cc (p + 172) h nff vff" { assumption } { assumption } }
  obtain "?x. x = 0 /\ ~closed t /\ ~ended t" { exists "0"; split { simp } { apply heard_open "t" "r 20" "\i. (h:num -> num) (B + i)"; assumption } }
  have way "(p3 = p + 68 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 168 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 140 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22)" { assumption }
  have e1 "kk 1 = r 20" { assumption }
  have ev0 "(E:num -> (num -> num) -> num -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) (k2 0) (\i. g2 (B + 1048576 + i))" { assumption }
  unfold_at ev0 [e1]
  have ev "(E:num -> (num -> num) -> num -> (num -> num) -> bool) (r 20) (\i. h (B + i)) (k2 0) (\i. g2 (B + 1048576 + i))" { assumption }
  apply start_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 36) h nf vf" "k3" "z3" "c3" "p3" "g2" "t" "nf3" "vf3" >> { assumption | arith |
    { cases way
      { right; right; apply exit_fail >> { assumption | { apply told_heard "E" "t" "r 20" "\i. (h:num -> num) (B + i)"; assumption } } }
      { right; right; have e0 "k3 0 = 0" { assumption }; have r0 "k2 0 = 0" { assumption }
        unfold_at ev [r0]
        unfold [at_exit_def]; conjs
        { right; assumption } { assumption }
        { right; split { assumption } { rewrite [e0]; apply told_done "E" "t" "r 20" "\i. (h:num -> num) (B + i)" "\i. (g2:num -> num) (B + 1048576 + i)" "0" { apply heard_said; assumption } { assumption } { assumption } } } }
      { right; left; have e23 "k3 23 = 0" { assumption }; have e22 "k3 22 = k2 0" { assumption }
        unfold [at_write_def]; conjs >> { assumption | arith | { exists "r 20" "\i. (h:num -> num) (B + i)"; rewrite [e23, e22]; split { apply heard_said; assumption } { assumption } } } } } }
qed

theorem move_got: !R W p e off B sp fp E h0 k z c h t n (b:num -> num) (g:num -> num) nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\
  k 19 = B /\ k 21 = 1048576 /\ k 20 < 1048576 /\ B + k 20 = k 1 /\ k 2 + k 20 = 1048576 /\ heard t (k 20) (\i. h (B + i)) /\
  n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\
  (!q. g q = (if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q)) ==>
  waits R W (start_at p B sp fp E W h0) (Mach (UPDATE k 0 n) z c (p + 36) g nf vf) (Got n b t)
proof
  intro
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have hb "!q. (h:num -> num) q < 256" { assumption }
  have bb "!i. (b:num -> num) i < 256" { assumption }
  have ww "!i. i < n ==> W (k 1 + i)" { assumption }
  have gv "!q. (g:num -> num) q = (if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q)" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have gs "!q. (g:num -> num) q < 256" { intro; rewrite [gv]; cases "k 1 <= q /\ q < k 1 + n" { simp; apply bb } { simp; apply hb } }
  have gw "!q. ~W q ==> (g:num -> num) q = h0 q"
    { intro
      have nr "~(k 1 <= q /\ q < k 1 + n)"
        { intro
          obtain "?j. q = k 1 + j" { exists "DIFF q (k 1)"; apply diff_spec; arith }
          have qe "q = k 1 + j" { assumption }
          have w "W q" { rewrite [qe]; apply ww; arith }
          absurd }
      rewrite [gv]; simp [nr]; apply same; assumption }
  have gh "heard (Got n b t) (k 20 + n) (\i. (g:num -> num) (B + i))"
    { apply heard_got "t" "k 20" "h" "B" "n" "b" "g"
      { assumption }
      { intro; have nr "~(k 1 <= B + i /\ B + i < k 1 + n)" { intro; arith }; rewrite [gv]; simp [nr] }
      { intro; have in "k 1 <= k 1 + i /\ k 1 + i < k 1 + n" { split >> arith }
        have d "DIFF (k 1 + i) (k 1) = i" { apply diff_cancel }
        rewrite [gv]; simp [in, d] } }
  cases "0 < n"
  { apply start_again "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> { { have a "UPDATE k 0 n 20 + UPDATE k 0 n 0 = k 20 + n" { simp [update_at, update_same] }; rewrite [a]; assumption } | assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } }
  { have e "k 20 + n = k 20" { arith }
    unfold_at gh [e]
    apply start_main "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> { { have a "UPDATE k 0 n 20 = k 20" { simp [update_same] }; rewrite [a]; assumption } | assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } }
qed

theorem move_read: !R W p e off B sp fp E h0 k z c pc h t s1 t1 nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ at_read p B t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (start_at p B sp fp E W h0) s1 t1
proof
  intro
  have rd "at_read p B t k pc h" { assumption }
  unfold_at rd [at_read_def]
  have pe "pc = p + 32" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have p4 "pc + 4 = p + 36" { arith }
  obtain "?x. x = 0 /\ ~closed t /\ ~ended t" { exists "0"; split { simp } { apply heard_open "t" "k 20" "\i. (h:num -> num) (B + i)"; assumption } }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then (b:num -> num) (DIFF q (k 1)) else h q) nf vf" { assumption }
    have t1e "t1 = Got n b t" { assumption }
    rewrite [s1e, t1e, p4]
    apply move_got "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "k" "z" "c" "h" "t" "n" "b" "(\q. if k 1 <= q /\ q < k 1 + n then (b:num -> num) (DIFF q (k 1)) else h q)" "nf" "vf" >> { assumption | { intro; simp [] } } }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply start_fail36 "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply told_heard "E" "t" "k 20" "\i. (h:num -> num) (B + i)"; assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem move_write: !R W p e off B sp fp E h0 k z c pc h t s1 t1 nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ at_write p B E t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (start_at p B sp fp E W h0) s1 t1
proof
  intro
  have wr "at_write p B E t k pc h" { assumption }
  unfold_at wr [at_write_def]
  have pe "pc = p + 140" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have p4 "pc + 4 = p + 144" { arith }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = Put n (\i. (h:num -> num) (k 1 + i)) t" { assumption }
    rewrite [s1e, t1e, p4]
    have sp2 "said (Put n (\i. (h:num -> num) (k 1 + i)) t) n0 b0 (k 23 + n) (\i. (h:num -> num) (B + 1048576 + i))"
      { apply said_put { assumption } { intro; simp []; have e "B + 1048576 + (k 23 + i) = B + 1048576 + k 23 + i" { arith }; rewrite [e] } }
    apply start_wrote_on "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 n" "z" "c" "h" "Put n (\i. (h:num -> num) (k 1 + i)) t" "nf" "vf" >> { { simp [closed_def] } |
      { exists "n0" "b0"; split
        { have a "UPDATE k 0 n 23 + UPDATE k 0 n 0 = k 23 + n" { simp [update_at, update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 22 = k 22" { simp [update_same] }; rewrite [a]; assumption } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply start_fail144 "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply told_said "E" "t" "n0" "b0" "k 23" "\i. (h:num -> num) (B + 1048576 + i)" "k 22" >> { assumption | arith } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem move_exit: !R W p e off B sp fp E h0 k z c pc h t s1 t1 nf vf.
  start_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ at_exit p E t k pc /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (start_at p B sp fp E W h0) s1 t1
proof
  intro
  have ex "at_exit p E t k pc" { assumption }
  unfold_at ex [at_exit_def]
  have pd "pc = p + 68 \/ pc = p + 168" { assumption }
  have td "closed t /\ told E t \/ ~closed t /\ told E (Exit (k 0) t)" { assumption }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have d "k 8 = 63 \/ k 8 = 64" { assumption }; cases d { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd } { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd } }
  { have s1e "s1 = Mach k z c pc h nf vf" { assumption }
    have t1e "t1 = Exit (k 0) t" { assumption }
    have nc "~closed t" { assumption }
    rewrite [s1e, t1e]
    apply start_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach k z c pc h nf vf" "k" "z" "c" "pc" "h" "Exit (k 0) t" "nf" "vf" >> { assumption | { apply runs_rule1 } |
      { right; right; unfold [at_exit_def]; conjs { assumption } { assumption } { left; split { simp [closed_def] } { cases td { absurd } { assumption } } } } } }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem start_stop2: !R W p e off B sp fp E h0. start_env R W p e off B sp fp E h0 ==>
  !r z c pc h t nf vf. start_at p B sp fp E W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro; apply start_stop "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "r" "z" "c" "pc" "h" "t" "nf" "vf" >> assumption
qed

theorem start_move: !R W p e off B sp fp E h0. start_env R W p e off B sp fp E h0 ==>
  !s t s1 t1. start_at p B sp fp E W h0 s t /\ tnext s R W t s1 t1 ==> waits R W (start_at p B sp fp E W h0) s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t s1 t1. start_at p B sp fp E W h0 s t ==> tnext s R W t s1 t1 ==> waits R W (start_at p B sp fp E W h0) s1 t1"
    { apply mach_induct; intro
      have sa "start_at p B sp fp E W h0 (Mach x0 x1 x2 x3 x4 x5 x6) t" { assumption }
      have sv "svc x4 x3" { apply start_stop "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" >> assumption }
      unfold_at sa [start_at_def, at_def]
      have st "at_read p B t x0 x3 x4 \/ at_write p B E t x0 x3 x4 \/ at_exit p E t x0 x3" { assumption }
      cases st
      { apply move_read "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { apply move_write "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { apply move_exit "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption } }
  intro; apply all "s" "t" "s1" "t1" >> assumption
qed

theorem start_split_traces: !R W p e off B sp fp E h0 r z c nf vf.
  start_env R W p e off B sp fp E h0 /\ fine r h0 /\ r 31 = sp /\ r 32 = fp ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> told E t2
proof
  intro
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  have init "waits R W (start_at p B sp fp E W h0) (Mach r z c p h0 nf vf) Quiet"
    { have env "start_env R W p e off B sp fp E h0" { assumption }
      unfold_at env [start_env_def]
      obtain "?kk zz cc nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 32) h0 nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 20 = 0 /\ kk 1 = B /\ kk 2 = 1048576"
        { apply start_first_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h0" "nf" "vf" >> { assumption | arith } }
      have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 32) h0 nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
      have e20 "kk 20 = 0" { assumption }
      apply start_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c p h0 nf vf" "kk" "zz" "cc" "p + 32" "h0" "Quiet" "nff" "vff" >> { assumption | arith | { intro; simp } |
        { left; unfold [at_read_def]; conjs >> { assumption | arith | { rewrite [e20]; simp [heard_def] } } } } }
  have last "waits R W (start_at p B sp fp E W h0) s2 t2"
    { have k "!s t s2 t2. treaches R W s t s2 t2 ==> waits R W (start_at p B sp fp E W h0) s t ==> waits R W (start_at p B sp fp E W h0) s2 t2"
        { apply stations "R" "W" "start_at p B sp fp E W h0"
          { apply start_stop2 "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0"; assumption }
          { apply start_move "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0"; assumption } }
      apply k "Mach r z c p h0 nf vf" "Quiet" "s2" "t2" >> assumption }
  unfold_at last [waits_def]
  apply start_told "p" "B" "sp" "fp" "E" "W" "h0" "u" "t2"; assumption
qed

theorem split_env: !R W p e off B sp fp n (Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) h0.
  installed (start_split off) (within p e (fetch h0)) p /\
  svc h0 (p + 32) /\ svc h0 (p + 68) /\ svc h0 (p + 140) /\ svc h0 (p + 168) /\
  untouched W p e /\ p + 176 <= e /\ e < WORD /\ WADD p off = B /\ B + 2097152 < WORD /\
  (!i. i < 2097152 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)) /\
  MOD sp 16 = 0 /\ n <= sp /\ (!q. sp <= q + n /\ q < sp ==> R q /\ W q) /\
  (!h r z w nf vf. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ stack R W r n /\ r 32 = fp /\
     r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + n /\ r 0 + i < r 31)) /\
     r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + n /\ r 2 + i < r 31)) /\
     (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 ==>
     ?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 172) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\
       (?u. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ Ens (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)) /\ abi k r /\
       (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x)) ==>
  start_env R W p e off B sp fp (\a b k y. ?o u. (!i. i < 1048576 ==> y i = u i) /\ Ens a b 1048576 o u k) h0
proof
  intro
  have main "!h r z w nf vf. (!q. ~W q ==> h q = (h0:num -> num) q) /\ fine r h /\ stack R W r n /\ r 32 = fp /\ r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + n /\ r 0 + i < r 31)) /\ r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + n /\ r 2 + i < r 31)) /\ (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 ==> (?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 172) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x))" { assumption }
  have buf "!i. i < 2097152 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)" { assumption }
  have stk "!q. sp <= q + n /\ q < sp ==> R q /\ W q" { assumption }
  unfold [start_env_def]; conjs >> { assumption |
    { intro; use buf "i"; split >> assumption } |
    { intro
      have r31 "r 31 = sp" { assumption }
      have r30 "r 30 = p + 100" { assumption }
      have r0 "r 0 = B" { assumption }
      have r2 "r 2 = B + 1048576" { assumption }
      have r3 "r 3 = 1048576" { assumption }
      obtain "?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 172) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x)"
        { apply main >> { assumption | arith |
            { unfold [stack_def]; rewrite [r31]; conjs >> assumption } |
            { intro; rewrite [r0, r31]; have il "i < 2097152" { arith }; use buf "i"; split >> assumption } |
            { intro; rewrite [r2, r31]; have e "B + 1048576 + i = B + (1048576 + i)" { arith }; rewrite [e]; have il "1048576 + i < 2097152" { arith }; use buf "1048576 + i"; conjs >> assumption } |
            { intro; intro; arith } } }
      have ru "runs R W (Mach r z w (p + 172) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1)" { assumption }
      unfold_at ru [r30]
      have fr "!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> (g1:num -> num) x = h x" { assumption }
      have ou "!i. i < r 3 ==> (g1:num -> num) (r 2 + i) = u i" { assumption }
      have en "(Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)" { assumption }
      exists "k" "z1" "w1" "g1" "nf1" "vf1"; conjs
      { assumption }
      { exists "view r h 2" "u"; split
        { intro; have a "(g1:num -> num) (r 2 + i) = u i" { apply ou; arith }; unfold_at a [r2]; assumption }
        { have v "view r h 0 = (\i. (h:num -> num) (B + i))" { unfold [view_def]; rewrite [r0] }
          unfold_at en [v, r3]; assumption } }
      { assumption }
      { intro; apply fr
        { intro; have a1 "sp <= q + n" { arith }; have a2 "q < sp" { arith }; use stk "q"; have w "W q" { assumption }; absurd }
        { intro
          obtain "?j. q = r 2 + j" { exists "DIFF q (r 2)"; apply diff_spec; arith }
          have qe "q = r 2 + j" { assumption }
          have d "q = B + (1048576 + j)" { arith }
          have il "1048576 + j < 2097152" { arith }
          use buf "1048576 + j"
          have w "W q" { rewrite [d]; assumption }
          absurd } } } }
qed

primrec talk:
  (!E n (b:num -> num) j (y:num -> num). talk Quiet (E:num -> (num -> num) -> num -> (num -> num) -> bool) n b j y <=> F) /\
  (!k (x:num -> num) t E n (b:num -> num) j (y:num -> num). talk (Got k x t) (E:num -> (num -> num) -> num -> (num -> num) -> bool) n b j y <=>
    j = 0 /\ n = k /\ (!i. i < k ==> b i = x i) /\ (t = Quiet \/ (?n1 b1 k1 y1. talk t E n1 b1 k1 y1 /\ E n1 b1 k1 y1))) /\
  (!k (x:num -> num) t E n (b:num -> num) j (y:num -> num). talk (Put k x t) (E:num -> (num -> num) -> num -> (num -> num) -> bool) n b j y <=>
    (?m. j = m + k /\ (!i. i < k ==> y (m + i) = x i) /\ talk t E n b m y)) /\
  (!c t E n (b:num -> num) j (y:num -> num). talk (Exit c t) (E:num -> (num -> num) -> num -> (num -> num) -> bool) n b j y <=> F) /\
  (!k m (x:num -> num) t E n (b:num -> num) j (y:num -> num). talk (Sys k m x t) (E:num -> (num -> num) -> num -> (num -> num) -> bool) n b j y <=> F);

define idle (E:num -> (num -> num) -> num -> (num -> num) -> bool) t = (t = Quiet \/ (?n b k y. talk t E n b k y /\ E n b k y));

define good (E:num -> (num -> num) -> num -> (num -> num) -> bool) t =
  (t = Quiet \/ (?n b j y. talk t E n b j y /\ (0 < j ==> (?k. j <= k /\ E n b k y))));

define kept_word (E:num -> (num -> num) -> num -> (num -> num) -> bool) t =
  (good E t \/ (?c t0. t = Exit c t0 /\ good E t0 /\ (c = 0 ==> (?x t1. t0 = Got 0 x t1 /\ idle E t1))));

theorem talk_open: !t E n b j y. talk t E n b j y ==> ~closed t
proof
  apply trace_induct
  { intro; unfold_at h1 [talk_def]; absurd }
  { intro; have cl "closed (Got x0 x1 x2)" { assumption }; unfold_at cl [closed_def]; absurd }
  { intro; have cl "closed (Put x0 x1 x2)" { assumption }; unfold_at cl [closed_def]; absurd }
  { intro; unfold_at h2 [talk_def]; absurd }
  { intro; unfold_at h2 [talk_def]; absurd }
qed

theorem idle_open: !E t. idle E t ==> ~closed t
proof
  intro1; intro1; intro1
  have i "idle E t" { assumption }
  unfold_at i [idle_def]
  have d "t = Quiet \/ (?n b k y. talk t E n b k y /\ E n b k y)" { assumption }
  cases d
  { have e "t = Quiet" { assumption }; rewrite [e]; simp [closed_def] }
  { apply talk_open "t" "E" "n" "b" "k" "y"; assumption }
qed

theorem idle_good: !E t. idle E t ==> good E t
proof
  intro
  have i "idle E t" { assumption }
  unfold_at i [idle_def]
  have d "t = Quiet \/ (?n b k y. talk t E n b k y /\ E n b k y)" { assumption }
  unfold [good_def]
  cases d
  { left; assumption }
  { right; exists "n" "b" "k" "y"; split { assumption } { intro; exists "k"; split { arith } { assumption } } }
qed

theorem talk_got: !E t n (b:num -> num) (x:num -> num) (y:num -> num).
  idle E t /\ (!i. i < n ==> b i = x i) ==> talk (Got n x t) E n b 0 y
proof
  intro
  have i "idle E t" { assumption }
  unfold_at i [idle_def]
  unfold [talk_def]; conjs >> { simp | assumption }
qed

theorem talk_put: !E t n0 (b0:num -> num) j (y:num -> num) n (x:num -> num).
  talk t E n0 b0 j y /\ (!i. i < n ==> y (j + i) = x i) ==> talk (Put n x t) E n0 b0 (j + n) y
proof
  intro; unfold [talk_def]; exists "j"; conjs >> { simp | assumption }
qed

theorem kept_fail: !E t c. good E t /\ ~(c = 0) ==> kept_word E (Exit c t)
proof
  intro; unfold [kept_word_def]; right; exists "c" "t"; conjs { simp } { assumption } { intro; absurd }
qed

theorem kept_end: !E t (x:num -> num). idle E t ==> kept_word E (Exit 0 (Got 0 x t))
proof
  intro; unfold [kept_word_def]; right; exists "0" "Got 0 x t"; conjs
  { simp }
  { unfold [good_def]; right; exists "0" "x" "0" "x"; split { apply talk_got { assumption } { intro; simp } } { intro; have f "0 < 0" { assumption }; arith } }
  { intro; exists "x" "t"; split { simp } { assumption } }
qed

define serve_split off =
  Cons (Adr 19 off) (Cons (Movz 21 1024) (Cons (Mul 21 21 21) (Cons (Add 24 19 21) (Cons (Movz 0 0) (Cons (Mov 1 19) (Cons (Subi 2 21 1) (Cons (Movz 8 63) (Cons Undefined (Cons (Cmp 2 0) (Cons (Blo 96) (Cons (Cbz 0 104) (Cons (Mov 20 0) (Cons (Mov 0 19) (Cons (Mov 1 20) (Cons (Mov 2 24) (Cons (Mov 3 21) (Cons (Adr 9 88) (Cons (Blr 9) (Cons (Mov 22 0) (Cons (Cmp 21 22) (Cons (Blo 52) (Cons (Movz 23 0) (Cons (Cmp 23 22) (Cons (Bhs 18446744073709551536) (Cons (Movz 0 1) (Cons (Add 1 24 23) (Cons (Sub 2 22 23) (Cons (Movz 8 64) (Cons Undefined (Cons (Cmp 2 0) (Cons (Blo 12) (Cons (Add 23 23 0) (Cons (Branch 18446744073709551576) (Cons (Movz 0 2) (Cons (Movz 8 93) (Cons Undefined (Cons (Movz 8 93) (Cons Undefined (Nil)))))))))))))))))))))))))))))))))))))));

theorem serve_first_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  WADD p off = B ==>
  ?u. reaches f R W (Mach r z c (p) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (serve_split off) f p" { assumption }
  unfold_at t [serve_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  run_to "p + 32" [] >> { { at_pc "p + 32"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem serve_first: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  WADD p off = B ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576))" { apply serve_first_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576" { apply at_reach "f" "R" "W" "Mach r z c (p) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem serve_bad_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 144 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (serve_split off) f p" { assumption }
  unfold_at t [serve_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have no "~(r 0 <= r 2)" { intro; arith }
  run_to "p + 144" [] >> { { at_pc "p + 144"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem serve_bad: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 144 /\ k 8 = 93 /\ k 0 = 2))" { apply serve_bad_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 36) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem serve_bad2_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 120) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 144 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (serve_split off) f p" { assumption }
  unfold_at t [serve_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have no "~(r 0 <= r 2)" { intro; arith }
  run_to "p + 144" [] >> { { at_pc "p + 144"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem serve_bad2: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 2 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 120) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 144 /\ k 8 = 93 /\ k 0 = 2))" { apply serve_bad2_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 120) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem serve_eof_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 0 = 0 /\ 0 <= r 2 ==>
  ?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 152 /\ k 8 = 93 /\ k 0 = 0))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (serve_split off) f p" { assumption }
  unfold_at t [serve_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have le "r 0 <= r 2" { arith }
  run_to "p + 152" [] >> { { at_pc "p + 152"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem serve_eof: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 0 = 0 /\ 0 <= r 2 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 152 /\ kk 8 = 93 /\ kk 0 = 0
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 152 /\ k 8 = 93 /\ k 0 = 0))" { apply serve_eof_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 152 /\ kk 8 = 93 /\ kk 0 = 0" { apply at_reach "f" "R" "W" "Mach r z c (p + 36) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem serve_call_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 0 <= r 2 /\ 0 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 156 /\ k 30 = p + 76 /\ k 0 = B /\ k 1 = r 0 /\ k 2 = B + 1048576 /\ k 3 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (serve_split off) f p" { assumption }
  unfold_at t [serve_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  have nf "~(r 0 = 0)" { intro; arith }
  run_to "p + 156" [] >> { { at_pc "p + 156"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem serve_call: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 0 <= r 2 /\ 0 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 156 /\ kk 30 = p + 76 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 36) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ p1 = p + 156 /\ k 30 = p + 76 /\ k 0 = B /\ k 1 = r 0 /\ k 2 = B + 1048576 /\ k 3 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576))" { apply serve_call_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 156 /\ kk 30 = p + 76 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576" { apply at_reach "f" "R" "W" "Mach r z c (p + 36) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem serve_back_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 ==>
  ?u. reaches f R W (Mach r z c (p + 76) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ ((p1 = p + 144 /\ k 8 = 93 /\ k 0 = 2) \/ (p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ r 0 = 0) \/ (p1 = p + 116 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 /\ k 2 = k 22))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (serve_split off) f p" { assumption }
  unfold_at t [serve_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  run_to "p + 144" "p + 32" "p + 116" [] >> { { at_pc "p + 144"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 32"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 116"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem serve_back: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 76) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2) \/ (pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ r 0 = 0) \/ (pp = p + 116 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B + 1048576 /\ kk 2 = kk 22))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 76) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ ((p1 = p + 144 /\ k 8 = 93 /\ k 0 = 2) \/ (p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ r 0 = 0) \/ (p1 = p + 116 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 /\ k 2 = k 22))))" { apply serve_back_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 76) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2) \/ (pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ r 0 = 0) \/ (pp = p + 116 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B + 1048576 /\ kk 2 = kk 22))" { apply at_reach "f" "R" "W" "Mach r z c (p + 76) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 76) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem serve_wrote_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?u. reaches f R W (Mach r z c (p + 120) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ ((p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ r 23 + r 0 = r 22) \/ (p1 = p + 116 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 22 /\ k 23 = r 23 + r 0 /\ k 23 < k 22 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (serve_split off) f p" { assumption }
  unfold_at t [serve_split_def, installed_def, add_assoc]
  have big "2097152 < WORD" { arith [WORD_def] }
  run_to "p + 32" "p + 116" [] >> { { at_pc "p + 32"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 116"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem serve_wrote: !f R W p off B (r:num -> num) z c h nf vf.
  installed (serve_split off) f p /\ p + 160 < WORD /\ (!y. r y < WORD) /\ B + 2097152 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ r 23 + r 0 = r 22) \/ (pp = p + 116 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 120) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 32 = r 32 /\ ((p1 = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ r 23 + r 0 = r 22) \/ (p1 = p + 116 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 22 = r 22 /\ k 23 = r 23 + r 0 /\ k 23 < k 22 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22))))" { apply serve_wrote_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ r 23 + r 0 = r 22) \/ (pp = p + 116 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))" { apply at_reach "f" "R" "W" "Mach r z c (p + 120) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

define serve_env R W p e off B sp fp (E:num -> (num -> num) -> num -> (num -> num) -> bool) (h0:num -> num) =
  (installed (serve_split off) (within p e (fetch h0)) p /\
   svc h0 (p + 32) /\ svc h0 (p + 116) /\ svc h0 (p + 144) /\ svc h0 (p + 152) /\
   untouched W p e /\ p + 160 <= e /\ e < WORD /\ WADD p off = B /\ B + 2097152 < WORD /\
   (!i. i < 2097152 ==> R (B + i) /\ W (B + i)) /\
   (!h r z w nf vf. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\ r 32 = fp /\ r 30 = p + 76 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 ==>
     ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w (p + 156) h nf vf) (Mach k z1 w1 (p + 76) h1 nf1 vf1) /\ E (r 1) (\i. h (B + i)) (k 0) (\i. h1 (B + 1048576 + i)) /\ abi k r /\ (!q. ~W q ==> h1 q = h q)));

define sv_read p B (E:num -> (num -> num) -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc =
  (pc = p + 32 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ idle E t);

define sv_write p B (E:num -> (num -> num) -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc (h:num -> num) =
  (pc = p + 116 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 23 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22 /\
   (?n0 b0. talk t E n0 b0 (k 23) (\i. h (B + 1048576 + i)) /\ E n0 b0 (k 22) (\i. h (B + 1048576 + i))));

define sv_exit p (E:num -> (num -> num) -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc =
  ((pc = p + 144 \/ pc = p + 152) /\ k 8 = 93 /\ (closed t /\ kept_word E t \/ ~closed t /\ good E t /\ kept_word E (Exit (k 0) t)));

define serve_at p B sp fp (E:num -> (num -> num) -> num -> (num -> num) -> bool) (W:num -> bool) (h0:num -> num) s t =
  at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\
    (sv_read p B E t k pc \/ sv_write p B E t k pc h \/ sv_exit p E t k pc));

theorem serve_stop: !R W p e off B sp fp E h0 r z c pc h t nf vf. serve_env R W p e off B sp fp E h0 ==>
  serve_at p B sp fp E W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro
  have env "serve_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [serve_env_def]
  have sa "serve_at p B sp fp E W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at sa [serve_at_def, at_def]
  have st "sv_read p B E t r pc \/ sv_write p B E t r pc h \/ sv_exit p E t r pc" { assumption }
  cases st
  { have x "sv_read p B E t r pc" { assumption }; unfold_at x [sv_read_def]
    have pe "pc = p + 32" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "sv_write p B E t r pc h" { assumption }; unfold_at x [sv_write_def]
    have pe "pc = p + 116" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "sv_exit p E t r pc" { assumption }; unfold_at x [sv_exit_def]
    have pd "pc = p + 144 \/ pc = p + 152" { assumption }
    cases pd
    { have pe "pc = p + 144" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 152" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } } }
qed

theorem serve_kept: !p B sp fp E W h0 s t. serve_at p B sp fp E W h0 s t ==> kept_word E t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t. at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ (sv_read p B E t k pc \/ sv_write p B E t k pc h \/ sv_exit p E t k pc)) ==> kept_word E t"
    { apply mach_induct; intro
      have sa "at (Mach x0 x1 x2 x3 x4 x5 x6) (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ (sv_read p B E t k pc \/ sv_write p B E t k pc h \/ sv_exit p E t k pc))" { assumption }
      unfold_at sa [at_def]
      have st "sv_read p B E t x0 x3 \/ sv_write p B E t x0 x3 x4 \/ sv_exit p E t x0 x3" { assumption }
      cases st
      { have x "sv_read p B E t x0 x3" { assumption }; unfold_at x [sv_read_def]
        unfold [kept_word_def]; left; apply idle_good; assumption }
      { have x "sv_write p B E t x0 x3 x4" { assumption }; unfold_at x [sv_write_def]
        unfold [kept_word_def, good_def]; left; right; exists "n0" "b0" "x0 23" "\i. (x4:num -> num) (B + 1048576 + i)"; split { assumption } { intro; exists "x0 22"; split { arith } { assumption } } }
      { have x "sv_exit p E t x0 x3" { assumption }; unfold_at x [sv_exit_def]
        have cd "closed t /\ kept_word E t \/ ~closed t /\ good E t /\ kept_word E (Exit (x0 0) t)" { assumption }
        cases cd { assumption } { unfold [kept_word_def]; left; assumption } } }
  intro; apply all "s" "t"; have sa "serve_at p B sp fp E W h0 s t" { assumption }; unfold_at sa [serve_at_def]; assumption
qed

theorem serve_wait: !R W p B sp fp E h0 s k z c pc h t nf vf.
  runs R W s (Mach k z c pc h nf vf) /\ (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\
  (sv_read p B E t k pc \/ sv_write p B E t k pc h \/ sv_exit p E t k pc) ==> waits R W (serve_at p B sp fp E W h0) s t
proof
  intro; unfold [waits_def]; exists "Mach k z c pc h nf vf"; split { assumption } { unfold [serve_at_def, at_def]; conjs >> assumption }
qed

theorem sv_fail: !p E t (k:num -> num) pc. pc = p + 144 /\ k 8 = 93 /\ k 0 = 2 /\ good E t /\ ~closed t ==> sv_exit p E t k pc
proof
  intro
  have e2 "(k:num -> num) 0 = 2" { assumption }
  unfold [sv_exit_def]; conjs
  { left; assumption }
  { assumption }
  { right; conjs { assumption } { assumption } { rewrite [e2]; apply kept_fail >> { assumption | arith } } }
qed

theorem serve_fail36: !R W p e off B sp fp E h0 r z c h t nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\ r 2 < r 0 /\ good E t /\ ~closed t ==>
  waits R W (serve_at p B sp fp E W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "serve_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [serve_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply serve_bad "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply serve_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 36) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply sv_fail >> assumption } }
qed

theorem serve_fail120: !R W p e off B sp fp E h0 r z c h t nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\ r 2 < r 0 /\ good E t /\ ~closed t ==>
  waits R W (serve_at p B sp fp E W h0) (Mach r z c (p + 120) h nf vf) t
proof
  intro
  have env "serve_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [serve_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 144 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply serve_bad2 "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply serve_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 120) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply sv_fail >> assumption } }
qed

theorem serve_end: !R W p e off B sp fp E h0 r z c h t nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\ r 0 = 0 /\ good E t /\ ~closed t /\ kept_word E (Exit 0 t) ==>
  waits R W (serve_at p B sp fp E W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "serve_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [serve_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 152 /\ kk 8 = 93 /\ kk 0 = 0"
    { apply serve_eof "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have e0 "kk 0 = 0" { assumption }
  apply serve_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 36) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { right; right; unfold [sv_exit_def]; conjs { right; assumption } { assumption } { right; conjs { assumption } { assumption } { rewrite [e0]; assumption } } } }
qed

theorem serve_main: !R W p e off B sp fp E h0 r z c h t nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\ r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 0 <= r 2 /\ 0 < r 0 /\ r 2 + 1 = 1048576 /\
  (!y. talk t E (r 0) (\i. h (B + i)) 0 y) ==>
  waits R W (serve_at p B sp fp E W h0) (Mach r z c (p + 36) h nf vf) t
proof
  intro
  have env "serve_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [serve_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have main "!g r z w nf vf. (!q. ~W q ==> g q = (h0:num -> num) q) /\ fine r g /\ r 31 = sp /\ r 32 = fp /\ r 30 = p + 76 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 ==> (?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 156) g nf vf) (Mach k z1 w1 (p + 76) g1 nf1 vf1) /\ (E:num -> (num -> num) -> num -> (num -> num) -> bool) (r 1) (\i. g (B + i)) (k 0) (\i. g1 (B + 1048576 + i)) /\ abi k r /\ (!q. ~W q ==> g1 q = g q))" { assumption }
  have tk "!y. talk t E (r 0) (\i. (h:num -> num) (B + i)) 0 y" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 156 /\ kk 30 = p + 76 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576"
    { apply serve_call "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have pe "pp = p + 156" { assumption }
  have ru0 "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  unfold_at ru0 [pe]
  have ru1 "runs R W (Mach r z c (p + 36) h nf vf) (Mach kk zz cc (p + 156) h nff vff)" { assumption }
  obtain "?k2 z2 w2 g2 nf2 vf2. runs R W (Mach kk zz cc (p + 156) h nff vff) (Mach k2 z2 w2 (p + 76) g2 nf2 vf2) /\ (E:num -> (num -> num) -> num -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) (k2 0) (\i. g2 (B + 1048576 + i)) /\ abi k2 kk /\ (!q. ~W q ==> g2 q = h q)"
    { apply main "h" "kk" "zz" "cc" >> { assumption | arith | { unfold [fine_def]; split >> assumption } } }
  have ru2 "runs R W (Mach kk zz cc (p + 156) h nff vff) (Mach k2 z2 w2 (p + 76) g2 nf2 vf2)" { assumption }
  have fs "fines (Mach k2 z2 w2 (p + 76) g2 nf2 vf2)" { apply runs_fine "R" "W" "Mach kk zz cc (p + 156) h nff vff" { assumption } { unfold [fines_def, fine_def]; split >> assumption } }
  unfold_at fs [fines_def, fine_def]
  have ab "abi k2 kk" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k2 y = kk y" { assumption }
  have a19 "k2 19 = kk 19" { apply keep; left; split >> arith }
  have a21 "k2 21 = kk 21" { apply keep; left; split >> arith }
  have a24 "k2 24 = kk 24" { apply keep; left; split >> arith }
  have a31 "k2 31 = kk 31" { apply keep; left; split >> arith }
  have a32 "k2 32 = kk 32" { apply keep; left; split >> arith }
  have m2 "!q. ~W q ==> (g2:num -> num) q = h q" { assumption }
  have same2 "!q. ~W q ==> (g2:num -> num) q = h0 q" { intro; have a "(g2:num -> num) q = h q" { apply m2; assumption }; rewrite [a]; apply same; assumption }
  obtain "?k3 z3 c3 p3 nf3 vf3. reaches (within p e (fetch h0)) R W (Mach k2 z2 w2 (p + 76) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3) /\ (!y. k3 y < WORD) /\ k3 31 = k2 31 /\ k3 32 = k2 32 /\ ((p3 = p + 144 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 32 /\ k3 8 = 63 /\ k3 0 = 0 /\ k3 1 = B /\ k3 2 + 1 = 1048576 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k2 0 = 0) \/ (p3 = p + 116 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22))"
    { apply serve_back "within p e (fetch h0)" "R" "W" "p" "off" "B" "k2" "z2" "w2" "g2" "nf2" "vf2" >> { assumption | arith } }
  have ru3 "runs R W (Mach k2 z2 w2 (p + 76) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same2; assumption } }
  have ru23 "runs R W (Mach kk zz cc (p + 156) h nff vff) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply runs_trans "R" "W" "Mach kk zz cc (p + 156) h nff vff" "Mach k2 z2 w2 (p + 76) g2 nf2 vf2" { assumption } { assumption } }
  have ru "runs R W (Mach r z c (p + 36) h nf vf) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply runs_trans "R" "W" "Mach r z c (p + 36) h nf vf" "Mach kk zz cc (p + 156) h nff vff" { assumption } { assumption } }
  have nc "~closed t" { apply talk_open "t" "E" "r 0" "\i. (h:num -> num) (B + i)" "0" "\i:num. 0"; apply tk }
  have way "(p3 = p + 144 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 32 /\ k3 8 = 63 /\ k3 0 = 0 /\ k3 1 = B /\ k3 2 + 1 = 1048576 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k2 0 = 0) \/ (p3 = p + 116 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22)" { assumption }
  have e1 "kk 1 = r 0" { assumption }
  have ev0 "(E:num -> (num -> num) -> num -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) (k2 0) (\i. g2 (B + 1048576 + i))" { assumption }
  unfold_at ev0 [e1]
  have ev "(E:num -> (num -> num) -> num -> (num -> num) -> bool) (r 0) (\i. h (B + i)) (k2 0) (\i. g2 (B + 1048576 + i))" { assumption }
  apply serve_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 36) h nf vf" "k3" "z3" "c3" "p3" "g2" "t" "nf3" "vf3" >> { assumption | arith |
    { cases way
      { right; right; apply sv_fail >> { assumption | { unfold [good_def]; right; exists "r 0" "\i. (h:num -> num) (B + i)" "0" "\i:num. 0"; split { apply tk } { intro; have f "0 < 0" { assumption }; arith } } } }
      { left; have r0 "k2 0 = 0" { assumption }
        unfold_at ev [r0]
        unfold [sv_read_def]; conjs >> { assumption | arith | { unfold [idle_def]; right; exists "r 0" "\i. (h:num -> num) (B + i)" "0" "\i. (g2:num -> num) (B + 1048576 + i)"; split { apply tk } { assumption } } } }
      { right; left; have e23 "k3 23 = 0" { assumption }; have e22 "k3 22 = k2 0" { assumption }
        unfold [sv_write_def]; conjs >> { assumption | arith | { exists "r 0" "\i. (h:num -> num) (B + i)"; rewrite [e23, e22]; split { apply tk } { assumption } } } } } }
qed

theorem serve_wrote_on: !R W p e off B sp fp E h0 r z c h t nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 32 = fp /\ r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 /\
  (?n b. talk t E n b (r 23 + r 0) (\i. h (B + 1048576 + i)) /\ E n b (r 22) (\i. h (B + 1048576 + i))) ==>
  waits R W (serve_at p B sp fp E W h0) (Mach r z c (p + 120) h nf vf) t
proof
  intro
  have env "serve_env R W p e off B sp fp E h0" { assumption }
  unfold_at env [serve_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ ((pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ r 23 + r 0 = r 22) \/ (pp = p + 116 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))"
    { apply serve_wrote "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 120) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have way "(pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ r 23 + r 0 = r 22) \/ (pp = p + 116 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22)" { assumption }
  have sd "talk t E n b (r 23 + r 0) (\i. (h:num -> num) (B + 1048576 + i))" { assumption }
  apply serve_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c (p + 120) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { cases way
      { left; have ee "r 23 + r 0 = r 22" { assumption }
        unfold_at sd [ee]
        unfold [sv_read_def]; conjs >> { assumption | arith | { unfold [idle_def]; right; exists "n" "b" "r 22" "\i. (h:num -> num) (B + 1048576 + i)"; split >> assumption } } }
      { right; left; have e23 "kk 23 = r 23 + r 0" { assumption }; have e22 "kk 22 = r 22" { assumption }
        unfold [sv_write_def]; conjs >> { assumption | arith | { exists "n" "b"; rewrite [e23, e22]; split >> assumption } } } } }
qed

theorem kept_end2: !E t n (x:num -> num). idle E t ==> ~(0 < n) ==> kept_word E (Exit 0 (Got n x t))
proof
  intro; have e "n = 0" { arith }; rewrite [e]; apply kept_end; assumption
qed

theorem serve_got: !R W p e off B sp fp E h0 k z c h t n (b:num -> num) (g:num -> num) nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\
  k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 2 + 1 = 1048576 /\ idle E t /\
  n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (B + i)) /\
  (!q. g q = (if B <= q /\ q < B + n then b (DIFF q B) else h q)) ==>
  waits R W (serve_at p B sp fp E W h0) (Mach (UPDATE k 0 n) z c (p + 36) g nf vf) (Got n b t)
proof
  intro
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have hb "!q. (h:num -> num) q < 256" { assumption }
  have bb "!i. (b:num -> num) i < 256" { assumption }
  have ww "!i. i < n ==> W (B + i)" { assumption }
  have gv "!q. (g:num -> num) q = (if B <= q /\ q < B + n then b (DIFF q B) else h q)" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have gs "!q. (g:num -> num) q < 256" { intro; rewrite [gv]; cases "B <= q /\ q < B + n" { simp; apply bb } { simp; apply hb } }
  have gw "!q. ~W q ==> (g:num -> num) q = h0 q"
    { intro
      have nr "~(B <= q /\ q < B + n)"
        { intro
          obtain "?j. q = B + j" { exists "DIFF q B"; apply diff_spec; arith }
          have qe "q = B + j" { assumption }
          have w "W q" { rewrite [qe]; apply ww; arith }
          absurd }
      rewrite [gv]; simp [nr]; apply same; assumption }
  have tk "!y. talk (Got n b t) E n (\i. (g:num -> num) (B + i)) 0 y"
    { intro; apply talk_got { assumption }
      { intro; have in "B <= B + i /\ B + i < B + n" { split >> arith }
        have d "DIFF (B + i) B = i" { apply diff_cancel }
        simp []; rewrite [gv]; simp [in, d] } }
  cases "0 < n"
  { apply serve_main "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> { { have a "UPDATE k 0 n 0 = n" { simp [update_at] }; rewrite [a]; apply tk } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { apply serve_end "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> {
      { unfold [good_def]; right; exists "n" "\i. (g:num -> num) (B + i)" "0" "\i:num. 0"; split { apply tk } { intro; have f "0 < 0" { assumption }; arith } } |
      { apply talk_open "Got n b t" "E" "n" "\i. (g:num -> num) (B + i)" "0" "\i:num. 0"; apply tk } |
      { apply kept_end2 >> assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
qed

theorem serve_move_read: !R W p e off B sp fp E h0 k z c pc h t s1 t1 nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ sv_read p B E t k pc /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (serve_at p B sp fp E W h0) s1 t1
proof
  intro
  have rd "sv_read p B E t k pc" { assumption }
  unfold_at rd [sv_read_def]
  have pe "pc = p + 32" { assumption }
  have p4 "pc + 4 = p + 36" { arith }
  have k1 "k 1 = B" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def, k1]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (B + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if B <= q /\ q < B + n then b (DIFF q (B)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (B + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (B + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if B <= q /\ q < B + n then (b:num -> num) (DIFF q B) else h q) nf vf" { assumption }
    have t1e "t1 = Got n b t" { assumption }
    rewrite [s1e, t1e, p4]
    apply serve_got "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "k" "z" "c" "h" "t" "n" "b" "(\q. if B <= q /\ q < B + n then (b:num -> num) (DIFF q B) else h q)" "nf" "vf" >> { assumption | { intro; simp [] } } }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply serve_fail36 "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply idle_good; assumption } | { apply idle_open "E"; assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem serve_move_write: !R W p e off B sp fp E h0 k z c pc h t s1 t1 nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ sv_write p B E t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (serve_at p B sp fp E W h0) s1 t1
proof
  intro
  have wr "sv_write p B E t k pc h" { assumption }
  unfold_at wr [sv_write_def]
  have pe "pc = p + 116" { assumption }
  have p4 "pc + 4 = p + 120" { arith }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  have tk "talk t E n0 b0 (k 23) (\i. (h:num -> num) (B + 1048576 + i))" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = Put n (\i. (h:num -> num) (k 1 + i)) t" { assumption }
    rewrite [s1e, t1e, p4]
    have sp2 "talk (Put n (\i. (h:num -> num) (k 1 + i)) t) E n0 b0 (k 23 + n) (\i. (h:num -> num) (B + 1048576 + i))"
      { apply talk_put { assumption } { intro; simp []; have e "B + 1048576 + (k 23 + i) = B + 1048576 + k 23 + i" { arith }; rewrite [e] } }
    apply serve_wrote_on "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 n" "z" "c" "h" "Put n (\i. (h:num -> num) (k 1 + i)) t" "nf" "vf" >> {
      { exists "n0" "b0"; split
        { have a "UPDATE k 0 n 23 + UPDATE k 0 n 0 = k 23 + n" { simp [update_at, update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 22 = k 22" { simp [update_same] }; rewrite [a]; assumption } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply serve_fail120 "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> {
      { unfold [good_def]; right; exists "n0" "b0" "k 23" "\i. (h:num -> num) (B + 1048576 + i)"; split { assumption } { intro; exists "k 22"; split { arith } { assumption } } } |
      { apply talk_open "t" "E" "n0" "b0" "k 23" "\i. (h:num -> num) (B + 1048576 + i)"; assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem serve_move_exit: !R W p e off B sp fp E h0 k z c pc h t s1 t1 nf vf.
  serve_env R W p e off B sp fp E h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ k 32 = fp /\ sv_exit p E t k pc /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (serve_at p B sp fp E W h0) s1 t1
proof
  intro
  have ex "sv_exit p E t k pc" { assumption }
  unfold_at ex [sv_exit_def]
  have pd "pc = p + 144 \/ pc = p + 152" { assumption }
  have td "closed t /\ kept_word E t \/ ~closed t /\ good E t /\ kept_word E (Exit (k 0) t)" { assumption }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have d "k 8 = 63 \/ k 8 = 64" { assumption }; cases d { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd } { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd } }
  { have s1e "s1 = Mach k z c pc h nf vf" { assumption }
    have t1e "t1 = Exit (k 0) t" { assumption }
    have nc "~closed t" { assumption }
    rewrite [s1e, t1e]
    apply serve_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach k z c pc h nf vf" "k" "z" "c" "pc" "h" "Exit (k 0) t" "nf" "vf" >> { assumption | { apply runs_rule1 } |
      { right; right; unfold [sv_exit_def]; conjs { assumption } { assumption } { left; split { simp [closed_def] } { cases td { absurd } { assumption } } } } } }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem serve_stop2: !R W p e off B sp fp E h0. serve_env R W p e off B sp fp E h0 ==>
  !r z c pc h t nf vf. serve_at p B sp fp E W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro; apply serve_stop "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "r" "z" "c" "pc" "h" "t" "nf" "vf" >> assumption
qed

theorem serve_move: !R W p e off B sp fp E h0. serve_env R W p e off B sp fp E h0 ==>
  !s t s1 t1. serve_at p B sp fp E W h0 s t /\ tnext s R W t s1 t1 ==> waits R W (serve_at p B sp fp E W h0) s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t s1 t1. serve_at p B sp fp E W h0 s t ==> tnext s R W t s1 t1 ==> waits R W (serve_at p B sp fp E W h0) s1 t1"
    { apply mach_induct; intro
      have sa "serve_at p B sp fp E W h0 (Mach x0 x1 x2 x3 x4 x5 x6) t" { assumption }
      have sv "svc x4 x3" { apply serve_stop "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" >> assumption }
      unfold_at sa [serve_at_def, at_def]
      have st "sv_read p B E t x0 x3 \/ sv_write p B E t x0 x3 x4 \/ sv_exit p E t x0 x3" { assumption }
      cases st
      { apply serve_move_read "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { apply serve_move_write "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { apply serve_move_exit "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption } }
  intro; apply all "s" "t" "s1" "t1" >> assumption
qed

theorem serve_split_traces: !R W p e off B sp fp E h0 r z c nf vf.
  serve_env R W p e off B sp fp E h0 /\ fine r h0 /\ r 31 = sp /\ r 32 = fp ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> kept_word E t2
proof
  intro
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  have init "waits R W (serve_at p B sp fp E W h0) (Mach r z c p h0 nf vf) Quiet"
    { have env "serve_env R W p e off B sp fp E h0" { assumption }
      unfold_at env [serve_env_def]
      obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp h0 nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 32 = r 32 /\ pp = p + 32 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576"
        { apply serve_first "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h0" "nf" "vf" >> { assumption | arith } }
      have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp h0 nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
      apply serve_wait "R" "W" "p" "B" "sp" "fp" "E" "h0" "Mach r z c p h0 nf vf" "kk" "zz" "cc" "pp" "h0" "Quiet" "nff" "vff" >> { assumption | arith | { intro; simp } |
        { left; unfold [sv_read_def]; conjs >> { assumption | arith | { simp [idle_def] } } } } }
  have last "waits R W (serve_at p B sp fp E W h0) s2 t2"
    { have k "!s t s2 t2. treaches R W s t s2 t2 ==> waits R W (serve_at p B sp fp E W h0) s t ==> waits R W (serve_at p B sp fp E W h0) s2 t2"
        { apply stations "R" "W" "serve_at p B sp fp E W h0"
          { apply serve_stop2 "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0"; assumption }
          { apply serve_move "R" "W" "p" "e" "off" "B" "sp" "fp" "E" "h0"; assumption } }
      apply k "Mach r z c p h0 nf vf" "Quiet" "s2" "t2" >> assumption }
  unfold_at last [waits_def]
  apply serve_kept "p" "B" "sp" "fp" "E" "W" "h0" "u" "t2"; assumption
qed

theorem serve_split_env: !R W p e off B sp fp n (Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) h0.
  installed (serve_split off) (within p e (fetch h0)) p /\
  svc h0 (p + 32) /\ svc h0 (p + 116) /\ svc h0 (p + 144) /\ svc h0 (p + 152) /\
  untouched W p e /\ p + 160 <= e /\ e < WORD /\ WADD p off = B /\ B + 2097152 < WORD /\
  (!i. i < 2097152 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)) /\
  MOD sp 16 = 0 /\ n <= sp /\ (!q. sp <= q + n /\ q < sp ==> R q /\ W q) /\
  (!h r z w nf vf. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ stack R W r n /\ r 32 = fp /\
     r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + n /\ r 0 + i < r 31)) /\
     r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + n /\ r 2 + i < r 31)) /\
     (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 ==>
     ?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 156) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\
       (?u. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ Ens (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)) /\ abi k r /\
       (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x)) ==>
  serve_env R W p e off B sp fp (\a b k y. ?o u. (!i. i < 1048576 ==> y i = u i) /\ Ens a b 1048576 o u k) h0
proof
  intro
  have main "!h r z w nf vf. (!q. ~W q ==> h q = (h0:num -> num) q) /\ fine r h /\ stack R W r n /\ r 32 = fp /\ r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + n /\ r 0 + i < r 31)) /\ r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + n /\ r 2 + i < r 31)) /\ (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 ==> (?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 156) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x))" { assumption }
  have buf "!i. i < 2097152 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)" { assumption }
  have stk "!q. sp <= q + n /\ q < sp ==> R q /\ W q" { assumption }
  unfold [serve_env_def]; conjs >> { assumption |
    { intro; use buf "i"; split >> assumption } |
    { intro
      have r31 "r 31 = sp" { assumption }
      have r30 "r 30 = p + 76" { assumption }
      have r0 "r 0 = B" { assumption }
      have r2 "r 2 = B + 1048576" { assumption }
      have r3 "r 3 = 1048576" { assumption }
      obtain "?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 156) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x)"
        { apply main >> { assumption | arith |
            { unfold [stack_def]; rewrite [r31]; conjs >> assumption } |
            { intro; rewrite [r0, r31]; have il "i < 2097152" { arith }; use buf "i"; split >> assumption } |
            { intro; rewrite [r2, r31]; have e "B + 1048576 + i = B + (1048576 + i)" { arith }; rewrite [e]; have il "1048576 + i < 2097152" { arith }; use buf "1048576 + i"; conjs >> assumption } |
            { intro; intro; arith } } }
      have ru "runs R W (Mach r z w (p + 156) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1)" { assumption }
      unfold_at ru [r30]
      have fr "!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> (g1:num -> num) x = h x" { assumption }
      have ou "!i. i < r 3 ==> (g1:num -> num) (r 2 + i) = u i" { assumption }
      have en "(Ens:num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)" { assumption }
      exists "k" "z1" "w1" "g1" "nf1" "vf1"; conjs
      { assumption }
      { exists "view r h 2" "u"; split
        { intro; have a "(g1:num -> num) (r 2 + i) = u i" { apply ou; arith }; unfold_at a [r2]; assumption }
        { have v "view r h 0 = (\i. (h:num -> num) (B + i))" { unfold [view_def]; rewrite [r0] }
          unfold_at en [v, r3]; assumption } }
      { assumption }
      { intro; apply fr
        { intro; have a1 "sp <= q + n" { arith }; have a2 "q < sp" { arith }; use stk "q"; have w "W q" { assumption }; absurd }
        { intro
          obtain "?j. q = r 2 + j" { exists "DIFF q (r 2)"; apply diff_spec; arith }
          have qe "q = r 2 + j" { assumption }
          have d "q = B + (1048576 + j)" { arith }
          have il "1048576 + j < 2097152" { arith }
          use buf "1048576 + j"
          have w "W q" { rewrite [d]; assumption }
          absurd } } } }
qed

primrec chat:
  (!E S0 n (b:num -> num) (s:num -> num) j (y:num -> num). chat Quiet (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) n b s j y <=> F) /\
  (!k (x:num -> num) t E S0 n (b:num -> num) (s:num -> num) j (y:num -> num). chat (Got k x t) (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) n b s j y <=>
    j = 0 /\ n = k /\ (!i. i < k ==> b i = x i) /\ (t = Quiet /\ S0 s \/ (?n1 b1 s1 k1 y1. chat t E S0 n1 b1 s1 k1 y1 /\ E n1 b1 s1 k1 y1 s))) /\
  (!k (x:num -> num) t E S0 n (b:num -> num) (s:num -> num) j (y:num -> num). chat (Put k x t) (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) n b s j y <=>
    (?m. j = m + k /\ (!i. i < k ==> y (m + i) = x i) /\ chat t E S0 n b s m y)) /\
  (!c t E S0 n (b:num -> num) (s:num -> num) j (y:num -> num). chat (Exit c t) (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) n b s j y <=> F) /\
  (!k m (x:num -> num) t E S0 n (b:num -> num) (s:num -> num) j (y:num -> num). chat (Sys k m x t) (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) n b s j y <=> F);

define calm (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) t (s:num -> num) =
  (t = Quiet /\ S0 s \/ (?n b s1 k y. chat t E S0 n b s1 k y /\ E n b s1 k y s));

define fair (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) t =
  (t = Quiet \/ (?n b s j y. chat t E S0 n b s j y /\ (0 < j ==> (?k s2. j <= k /\ E n b s k y s2))));

define kept_state (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) t =
  (fair E S0 t \/ (?c t0. t = Exit c t0 /\ fair E S0 t0 /\ (c = 0 ==> (?x t1 s. t0 = Got 0 x t1 /\ calm E S0 t1 s))));

theorem chat_open: !t E S0 n b s j y. chat t E S0 n b s j y ==> ~closed t
proof
  apply trace_induct
  { intro; unfold_at h1 [chat_def]; absurd }
  { intro; have cl "closed (Got x0 x1 x2)" { assumption }; unfold_at cl [closed_def]; absurd }
  { intro; have cl "closed (Put x0 x1 x2)" { assumption }; unfold_at cl [closed_def]; absurd }
  { intro; unfold_at h2 [chat_def]; absurd }
  { intro; unfold_at h2 [chat_def]; absurd }
qed

theorem calm_open: !E S0 t s. calm E S0 t s ==> ~closed t
proof
  intro1; intro1; intro1; intro1; intro1
  have i "calm E S0 t s" { assumption }
  unfold_at i [calm_def]
  have d "t = Quiet /\ S0 s \/ (?n b s1 k y. chat t E S0 n b s1 k y /\ E n b s1 k y s)" { assumption }
  cases d
  { have e "t = Quiet" { assumption }; rewrite [e]; simp [closed_def] }
  { apply chat_open "t" "E" "S0" "n" "b" "s1" "k" "y"; assumption }
qed

theorem calm_fair: !E S0 t s. calm E S0 t s ==> fair E S0 t
proof
  intro
  have i "calm E S0 t s" { assumption }
  unfold_at i [calm_def]
  have d "t = Quiet /\ S0 s \/ (?n b s1 k y. chat t E S0 n b s1 k y /\ E n b s1 k y s)" { assumption }
  unfold [fair_def]
  cases d
  { left; assumption }
  { right; exists "n" "b" "s1" "k" "y"; split { assumption } { intro; exists "k" "s"; split { arith } { assumption } } }
qed

theorem chat_got: !E S0 t n (b:num -> num) (x:num -> num) (s:num -> num) (y:num -> num).
  calm E S0 t s /\ (!i. i < n ==> b i = x i) ==> chat (Got n x t) E S0 n b s 0 y
proof
  intro
  have i "calm E S0 t s" { assumption }
  unfold_at i [calm_def]
  unfold [chat_def]; conjs >> { simp | assumption }
qed

theorem chat_put: !E S0 t n0 (b0:num -> num) (s:num -> num) j (y:num -> num) n (x:num -> num).
  chat t E S0 n0 b0 s j y /\ (!i. i < n ==> y (j + i) = x i) ==> chat (Put n x t) E S0 n0 b0 s (j + n) y
proof
  intro; unfold [chat_def]; exists "j"; conjs >> { simp | assumption }
qed

theorem kept_state_fail: !E S0 t c. fair E S0 t /\ ~(c = 0) ==> kept_state E S0 (Exit c t)
proof
  intro; unfold [kept_state_def]; right; exists "c" "t"; conjs { simp } { assumption } { intro; absurd }
qed

theorem kept_state_end: !E S0 t (x:num -> num) (s:num -> num). calm E S0 t s ==> kept_state E S0 (Exit 0 (Got 0 x t))
proof
  intro; unfold [kept_state_def]; right; exists "0" "Got 0 x t"; conjs
  { simp }
  { unfold [fair_def]; right; exists "0" "x" "s" "0" "x"; split { apply chat_got { assumption } { intro; simp } } { intro; have f "0 < 0" { assumption }; arith } }
  { intro; exists "x" "t" "s"; split { simp } { assumption } }
qed

theorem kept_state_end2: !E S0 t n (x:num -> num) (s:num -> num). calm E S0 t s ==> ~(0 < n) ==> kept_state E S0 (Exit 0 (Got n x t))
proof
  intro; have e "n = 0" { arith }; rewrite [e]; apply kept_state_end "E" "S0" "t" "x" "s"; assumption
qed

define keep_code off =
  Cons (Adr 19 off) (Cons (Movz 21 1024) (Cons (Mul 21 21 21) (Cons (Add 24 19 21) (Cons (Add 25 24 21) (Cons (Movz 0 0) (Cons (Mov 1 19) (Cons (Subi 2 21 1) (Cons (Movz 8 63) (Cons Undefined (Cons (Cmp 2 0) (Cons (Blo 104) (Cons (Cbz 0 112) (Cons (Mov 20 0) (Cons (Mov 0 19) (Cons (Mov 1 20) (Cons (Mov 2 24) (Cons (Mov 3 21) (Cons (Mov 4 25) (Cons (Mov 5 21) (Cons (Adr 9 88) (Cons (Blr 9) (Cons (Mov 22 0) (Cons (Cmp 21 22) (Cons (Blo 52) (Cons (Movz 23 0) (Cons (Cmp 23 22) (Cons (Bhs 18446744073709551528) (Cons (Movz 0 1) (Cons (Add 1 24 23) (Cons (Sub 2 22 23) (Cons (Movz 8 64) (Cons Undefined (Cons (Cmp 2 0) (Cons (Blo 12) (Cons (Add 23 23 0) (Cons (Branch 18446744073709551576) (Cons (Movz 0 2) (Cons (Movz 8 93) (Cons Undefined (Cons (Movz 8 93) (Cons Undefined (Nil))))))))))))))))))))))))))))))))))))))))));

theorem keep_first_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  WADD p off = B ==>
  ?u. reaches f R W (Mach r z c (p) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 36 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (keep_code off) f p" { assumption }
  unfold_at t [keep_code_def, installed_def, add_assoc]
  have big "3145728 < WORD" { arith [WORD_def] }
  run_to "p + 36" [] >> { { at_pc "p + 36"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem keep_first: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  WADD p off = B ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 36 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152))" { apply keep_first_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152" { apply at_reach "f" "R" "W" "Mach r z c (p) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem keep_bad_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 2 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 40) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 156 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (keep_code off) f p" { assumption }
  unfold_at t [keep_code_def, installed_def, add_assoc]
  have big "3145728 < WORD" { arith [WORD_def] }
  have no "~(r 0 <= r 2)" { intro; arith }
  run_to "p + 156" [] >> { { at_pc "p + 156"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem keep_bad: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 2 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 40) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 156 /\ k 8 = 93 /\ k 0 = 2))" { apply keep_bad_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 40) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem keep_bad2_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 2 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 132) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 156 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (keep_code off) f p" { assumption }
  unfold_at t [keep_code_def, installed_def, add_assoc]
  have big "3145728 < WORD" { arith [WORD_def] }
  have no "~(r 0 <= r 2)" { intro; arith }
  run_to "p + 156" [] >> { { at_pc "p + 156"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem keep_bad2: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 2 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 132) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 156 /\ k 8 = 93 /\ k 0 = 2))" { apply keep_bad2_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 132) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem keep_eof_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 0 = 0 /\ 0 <= r 2 ==>
  ?u. reaches f R W (Mach r z c (p + 40) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 164 /\ k 8 = 93 /\ k 0 = 0))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (keep_code off) f p" { assumption }
  unfold_at t [keep_code_def, installed_def, add_assoc]
  have big "3145728 < WORD" { arith [WORD_def] }
  have le "r 0 <= r 2" { arith }
  run_to "p + 164" [] >> { { at_pc "p + 164"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem keep_eof: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 0 = 0 /\ 0 <= r 2 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 164 /\ kk 8 = 93 /\ kk 0 = 0
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 40) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 164 /\ k 8 = 93 /\ k 0 = 0))" { apply keep_eof_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 164 /\ kk 8 = 93 /\ kk 0 = 0" { apply at_reach "f" "R" "W" "Mach r z c (p + 40) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem keep_call_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 0 <= r 2 /\ 0 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 40) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 168 /\ k 30 = p + 88 /\ k 0 = B /\ k 1 = r 0 /\ k 2 = B + 1048576 /\ k 3 = 1048576 /\ k 4 = B + 2097152 /\ k 5 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (keep_code off) f p" { assumption }
  unfold_at t [keep_code_def, installed_def, add_assoc]
  have big "3145728 < WORD" { arith [WORD_def] }
  have nf "~(r 0 = 0)" { intro; arith }
  run_to "p + 168" [] >> { { at_pc "p + 168"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem keep_call: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 0 <= r 2 /\ 0 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 168 /\ kk 30 = p + 88 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 40) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 168 /\ k 30 = p + 88 /\ k 0 = B /\ k 1 = r 0 /\ k 2 = B + 1048576 /\ k 3 = 1048576 /\ k 4 = B + 2097152 /\ k 5 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152))" { apply keep_call_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 168 /\ kk 30 = p + 88 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152" { apply at_reach "f" "R" "W" "Mach r z c (p + 40) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem keep_back_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 ==>
  ?u. reaches f R W (Mach r z c (p + 88) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ ((p1 = p + 156 /\ k 8 = 93 /\ k 0 = 2) \/ (p1 = p + 36 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ r 0 = 0) \/ (p1 = p + 128 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 /\ k 2 = k 22))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (keep_code off) f p" { assumption }
  unfold_at t [keep_code_def, installed_def, add_assoc]
  have big "3145728 < WORD" { arith [WORD_def] }
  run_to "p + 156" "p + 36" "p + 128" [] >> { { at_pc "p + 156"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 36"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 128"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem keep_back: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 88) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ ((pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2) \/ (pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ r 0 = 0) \/ (pp = p + 128 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B + 1048576 /\ kk 2 = kk 22))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 88) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ ((p1 = p + 156 /\ k 8 = 93 /\ k 0 = 2) \/ (p1 = p + 36 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ r 0 = 0) \/ (p1 = p + 128 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 /\ k 2 = k 22))))" { apply keep_back_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 88) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ ((pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2) \/ (pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ r 0 = 0) \/ (pp = p + 128 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B + 1048576 /\ kk 2 = kk 22))" { apply at_reach "f" "R" "W" "Mach r z c (p + 88) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 88) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem keep_wrote_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?u. reaches f R W (Mach r z c (p + 132) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ ((p1 = p + 36 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ r 23 + r 0 = r 22) \/ (p1 = p + 128 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 22 = r 22 /\ k 23 = r 23 + r 0 /\ k 23 < k 22 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (keep_code off) f p" { assumption }
  unfold_at t [keep_code_def, installed_def, add_assoc]
  have big "3145728 < WORD" { arith [WORD_def] }
  run_to "p + 36" "p + 128" [] >> { { at_pc "p + 36"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } | { at_pc "p + 128"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem keep_wrote: !f R W p off B (r:num -> num) z c h nf vf.
  installed (keep_code off) f p /\ p + 172 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ ((pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ r 23 + r 0 = r 22) \/ (pp = p + 128 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 132) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ ((p1 = p + 36 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ r 23 + r 0 = r 22) \/ (p1 = p + 128 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 22 = r 22 /\ k 23 = r 23 + r 0 /\ k 23 < k 22 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22))))" { apply keep_wrote_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ ((pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ r 23 + r 0 = r 22) \/ (pp = p + 128 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))" { apply at_reach "f" "R" "W" "Mach r z c (p + 132) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

define keep_env R W p e off B sp (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) (J:(num -> num) -> bool) (h0:num -> num) =
  (installed (keep_code off) (within p e (fetch h0)) p /\
   svc h0 (p + 36) /\ svc h0 (p + 128) /\ svc h0 (p + 156) /\ svc h0 (p + 164) /\
   untouched W p e /\ p + 172 <= e /\ e < WORD /\ WADD p off = B /\ B + 3145728 < WORD /\
   (!i. i < 3145728 ==> R (B + i) /\ W (B + i)) /\
   (!h r z w nf vf. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\ r 30 = p + 88 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ r 4 = B + 2097152 /\ r 5 = 1048576 /\ J (\i. h (B + 2097152 + i)) ==>
     ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w (p + 168) h nf vf) (Mach k z1 w1 (p + 88) h1 nf1 vf1) /\
       (!v. (!i. v i = h (B + 2097152 + i)) ==> E (r 1) (\i. h (B + i)) v (k 0) (\i. h1 (B + 1048576 + i)) (\i. h1 (B + 2097152 + i))) /\ J (\i. h1 (B + 2097152 + i)) /\ abi k r /\ (!q. ~W q ==> h1 q = h q)));

define kv_read p B (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) (J:(num -> num) -> bool) (t:trace) (k:num -> num) pc (h:num -> num) =
  (pc = p + 36 /\ k 8 = 63 /\ k 0 = 0 /\ k 1 = B /\ k 2 + 1 = 1048576 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ J (\i. h (B + 2097152 + i)) /\
   (?st. (!i. st i = h (B + 2097152 + i)) /\ calm E S0 t st));

define kv_write p B (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) (J:(num -> num) -> bool) (t:trace) (k:num -> num) pc (h:num -> num) =
  (pc = p + 128 /\ k 8 = 64 /\ k 0 = 1 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 23 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + 1048576 + k 23 /\ k 2 + k 23 = k 22 /\ J (\i. h (B + 2097152 + i)) /\
   (?n0 b0 st0 st1. chat t E S0 n0 b0 st0 (k 23) (\i. h (B + 1048576 + i)) /\ E n0 b0 st0 (k 22) (\i. h (B + 1048576 + i)) st1 /\ (!i. st1 i = h (B + 2097152 + i))));

define kv_exit p (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) (t:trace) (k:num -> num) pc =
  ((pc = p + 156 \/ pc = p + 164) /\ k 8 = 93 /\ (closed t /\ kept_state E S0 t \/ ~closed t /\ fair E S0 t /\ kept_state E S0 (Exit (k 0) t)));

define keep_at p B sp (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (S0:(num -> num) -> bool) (J:(num -> num) -> bool) (W:num -> bool) (h0:num -> num) s t =
  at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ (kv_read p B E S0 J t k pc h \/ kv_write p B E S0 J t k pc h \/ kv_exit p E S0 t k pc));

theorem keep_stop: !R W p e off B sp E S0 J h0 r z c pc h t nf vf. keep_env R W p e off B sp E S0 J h0 ==>
  keep_at p B sp E S0 J W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro
  have env "keep_env R W p e off B sp E S0 J h0" { assumption }
  unfold_at env [keep_env_def]
  have sa "keep_at p B sp E S0 J W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at sa [keep_at_def, at_def]
  have st "kv_read p B E S0 J t r pc h \/ kv_write p B E S0 J t r pc h \/ kv_exit p E S0 t r pc" { assumption }
  cases st
  { have x "kv_read p B E S0 J t r pc h" { assumption }; unfold_at x [kv_read_def]
    have pe "pc = p + 36" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "kv_write p B E S0 J t r pc h" { assumption }; unfold_at x [kv_write_def]
    have pe "pc = p + 128" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "kv_exit p E S0 t r pc" { assumption }; unfold_at x [kv_exit_def]
    have pd "pc = p + 156 \/ pc = p + 164" { assumption }
    cases pd
    { have pe "pc = p + 156" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 164" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } } }
qed

theorem keep_kept: !p B sp E S0 J W h0 s t. keep_at p B sp E S0 J W h0 s t ==> kept_state E S0 t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t. at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ (kv_read p B E S0 J t k pc h \/ kv_write p B E S0 J t k pc h \/ kv_exit p E S0 t k pc)) ==> kept_state E S0 t"
    { apply mach_induct; intro
      have sa "at (Mach x0 x1 x2 x3 x4 x5 x6) (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ (kv_read p B E S0 J t k pc h \/ kv_write p B E S0 J t k pc h \/ kv_exit p E S0 t k pc))" { assumption }
      unfold_at sa [at_def]
      have st "kv_read p B E S0 J t x0 x3 x4 \/ kv_write p B E S0 J t x0 x3 x4 \/ kv_exit p E S0 t x0 x3" { assumption }
      cases st
      { have x "kv_read p B E S0 J t x0 x3 x4" { assumption }; unfold_at x [kv_read_def]
        unfold [kept_state_def]; left; apply calm_fair "E" "S0" "t" "st"; assumption }
      { have x "kv_write p B E S0 J t x0 x3 x4" { assumption }; unfold_at x [kv_write_def]
        unfold [kept_state_def, fair_def]; left; right; exists "n0" "b0" "st0" "x0 23" "\i. (x4:num -> num) (B + 1048576 + i)"; split { assumption } { intro; exists "x0 22" "st1"; split { arith } { assumption } } }
      { have x "kv_exit p E S0 t x0 x3" { assumption }; unfold_at x [kv_exit_def]
        have cd "closed t /\ kept_state E S0 t \/ ~closed t /\ fair E S0 t /\ kept_state E S0 (Exit (x0 0) t)" { assumption }
        cases cd { assumption } { unfold [kept_state_def]; left; assumption } } }
  intro; apply all "s" "t"; have sa "keep_at p B sp E S0 J W h0 s t" { assumption }; unfold_at sa [keep_at_def]; assumption
qed

theorem keep_wait: !R W p B sp E S0 J h0 s k z c pc h t nf vf.
  runs R W s (Mach k z c pc h nf vf) /\ (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\
  (kv_read p B E S0 J t k pc h \/ kv_write p B E S0 J t k pc h \/ kv_exit p E S0 t k pc) ==> waits R W (keep_at p B sp E S0 J W h0) s t
proof
  intro; unfold [waits_def]; exists "Mach k z c pc h nf vf"; split { assumption } { unfold [keep_at_def, at_def]; conjs >> assumption }
qed

theorem kv_fail: !p E S0 t (k:num -> num) pc. pc = p + 156 /\ k 8 = 93 /\ k 0 = 2 /\ fair E S0 t /\ ~closed t ==> kv_exit p E S0 t k pc
proof
  intro
  have e2 "(k:num -> num) 0 = 2" { assumption }
  unfold [kv_exit_def]; conjs
  { left; assumption }
  { assumption }
  { right; conjs { assumption } { assumption } { rewrite [e2]; apply kept_state_fail >> { assumption | arith } } }
qed

theorem keep_fail40: !R W p e off B sp E S0 J h0 r z c h t nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 2 < r 0 /\ fair E S0 t /\ ~closed t ==>
  waits R W (keep_at p B sp E S0 J W h0) (Mach r z c (p + 40) h nf vf) t
proof
  intro
  have env "keep_env R W p e off B sp E S0 J h0" { assumption }
  unfold_at env [keep_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply keep_bad "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply keep_wait "R" "W" "p" "B" "sp" "E" "S0" "J" "h0" "Mach r z c (p + 40) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply kv_fail >> assumption } }
qed

theorem keep_fail132: !R W p e off B sp E S0 J h0 r z c h t nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 2 < r 0 /\ fair E S0 t /\ ~closed t ==>
  waits R W (keep_at p B sp E S0 J W h0) (Mach r z c (p + 132) h nf vf) t
proof
  intro
  have env "keep_env R W p e off B sp E S0 J h0" { assumption }
  unfold_at env [keep_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 156 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply keep_bad2 "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply keep_wait "R" "W" "p" "B" "sp" "E" "S0" "J" "h0" "Mach r z c (p + 132) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; right; apply kv_fail >> assumption } }
qed

theorem keep_end: !R W p e off B sp E S0 J h0 r z c h t nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 0 = 0 /\ fair E S0 t /\ ~closed t /\ kept_state E S0 (Exit 0 t) ==>
  waits R W (keep_at p B sp E S0 J W h0) (Mach r z c (p + 40) h nf vf) t
proof
  intro
  have env "keep_env R W p e off B sp E S0 J h0" { assumption }
  unfold_at env [keep_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 164 /\ kk 8 = 93 /\ kk 0 = 0"
    { apply keep_eof "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have e0 "kk 0 = 0" { assumption }
  apply keep_wait "R" "W" "p" "B" "sp" "E" "S0" "J" "h0" "Mach r z c (p + 40) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { right; right; unfold [kv_exit_def]; conjs { right; assumption } { assumption } { right; conjs { assumption } { assumption } { rewrite [e0]; assumption } } } }
qed

theorem keep_main: !R W p e off B sp E S0 J h0 r z c h t nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 0 <= r 2 /\ 0 < r 0 /\ r 2 + 1 = 1048576 /\ J (\i. h (B + 2097152 + i)) /\
  (?st. (!i. st i = h (B + 2097152 + i)) /\ (!y. chat t E S0 (r 0) (\i. h (B + i)) st 0 y)) ==>
  waits R W (keep_at p B sp E S0 J W h0) (Mach r z c (p + 40) h nf vf) t
proof
  intro
  have env "keep_env R W p e off B sp E S0 J h0" { assumption }
  unfold_at env [keep_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have main "!g r z w nf vf. (!q. ~W q ==> g q = (h0:num -> num) q) /\ fine r g /\ r 31 = sp /\ r 30 = p + 88 /\ r 0 = B /\ r 1 < 1048576 /\ r 2 = B + 1048576 /\ r 3 = 1048576 /\ r 4 = B + 2097152 /\ r 5 = 1048576 /\ J (\i. g (B + 2097152 + i)) ==> (?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 168) g nf vf) (Mach k z1 w1 (p + 88) g1 nf1 vf1) /\ (!v. (!i. v i = g (B + 2097152 + i)) ==> (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (r 1) (\i. g (B + i)) v (k 0) (\i. g1 (B + 1048576 + i)) (\i. g1 (B + 2097152 + i))) /\ J (\i. g1 (B + 2097152 + i)) /\ abi k r /\ (!q. ~W q ==> g1 q = g q))" { assumption }
  have tk "!y. chat t E S0 (r 0) (\i. (h:num -> num) (B + i)) st 0 y" { assumption }
  have sth "!i. (st:num -> num) i = h (B + 2097152 + i)" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 168 /\ kk 30 = p + 88 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1048576 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152"
    { apply keep_call "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have pe "pp = p + 168" { assumption }
  have ru0 "runs R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  unfold_at ru0 [pe]
  have ru1 "runs R W (Mach r z c (p + 40) h nf vf) (Mach kk zz cc (p + 168) h nff vff)" { assumption }
  obtain "?k2 z2 w2 g2 nf2 vf2. runs R W (Mach kk zz cc (p + 168) h nff vff) (Mach k2 z2 w2 (p + 88) g2 nf2 vf2) /\ (!v. (!i. v i = h (B + 2097152 + i)) ==> (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) v (k2 0) (\i. g2 (B + 1048576 + i)) (\i. g2 (B + 2097152 + i))) /\ J (\i. g2 (B + 2097152 + i)) /\ abi k2 kk /\ (!q. ~W q ==> g2 q = h q)"
    { apply main "h" "kk" "zz" "cc" >> { assumption | arith | { unfold [fine_def]; split >> assumption } } }
  have ru2 "runs R W (Mach kk zz cc (p + 168) h nff vff) (Mach k2 z2 w2 (p + 88) g2 nf2 vf2)" { assumption }
  have fs "fines (Mach k2 z2 w2 (p + 88) g2 nf2 vf2)" { apply runs_fine "R" "W" "Mach kk zz cc (p + 168) h nff vff" { assumption } { unfold [fines_def, fine_def]; split >> assumption } }
  unfold_at fs [fines_def, fine_def]
  have ab "abi k2 kk" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k2 y = kk y" { assumption }
  have a19 "k2 19 = kk 19" { apply keep; left; split >> arith }
  have a21 "k2 21 = kk 21" { apply keep; left; split >> arith }
  have a24 "k2 24 = kk 24" { apply keep; left; split >> arith }
  have a25 "k2 25 = kk 25" { apply keep; left; split >> arith }
  have a31 "k2 31 = kk 31" { apply keep; left; split >> arith }
  have m2 "!q. ~W q ==> (g2:num -> num) q = h q" { assumption }
  have same2 "!q. ~W q ==> (g2:num -> num) q = h0 q" { intro; have a "(g2:num -> num) q = h q" { apply m2; assumption }; rewrite [a]; apply same; assumption }
  obtain "?k3 z3 c3 p3 nf3 vf3. reaches (within p e (fetch h0)) R W (Mach k2 z2 w2 (p + 88) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3) /\ (!y. k3 y < WORD) /\ k3 31 = k2 31 /\ ((p3 = p + 156 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 36 /\ k3 8 = 63 /\ k3 0 = 0 /\ k3 1 = B /\ k3 2 + 1 = 1048576 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 25 = B + 2097152 /\ k2 0 = 0) \/ (p3 = p + 128 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 25 = B + 2097152 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22))"
    { apply keep_back "within p e (fetch h0)" "R" "W" "p" "off" "B" "k2" "z2" "w2" "g2" "nf2" "vf2" >> { assumption | arith } }
  have ru3 "runs R W (Mach k2 z2 w2 (p + 88) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same2; assumption } }
  have ru23 "runs R W (Mach kk zz cc (p + 168) h nff vff) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply runs_trans "R" "W" "Mach kk zz cc (p + 168) h nff vff" "Mach k2 z2 w2 (p + 88) g2 nf2 vf2" { assumption } { assumption } }
  have ru "runs R W (Mach r z c (p + 40) h nf vf) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply runs_trans "R" "W" "Mach r z c (p + 40) h nf vf" "Mach kk zz cc (p + 168) h nff vff" { assumption } { assumption } }
  have nc "~closed t" { apply chat_open "t" "E" "S0" "r 0" "\i. (h:num -> num) (B + i)" "st" "0" "\i:num. 0"; apply tk }
  have way "((p3 = p + 156 /\ k3 8 = 93 /\ k3 0 = 2) \/ (p3 = p + 36 /\ k3 8 = 63 /\ k3 0 = 0 /\ k3 1 = B /\ k3 2 + 1 = 1048576 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 25 = B + 2097152 /\ k2 0 = 0) \/ (p3 = p + 128 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 19 = B /\ k3 21 = 1048576 /\ k3 24 = B + 1048576 /\ k3 25 = B + 2097152 /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B + 1048576 /\ k3 2 = k3 22))" { assumption }
  have e1 "kk 1 = r 0" { assumption }
  have evall "!v. (!i. v i = (h:num -> num) (B + 2097152 + i)) ==> (E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) v (k2 0) (\i. g2 (B + 1048576 + i)) (\i. g2 (B + 2097152 + i))" { assumption }
  have ev0 "(E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (kk 1) (\i. h (B + i)) st (k2 0) (\i. g2 (B + 1048576 + i)) (\i. g2 (B + 2097152 + i))" { apply evall; assumption }
  unfold_at ev0 [e1]
  have ev "(E:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) (r 0) (\i. h (B + i)) st (k2 0) (\i. g2 (B + 1048576 + i)) (\i. g2 (B + 2097152 + i))" { assumption }
  apply keep_wait "R" "W" "p" "B" "sp" "E" "S0" "J" "h0" "Mach r z c (p + 40) h nf vf" "k3" "z3" "c3" "p3" "g2" "t" "nf3" "vf3" >> { assumption | arith |
    { cases way
      { right; right; apply kv_fail >> { assumption | { unfold [fair_def]; right; exists "r 0" "\i. (h:num -> num) (B + i)" "st" "0" "\i:num. 0"; split { apply tk } { intro; have f "0 < 0" { assumption }; arith } } } }
      { left; have r0 "k2 0 = 0" { assumption }
        unfold_at ev [r0]
        unfold [kv_read_def]; conjs >> { assumption | arith | { exists "\i. (g2:num -> num) (B + 2097152 + i)"; split { intro; simp [] } { unfold [calm_def]; right; exists "r 0" "\i. (h:num -> num) (B + i)" "st" "0" "\i. (g2:num -> num) (B + 1048576 + i)"; split { apply tk } { assumption } } } } }
      { right; left; have e23 "k3 23 = 0" { assumption }; have e22 "k3 22 = k2 0" { assumption }
        unfold [kv_write_def]; conjs >> { assumption | arith | { exists "r 0" "\i. (h:num -> num) (B + i)" "st" "\i. (g2:num -> num) (B + 2097152 + i)"; rewrite [e23, e22]; conjs { apply tk } { assumption } { intro; simp [] } } } } } }
qed

theorem keep_wrote_on: !R W p e off B sp E S0 J h0 r z c h t nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 /\ J (\i. h (B + 2097152 + i)) /\
  (?n b st0 st1. chat t E S0 n b st0 (r 23 + r 0) (\i. h (B + 1048576 + i)) /\ E n b st0 (r 22) (\i. h (B + 1048576 + i)) st1 /\ (!i. st1 i = h (B + 2097152 + i))) ==>
  waits R W (keep_at p B sp E S0 J W h0) (Mach r z c (p + 132) h nf vf) t
proof
  intro
  have env "keep_env R W p e off B sp E S0 J h0" { assumption }
  unfold_at env [keep_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ ((pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ r 23 + r 0 = r 22) \/ (pp = p + 128 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))"
    { apply keep_wrote "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 132) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have way "((pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ r 23 + r 0 = r 22) \/ (pp = p + 128 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 22 = r 22 /\ kk 23 = r 23 + r 0 /\ kk 23 < kk 22 /\ kk 1 = B + 1048576 + kk 23 /\ kk 2 + kk 23 = kk 22))" { assumption }
  have sd "chat t E S0 n b st0 (r 23 + r 0) (\i. (h:num -> num) (B + 1048576 + i))" { assumption }
  apply keep_wait "R" "W" "p" "B" "sp" "E" "S0" "J" "h0" "Mach r z c (p + 132) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { cases way
      { left; have ee "r 23 + r 0 = r 22" { assumption }
        unfold_at sd [ee]
        unfold [kv_read_def]; conjs >> { assumption | arith | { exists "st1"; split { assumption } { unfold [calm_def]; right; exists "n" "b" "st0" "r 22" "\i. (h:num -> num) (B + 1048576 + i)"; split >> assumption } } } }
      { right; left; have e23 "kk 23 = r 23 + r 0" { assumption }; have e22 "kk 22 = r 22" { assumption }
        unfold [kv_write_def]; conjs >> { assumption | arith | { exists "n" "b" "st0" "st1"; rewrite [e23, e22]; conjs >> assumption } } } } }
qed

theorem keep_got: !R W p e off B sp E S0 J h0 k z c h t n (b:num -> num) (g:num -> num) nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\
  k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 2 + 1 = 1048576 /\ J (\i. h (B + 2097152 + i)) /\ (?st. (!i. st i = h (B + 2097152 + i)) /\ calm E S0 t st) /\
  n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (B + i)) /\
  (!q. g q = (if B <= q /\ q < B + n then b (DIFF q B) else h q)) ==>
  waits R W (keep_at p B sp E S0 J W h0) (Mach (UPDATE k 0 n) z c (p + 40) g nf vf) (Got n b t)
proof
  intro
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have hb "!q. (h:num -> num) q < 256" { assumption }
  have bb "!i. (b:num -> num) i < 256" { assumption }
  have ww "!i. i < n ==> W (B + i)" { assumption }
  have gv "!q. (g:num -> num) q = (if B <= q /\ q < B + n then b (DIFF q B) else h q)" { assumption }
  have sth "!i. (st:num -> num) i = h (B + 2097152 + i)" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have gs "!q. (g:num -> num) q < 256" { intro; rewrite [gv]; cases "B <= q /\ q < B + n" { simp; apply bb } { simp; apply hb } }
  have gw "!q. ~W q ==> (g:num -> num) q = h0 q"
    { intro
      have nr "~(B <= q /\ q < B + n)"
        { intro
          obtain "?j. q = B + j" { exists "DIFF q B"; apply diff_spec; arith }
          have qe "q = B + j" { assumption }
          have w "W q" { rewrite [qe]; apply ww; arith }
          absurd }
      rewrite [gv]; simp [nr]; apply same; assumption }
  have gst "!i. (st:num -> num) i = g (B + 2097152 + i)"
    { intro; have nr "~(B <= B + 2097152 + i /\ B + 2097152 + i < B + n)" { intro; arith }; rewrite [gv, sth]; simp [nr] }
  have jg "J (\i. (g:num -> num) (B + 2097152 + i))"
    { have eq "(\i. (g:num -> num) (B + 2097152 + i)) = (\i. h (B + 2097152 + i))"
        { ext; have nr "~(B <= B + 2097152 + x /\ B + 2097152 + x < B + n)" { intro; arith }; { { rewrite [gv]; simp [nr] } | { simp []; rewrite [gv]; simp [nr] } } }
      rewrite [eq]; assumption }
  have tk "!y. chat (Got n b t) E S0 n (\i. (g:num -> num) (B + i)) st 0 y"
    { intro; apply chat_got { assumption }
      { intro; have in "B <= B + i /\ B + i < B + n" { split >> arith }
        have d "DIFF (B + i) B = i" { apply diff_cancel }
        simp []; rewrite [gv]; simp [in, d] } }
  cases "0 < n"
  { apply keep_main "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> { { exists "st"; split { assumption } { have a "UPDATE k 0 n 0 = n" { simp [update_at] }; rewrite [a]; apply tk } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { apply keep_end "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "UPDATE k 0 n" "z" "c" "g" "Got n b t" "nf" "vf" >> {
      { unfold [fair_def]; right; exists "n" "\i. (g:num -> num) (B + i)" "st" "0" "\i:num. 0"; split { apply tk } { intro; have f "0 < 0" { assumption }; arith } } |
      { apply chat_open "Got n b t" "E" "S0" "n" "\i. (g:num -> num) (B + i)" "st" "0" "\i:num. 0"; apply tk } |
      { apply kept_state_end2 "E" "S0" "t" "n" "b" "st" >> assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
qed

theorem keep_move_read: !R W p e off B sp E S0 J h0 k z c pc h t s1 t1 nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ kv_read p B E S0 J t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (keep_at p B sp E S0 J W h0) s1 t1
proof
  intro
  have rd "kv_read p B E S0 J t k pc h" { assumption }
  unfold_at rd [kv_read_def]
  have pe "pc = p + 36" { assumption }
  have p4 "pc + 4 = p + 40" { arith }
  have k1 "k 1 = B" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def, k1]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (B + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if B <= q /\ q < B + n then b (DIFF q (B)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (B + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (B + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if B <= q /\ q < B + n then (b:num -> num) (DIFF q B) else h q) nf vf" { assumption }
    have t1e "t1 = Got n b t" { assumption }
    rewrite [s1e, t1e, p4]
    apply keep_got "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "k" "z" "c" "h" "t" "n" "b" "(\q. if B <= q /\ q < B + n then (b:num -> num) (DIFF q B) else h q)" "nf" "vf" >> { assumption | { intro; simp [] } | { exists "st"; split >> assumption } } }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply keep_fail40 "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply calm_fair "E" "S0" "t" "st"; assumption } | { apply calm_open "E" "S0" "t" "st"; assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem keep_move_write: !R W p e off B sp E S0 J h0 k z c pc h t s1 t1 nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ kv_write p B E S0 J t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (keep_at p B sp E S0 J W h0) s1 t1
proof
  intro
  have wr "kv_write p B E S0 J t k pc h" { assumption }
  unfold_at wr [kv_write_def]
  have pe "pc = p + 128" { assumption }
  have p4 "pc + 4 = p + 132" { arith }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  have tk "chat t E S0 n0 b0 st0 (k 23) (\i. (h:num -> num) (B + 1048576 + i))" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = Put n (\i. (h:num -> num) (k 1 + i)) t" { assumption }
    rewrite [s1e, t1e, p4]
    have sp2 "chat (Put n (\i. (h:num -> num) (k 1 + i)) t) E S0 n0 b0 st0 (k 23 + n) (\i. (h:num -> num) (B + 1048576 + i))"
      { apply chat_put { assumption } { intro; simp []; have e "B + 1048576 + (k 23 + i) = B + 1048576 + k 23 + i" { arith }; rewrite [e] } }
    apply keep_wrote_on "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "UPDATE k 0 n" "z" "c" "h" "Put n (\i. (h:num -> num) (k 1 + i)) t" "nf" "vf" >> {
      { exists "n0" "b0" "st0" "st1"; conjs
        { have a "UPDATE k 0 n 23 + UPDATE k 0 n 0 = k 23 + n" { simp [update_at, update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 22 = k 22" { simp [update_same] }; rewrite [a]; assumption }
        { assumption } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply keep_fail132 "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> {
      { unfold [fair_def]; right; exists "n0" "b0" "st0" "k 23" "\i. (h:num -> num) (B + 1048576 + i)"; split { assumption } { intro; exists "k 22" "st1"; split { arith } { assumption } } } |
      { apply chat_open "t" "E" "S0" "n0" "b0" "st0" "k 23" "\i. (h:num -> num) (B + 1048576 + i)"; assumption } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem keep_move_exit: !R W p e off B sp E S0 J h0 k z c pc h t s1 t1 nf vf.
  keep_env R W p e off B sp E S0 J h0 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ kv_exit p E S0 t k pc /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (keep_at p B sp E S0 J W h0) s1 t1
proof
  intro
  have ex "kv_exit p E S0 t k pc" { assumption }
  unfold_at ex [kv_exit_def]
  have pd "pc = p + 156 \/ pc = p + 164" { assumption }
  have td "closed t /\ kept_state E S0 t \/ ~closed t /\ fair E S0 t /\ kept_state E S0 (Exit (k 0) t)" { assumption }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have d "k 8 = 63 \/ k 8 = 64" { assumption }; cases d { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd } { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd } }
  { have s1e "s1 = Mach k z c pc h nf vf" { assumption }
    have t1e "t1 = Exit (k 0) t" { assumption }
    have nc "~closed t" { assumption }
    rewrite [s1e, t1e]
    apply keep_wait "R" "W" "p" "B" "sp" "E" "S0" "J" "h0" "Mach k z c pc h nf vf" "k" "z" "c" "pc" "h" "Exit (k 0) t" "nf" "vf" >> { assumption | { apply runs_rule1 } |
      { right; right; unfold [kv_exit_def]; conjs { assumption } { assumption } { left; split { simp [closed_def] } { cases td { absurd } { assumption } } } } } }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem keep_stop2: !R W p e off B sp E S0 J h0. keep_env R W p e off B sp E S0 J h0 ==>
  !r z c pc h t nf vf. keep_at p B sp E S0 J W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro; apply keep_stop "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "r" "z" "c" "pc" "h" "t" "nf" "vf" >> assumption
qed

theorem keep_move: !R W p e off B sp E S0 J h0. keep_env R W p e off B sp E S0 J h0 ==>
  !s t s1 t1. keep_at p B sp E S0 J W h0 s t /\ tnext s R W t s1 t1 ==> waits R W (keep_at p B sp E S0 J W h0) s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t s1 t1. keep_at p B sp E S0 J W h0 s t ==> tnext s R W t s1 t1 ==> waits R W (keep_at p B sp E S0 J W h0) s1 t1"
    { apply mach_induct; intro
      have sa "keep_at p B sp E S0 J W h0 (Mach x0 x1 x2 x3 x4 x5 x6) t" { assumption }
      have sv "svc x4 x3" { apply keep_stop "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" >> assumption }
      unfold_at sa [keep_at_def, at_def]
      have st "kv_read p B E S0 J t x0 x3 x4 \/ kv_write p B E S0 J t x0 x3 x4 \/ kv_exit p E S0 t x0 x3" { assumption }
      cases st
      { apply keep_move_read "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { apply keep_move_write "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { apply keep_move_exit "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption } }
  intro; apply all "s" "t" "s1" "t1" >> assumption
qed

theorem keep_traces: !R W p e off B sp E S0 J h0 r z c nf vf.
  keep_env R W p e off B sp E S0 J h0 /\ fine r h0 /\ r 31 = sp /\ S0 (\i. h0 (B + 2097152 + i)) /\ J (\i. h0 (B + 2097152 + i)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> kept_state E S0 t2
proof
  intro
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  have init "waits R W (keep_at p B sp E S0 J W h0) (Mach r z c p h0 nf vf) Quiet"
    { have env "keep_env R W p e off B sp E S0 J h0" { assumption }
      unfold_at env [keep_env_def]
      obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp h0 nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 36 /\ kk 8 = 63 /\ kk 0 = 0 /\ kk 1 = B /\ kk 2 + 1 = 1048576 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152"
        { apply keep_first "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h0" "nf" "vf" >> { assumption | arith } }
      have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc pp h0 nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
      apply keep_wait "R" "W" "p" "B" "sp" "E" "S0" "J" "h0" "Mach r z c p h0 nf vf" "kk" "zz" "cc" "pp" "h0" "Quiet" "nff" "vff" >> { assumption | arith | { intro; simp } |
        { left; unfold [kv_read_def]; conjs >> { assumption | arith | { exists "\i. (h0:num -> num) (B + 2097152 + i)"; split { intro; simp [] } { unfold [calm_def]; left; split { simp } { assumption } } } } } } }
  have last "waits R W (keep_at p B sp E S0 J W h0) s2 t2"
    { have k "!s t s2 t2. treaches R W s t s2 t2 ==> waits R W (keep_at p B sp E S0 J W h0) s t ==> waits R W (keep_at p B sp E S0 J W h0) s2 t2"
        { apply stations "R" "W" "keep_at p B sp E S0 J W h0"
          { apply keep_stop2 "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0"; assumption }
          { apply keep_move "R" "W" "p" "e" "off" "B" "sp" "E" "S0" "J" "h0"; assumption } }
      apply k "Mach r z c p h0 nf vf" "Quiet" "s2" "t2" >> assumption }
  unfold_at last [waits_def]
  apply keep_kept "p" "B" "sp" "E" "S0" "J" "W" "h0" "u" "t2"; assumption
qed

theorem keep_arena_env: !R W p e off B sp n (Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) (Req:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> bool) S0 h0.
  installed (keep_code off) (within p e (fetch h0)) p /\
  svc h0 (p + 36) /\ svc h0 (p + 128) /\ svc h0 (p + 156) /\ svc h0 (p + 164) /\
  untouched W p e /\ p + 172 <= e /\ e < WORD /\ WADD p off = B /\ B + 3145728 < WORD /\
  (!i. i < 3145728 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)) /\
  MOD sp 16 = 0 /\ n <= sp /\ (!q. sp <= q + n /\ q < sp ==> R q /\ W q) /\
  (!a b o s u u2 k s2 a2 b2 o2. (Req:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> bool) a b 1048576 o 1048576 s /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) a b 1048576 o 1048576 s u u2 k /\ (!i. i < 1048576 ==> (s2:num -> num) i = u2 i) /\ a2 < 1048576 ==> Req a2 b2 1048576 o2 1048576 s2) /\
  (!h r z w nf vf. (!q. ~W q ==> h q = (h0:num -> num) q) /\ fine r h /\ stack R W r n /\ r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + n /\ r 0 + i < r 31)) /\ r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + n /\ r 2 + i < r 31)) /\ r 4 + r 5 < WORD /\ (!i. i < r 5 ==> R (r 4 + i) /\ W (r 4 + i) /\ ~(r 31 <= r 4 + i + n /\ r 4 + i < r 31)) /\ (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ (!i j. i < r 3 ==> j < r 5 ==> ~(r 2 + i = r 4 + j)) /\ (!i j. i < r 5 ==> j < r 1 ==> ~(r 4 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 /\ r 5 = 1048576 /\ (Req:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> bool) (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) ==> ?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 168) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u u2. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (!i. i < r 5 ==> g1 (r 4 + i) = u2 i) /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) u u2 (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) /\ ~(r 4 <= x /\ x < r 4 + r 5) ==> g1 x = h x)) ==>
  keep_env R W p e off B sp (\a b s k y s2. ?o s0 u u2. (!i. i < 1048576 ==> (s:num -> num) i = s0 i) /\ (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ (!i. i < 1048576 ==> (s2:num -> num) i = u2 i) /\ Ens a b 1048576 o 1048576 s0 u u2 k) S0 (\s. !a b o. a < 1048576 ==> Req a b 1048576 o 1048576 (s:num -> num)) h0
proof
  intro
  have main "!h r z w nf vf. (!q. ~W q ==> h q = (h0:num -> num) q) /\ fine r h /\ stack R W r n /\ r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + n /\ r 0 + i < r 31)) /\ r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + n /\ r 2 + i < r 31)) /\ r 4 + r 5 < WORD /\ (!i. i < r 5 ==> R (r 4 + i) /\ W (r 4 + i) /\ ~(r 31 <= r 4 + i + n /\ r 4 + i < r 31)) /\ (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ (!i j. i < r 3 ==> j < r 5 ==> ~(r 2 + i = r 4 + j)) /\ (!i j. i < r 5 ==> j < r 1 ==> ~(r 4 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 /\ r 5 = 1048576 /\ (Req:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> bool) (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) ==> (?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 168) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u u2. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (!i. i < r 5 ==> g1 (r 4 + i) = u2 i) /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) u u2 (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) /\ ~(r 4 <= x /\ x < r 4 + r 5) ==> g1 x = h x))" { assumption }
  have next "(!a b o s u u2 k s2 a2 b2 o2. (Req:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> bool) a b 1048576 o 1048576 s /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) a b 1048576 o 1048576 s u u2 k /\ (!i. i < 1048576 ==> (s2:num -> num) i = u2 i) /\ a2 < 1048576 ==> Req a2 b2 1048576 o2 1048576 s2)" { assumption }
  have buf "!i. i < 3145728 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)" { assumption }
  have stk "!q. sp <= q + n /\ q < sp ==> R q /\ W q" { assumption }
  unfold [keep_env_def]; conjs >> { assumption |
    { intro; use buf "i"; split >> assumption } |
    { intro
      have r31 "r 31 = sp" { assumption }
      have r30 "r 30 = p + 88" { assumption }
      have r0 "r 0 = B" { assumption }
      have r2 "r 2 = B + 1048576" { assumption }
      have r3 "r 3 = 1048576" { assumption }
      have r4 "r 4 = B + 2097152" { assumption }
      have r5 "r 5 = 1048576" { assumption }
      have jh "!a b o. a < 1048576 ==> (Req:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> bool) a b 1048576 o 1048576 (\i. (h:num -> num) (B + 2097152 + i))" { assumption }
      have v4 "view r h 4 = (\i. (h:num -> num) (B + 2097152 + i))" { unfold [view_def]; rewrite [r4] }
      have rq "(Req:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> bool) (r 1) (view r h 0) 1048576 (view r h 2) 1048576 (view r h 4)" { rewrite [v4]; apply jh; assumption }
      obtain "?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 168) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u u2. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (!i. i < r 5 ==> g1 (r 4 + i) = u2 i) /\ (Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) u u2 (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) /\ ~(r 4 <= x /\ x < r 4 + r 5) ==> g1 x = h x)"
        { apply main >> { assumption | arith | { rewrite [r3, r5]; assumption } |
            { unfold [stack_def]; rewrite [r31]; conjs >> assumption } |
            { intro; rewrite [r0, r31]; have il "i < 3145728" { arith }; use buf "i"; split >> assumption } |
            { intro; rewrite [r2, r31]; have e "B + 1048576 + i = B + (1048576 + i)" { arith }; rewrite [e]; have il "1048576 + i < 3145728" { arith }; use buf "1048576 + i"; conjs >> assumption } |
            { intro; rewrite [r4, r31]; have e "B + 2097152 + i = B + (2097152 + i)" { arith }; rewrite [e]; have il "2097152 + i < 3145728" { arith }; use buf "2097152 + i"; conjs >> assumption } |
            { intro; intro; arith } } }
      have ru "runs R W (Mach r z w (p + 168) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1)" { assumption }
      unfold_at ru [r30]
      have fr "!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) /\ ~(r 4 <= x /\ x < r 4 + r 5) ==> (g1:num -> num) x = h x" { assumption }
      have ou "!i. i < r 3 ==> (g1:num -> num) (r 2 + i) = u i" { assumption }
      have ou2 "!i. i < r 5 ==> (g1:num -> num) (r 4 + i) = u2 i" { assumption }
      have en "(Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) u u2 (k 0)" { assumption }
      have en2 "(Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) 1048576 (view r h 2) 1048576 (view r h 4) u u2 (k 0)" { have x "(Ens:num -> (num -> num) -> num -> (num -> num) -> num -> (num -> num) -> (num -> num) -> (num -> num) -> num -> bool) (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) u u2 (k 0)" { assumption }; unfold_at x [r3, r5]; assumption }
      exists "k" "z1" "w1" "g1" "nf1" "vf1"; conjs
      { assumption }
      { intro
        have vh "!i. (v:num -> num) i = h (B + 2097152 + i)" { assumption }
        exists "view r h 2" "view r h 4" "u" "u2"; conjs
        { intro; unfold [view_def]; rewrite [r4]; apply vh }
        { intro; have a "(g1:num -> num) (r 2 + i) = u i" { apply ou; arith }; unfold_at a [r2]; assumption }
        { intro; have a "(g1:num -> num) (r 4 + i) = u2 i" { apply ou2; arith }; unfold_at a [r4]; assumption }
        { have v0 "view r h 0 = (\i. (h:num -> num) (B + i))" { unfold [view_def]; rewrite [r0] }
          unfold_at en [v0, r3, r5]; assumption } }
      { intro; apply next "r 1" "view r h 0" "view r h 2" "view r h 4" "u" "u2" "k 0" >> { assumption |
          { intro; have a "(g1:num -> num) (r 4 + i) = u2 i" { apply ou2; arith }; unfold_at a [r4]; assumption } } }
      { assumption }
      { intro; apply fr
        { intro; have a1 "sp <= q + n" { arith }; have a2 "q < sp" { arith }; use stk "q"; have w "W q" { assumption }; absurd }
        { intro
          obtain "?j. q = r 2 + j" { exists "DIFF q (r 2)"; apply diff_spec; arith }
          have qe "q = r 2 + j" { assumption }
          have d "q = B + (1048576 + j)" { arith }
          have il "1048576 + j < 3145728" { arith }
          use buf "1048576 + j"
          have w "W q" { rewrite [d]; assumption }
          absurd }
        { intro
          obtain "?j. q = r 4 + j" { exists "DIFF q (r 4)"; apply diff_spec; arith }
          have qe "q = r 4 + j" { assumption }
          have d "q = B + (2097152 + j)" { arith }
          have il "2097152 + j < 3145728" { arith }
          use buf "2097152 + j"
          have w "W q" { rewrite [d]; assumption }
          absurd } } } }
qed

theorem sysop_stat: !r h R W v d n b m1. sysop 80 r h R W v d n b m1 ==>
  v = 0 /\ n = 16 /\ d = 16 * r 0 + 4 /\ (!i. b i < 256) /\ (!i. i < 128 ==> W (r 1 + i)) /\
  m1 = (\q. if r 1 <= q /\ q < r 1 + 128 then b (DIFF q (r 1)) else h q)
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { conjs >> assumption }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
qed

theorem sysop_stat_i: !r h R W b. (!i. b i < 256) /\ (!i. i < 128 ==> W (r 1 + i)) ==>
  sysop 80 r h R W 0 (16 * r 0 + 4) 16 b (\q. if r 1 <= q /\ q < r 1 + 128 then b (DIFF q (r 1)) else h q)
proof
  intro; unfold [sysop_def]; right; right; right; right; left; conjs >> { assumption | { simp [] } }
qed

theorem sysop_trunc: !r h R W v d n b m1. sysop 46 r h R W v d n b m1 ==> v = 0 /\ n = 1 /\ d = 16 * r 0 + 5 /\ b = (\i. r 1) /\ m1 = h
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { conjs >> assumption }
  { absurd | { contradiction; arith } }
qed

theorem sysop_trunc_i: !r h R W. sysop 46 r h R W 0 (16 * r 0 + 5) 1 (\i. r 1) h
proof
  intro; unfold [sysop_def]; right; right; right; right; right; left; conjs >> { assumption | { simp [] } }
qed

theorem sysop_wait: !r h R W v d n b m1. sysop 73 r h R W v d n b m1 ==>
  pp_args r h R W /\ pp_return (r 0) (r 1) (r 2) h m1 v /\
  d = 6 /\ n = 6 + 2 * r 1 /\ b = pp_record r h m1 v
proof
  intro; unfold_at h1 [sysop_def]; cases h1
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { absurd | { contradiction; arith } }
  { conjs >> assumption }
qed

theorem sysop_wait_i: !r h R W m1 v.
  pp_args r h R W /\ pp_return (r 0) (r 1) (r 2) h m1 v ==>
  sysop 73 r h R W v 6 (6 + 2 * r 1) (pp_record r h m1 v) m1
proof
  intro; unfold [sysop_def]; right; right; right; right; right; right; conjs >> { assumption | simp }
qed

theorem sysrun_wait: !R W r h z cy p nf vf t s1 t1. sysrun 73 r h R W z cy p nf vf t s1 t1 ==>
  ?v m1. pp_return (r 0) (r 1) (r 2) h m1 v /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf /\
    t1 = Sys 6 (6 + 2 * r 1) (pp_record r h m1 v) t
proof
  intro
  obtain "?v d n b m1. sysop 73 r h R W v d n b m1 /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf /\ t1 = Sys d n b t"
    { apply sysrun_main; conjs >> { assumption | simp } }
  have ok "pp_args r h R W /\ pp_return (r 0) (r 1) (r 2) h m1 v /\ d = 6 /\ n = 6 + 2 * r 1 /\ b = pp_record r h m1 v"
    { apply sysop_wait "r" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
  cases ok
  have event "t1 = Sys d n b t" { assumption }
  have dk "d = 6" { assumption }; have len "n = 6 + 2 * r 1" { assumption }
  have bytes "b = pp_record r h m1 v" { assumption }
  exists "v" "m1"; conjs { assumption } { assumption } { rewrite [event, dk, len, bytes] }
qed

theorem sysrun_wait_i: !R W r h z cy p nf vf t m1 v.
  pp_args r h R W /\ pp_return (r 0) (r 1) (r 2) h m1 v ==>
  sysrun 73 r h R W z cy p nf vf t (Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf)
    (Sys 6 (6 + 2 * r 1) (pp_record r h m1 v) t)
proof
  intro; unfold [sysrun_def]; left; exists "v" "6" "6 + 2 * r 1" "pp_record r h m1 v" "m1"
  conjs { apply sysop_wait_i >> assumption } { simp } { simp } { simp } { simp }
qed

theorem sysrun_stat: !R W r h z cy p nf vf t s1 t1. sysrun 80 r h R W z cy p nf vf t s1 t1 ==>
  (?b. (!i. b i < 256) /\ (!i. i < 128 ==> W (r 1 + i)) /\ (fdbound t (r 0) ==> (!j. j < 16 ==> b j = fdino t (r 0) j)) /\
     s1 = Mach (UPDATE r 0 0) z cy (p + 4) (\q. if r 1 <= q /\ q < r 1 + 128 then b (DIFF q (r 1)) else h q) nf vf /\ t1 = Sys (16 * r 0 + 4) 16 b t) \/
  (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf /\ t1 = t)
proof
  intro; unfold_at h1 [sysrun_def]; cases h1
  { left; have sp "sysop 80 r h R W v d n b m1" { assumption }
    have iv "v = 0 /\ n = 16 /\ d = 16 * r 0 + 4 /\ (!i. b i < 256) /\ (!i. i < 128 ==> W (r 1 + i)) /\ m1 = (\q. if r 1 <= q /\ q < r 1 + 128 then b (DIFF q (r 1)) else h q)" { apply sysop_stat "r" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
    cases iv
    have ve "v = 0" { assumption }
    have ne "n = 16" { assumption }
    have de "d = 16 * r 0 + 4" { assumption }
    have me "m1 = (\q. if r 1 <= q /\ q < r 1 + 128 then b (DIFF q (r 1)) else h q)" { assumption }
    have se "s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf" { assumption }
    have te "t1 = Sys d n b t" { assumption }
    have bd "fdbound t (r 0) ==> (!j. j < 16 ==> b j = fdino t (r 0) j)" { have x "80 = 80 ==> fdbound t (r 0) ==> (!j. j < 16 ==> b j = fdino t (r 0) j)" { assumption }; apply x; arith }
    exists "b"; conjs >> { assumption | { rewrite [se, me, ve] } | { rewrite [te, de, ne] } } }
  { right; exists "v"; conjs >> assumption }
  { absurd | { contradiction; arith } }
qed

theorem sysrun_trunc: !R W r h z cy p nf vf t s1 t1. sysrun 46 r h R W z cy p nf vf t s1 t1 ==>
  (s1 = Mach (UPDATE r 0 0) z cy (p + 4) h nf vf /\ t1 = Sys (16 * r 0 + 5) 1 (\i. r 1) t) \/
  (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE r 0 v) z cy (p + 4) h nf vf /\ t1 = t)
proof
  intro; unfold_at h1 [sysrun_def]; cases h1
  { left; have sp "sysop 46 r h R W v d n b m1" { assumption }
    have iv "v = 0 /\ n = 1 /\ d = 16 * r 0 + 5 /\ b = (\i:num. r 1) /\ m1 = h" { apply sysop_trunc "r" "h" "R" "W" "v" "d" "n" "b" "m1"; assumption }
    cases iv
    have ve "v = 0" { assumption }
    have ne "n = 1" { assumption }
    have de "d = 16 * r 0 + 5" { assumption }
    have be "b = (\i:num. r 1)" { assumption }
    have me "m1 = h" { assumption }
    have se "s1 = Mach (UPDATE r 0 v) z cy (p + 4) m1 nf vf" { assumption }
    have te "t1 = Sys d n b t" { assumption }
    split { rewrite [se, me, ve] } { rewrite [te, de, be, ne] } }
  { right; exists "v"; conjs >> assumption }
  { absurd | { contradiction; arith } }
qed

theorem sysrun_fail_more: !c r h R W z cy p nf vf t v. (c = 80 \/ c = 46) /\ WORD <= v + 4095 /\ v < WORD ==>
  sysrun c r h R W z cy p nf vf t (Mach (UPDATE r 0 v) z cy (p + 4) h nf vf) t
proof
  intro; unfold [sysrun_def]; right; left; split { have cc "c = 80 \/ c = 46" { assumption }; cases cc { right; left; assumption } { right; right; assumption } } { exists "v"; conjs >> { assumption | { simp [] } } }
qed
