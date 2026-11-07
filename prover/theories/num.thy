theorem all_triv [simp]: !p. (!(x:'a). p) <=> p
proof intro; split { intro; use h1 "(x:'a)"; assumption } { intro; assumption } qed

theorem ex_triv [simp]: !p. (?(x:'a). p) <=> p
proof intro; split { intro; assumption } { intro; exists "(x:'a)"; assumption } qed

theorem ex_eq [simp]: !a. ?(x:'a). x = a
proof intro; exists "a"; simp qed

theorem ex_eq2 [simp]: !a. ?(x:'a). a = x
proof intro; exists "a"; simp qed

theorem all_eq [simp]: !a P. (!(x:'a). x = a ==> P x) <=> P a
proof intro; split { intro; apply h1; simp } { intro; simp } qed

theorem all_eq2 [simp]: !a P. (!(x:'a). a = x ==> P x) <=> P a
proof intro; split { intro; apply h1; simp } { intro; simp_at h2; meson } qed

theorem ex_eq_and [simp]: !a P. (?(x:'a). x = a /\ P x) <=> P a
proof intro; split { intro; meson } { intro; exists "a"; simp } qed

theorem ex_eq_and2 [simp]: !a P. (?(x:'a). a = x /\ P x) <=> P a
proof intro; split { intro; simp } { intro; exists "a"; simp } qed

theorem eq_sym: !(x:'a) y. x = y <=> y = x
proof intro; split { intro; simp } { intro; simp } qed

define COND c (a:'a) b = @x. ((c <=> T) ==> x = a) /\ ((c <=> F) ==> x = b);

theorem select_eq: !(a:'a). (@x. x = a) = a
proof
  intro
  use select_ax "\(x:'a). x = a" "a"
  assumption
qed

theorem select_eq2: !(a:'a). (@x. a = x) = a
proof
  intro
  use select_ax "\(x:'a). a = x" "a"
  simp
qed

theorem ex_and_left [simp]: !p Q. (?(x:'a). p /\ Q x) <=> p /\ (?x. Q x)
proof intro; split { intro; conjs { assumption } { exists "x"; assumption } }
  { intro; exists "x"; conjs >> assumption } qed

theorem cond_true [simp]: !(a:'a) b. (if T then a else b) = a
proof intro; simp [COND_def, select_eq] qed

theorem cond_false [simp]: !(a:'a) b. (if F then a else b) = b
proof intro; simp [COND_def, select_eq] qed

theorem cond_same [simp]: !c (a:'a). (if c then a else a) = a
proof intro; cases "c" >> simp qed

theorem cond_app: !b (f:'a -> 'b) g x. (if b then f else g) x = (if b then f x else g x)
proof intro; cases "b:bool" { have t "b <=> T" { split { intro; simp } { intro; assumption } }; rewrite [t, cond_true] } { have t "b <=> F" { split { intro; absurd } { intro; absurd } }; rewrite [t, cond_false] } qed

theorem cond_imp: !c (x:bool) y. (if c then x else y) = ((c ==> x) /\ (~c ==> y))
proof intro; cases "c:bool" { have t "c <=> T" { split { intro; simp } { intro; assumption } }; rewrite [t, cond_true]; simp } { have t "c <=> F" { split { intro; absurd } { intro; absurd } }; rewrite [t, cond_false]; simp } qed

specify ind_suc IND_SUC infinity;

theorem ind_zero_exists: ?z. !x. ~(IND_SUC x = z)
proof
  use ind_suc
  unfold_at h2 [ONTO_def]
  meson
qed

specify ind_zero IND_0 ind_zero_exists;

define NUM_REP n = !P. P IND_0 /\ (!i. P i ==> P (IND_SUC i)) ==> P n;

theorem num_rep_zero: NUM_REP IND_0
proof unfold [NUM_REP_def]; intro; assumption qed

theorem num_rep_suc: !i. NUM_REP i ==> NUM_REP (IND_SUC i)
proof
  intro; unfold [NUM_REP_def]; intro
  unfold_at h1 [NUM_REP_def]
  apply h3; apply h1 >> assumption
qed

typedef num mk_num dest_num num_rep_zero;

define 0 = mk_num IND_0;
define SUC n = mk_num (IND_SUC (dest_num n));

theorem dest_rep: !n. NUM_REP (dest_num n)
proof intro; rewrite [num_rep_abs]; simp [num_abs_rep] qed

theorem dest_zero: dest_num 0 = IND_0
proof
  unfold [0_def]
  use num_rep_abs "IND_0"
  use num_rep_zero
  meson
qed

theorem dest_suc: !n. dest_num (SUC n) = IND_SUC (dest_num n)
proof
  intro; unfold [SUC_def]
  use num_rep_abs "IND_SUC (dest_num n)"
  use dest_rep "n"
  use num_rep_suc "dest_num n"
  meson
qed

theorem dest_inj: !m n. dest_num m = dest_num n ==> m = n
proof
  intro
  use num_abs_rep "m"; use num_abs_rep "n"
  meson
qed

theorem suc_not_zero [simp]: !n. ~(SUC n = 0)
proof
  intro
  use dest_suc "n"
  use ind_zero "dest_num n"
  use dest_zero
  meson
qed

theorem suc_inj [simp]: !m n. SUC m = SUC n <=> m = n
proof
  intro; split
  { intro
    apply dest_inj
    use ind_suc
    unfold_at h2 [ONE_ONE_def]
    use dest_suc "m"; use dest_suc "n"
    meson }
  { intro; simp }
qed

theorem num_induct: !P. P 0 ==> (!n. P n ==> P (SUC n)) ==> !n. P n
proof
  intro
  use dest_rep "n"
  unfold_at h3 [NUM_REP_def]
  use h3 "\i. NUM_REP i /\ P (mk_num i)"
  obtain "NUM_REP IND_0 /\ P (mk_num IND_0)"
    { split { apply num_rep_zero } { use h1; unfold_at h1 [0_def]; assumption } }
  have "!i. NUM_REP i /\ P (mk_num i) ==> NUM_REP (IND_SUC i) /\ P (mk_num (IND_SUC i))"
    { intro; split
      { apply num_rep_suc; assumption }
      { use h2 "mk_num i"
        use num_rep_abs "i"
        have "dest_num (mk_num i) = i" { meson }
        have "SUC (mk_num i) = mk_num (IND_SUC i)" { unfold [SUC_def]; rewrite [h11]; simp }
        meson } }
  obtain "NUM_REP (dest_num n) /\ P (mk_num (dest_num n))"
    { apply h4 >> assumption }
  simp_at h9 [num_abs_rep]
  assumption
qed

theorem num_cases: !n. n = 0 \/ (?m. n = SUC m)
proof apply num_induct { simp } { intro; right; simp } qed

define REC_GRAPH (e:'a) (f:'a -> num -> 'a) n y =
  !R. R 0 e /\ (!n y. R n y ==> R (SUC n) (f y n)) ==> R n y;

theorem rec_graph_zero: !(e:'a) f. REC_GRAPH e f 0 e
proof intro; unfold [REC_GRAPH_def]; intro; assumption qed

theorem rec_graph_suc: !(e:'a) f n y. REC_GRAPH e f n y ==> REC_GRAPH e f (SUC n) (f y n)
proof
  intro; unfold [REC_GRAPH_def]; intro
  unfold_at h1 [REC_GRAPH_def]
  use h1 "R"
  meson
qed

theorem rec_graph_cases: !(e:'a) f n y. REC_GRAPH e f n y ==>
  REC_GRAPH e f n y /\ (n = 0 ==> y = e) /\ (!m. n = SUC m ==> ?z. REC_GRAPH e f m z /\ y = f z m)
proof
  intro
  have "!n (y:'a). REC_GRAPH e f n y ==> REC_GRAPH e f n y" { intro; assumption }
  unfold_at h1 [REC_GRAPH_def]
  use h1 "\n y. REC_GRAPH e f n y /\ (n = 0 ==> y = e) /\ (!m. n = SUC m ==> ?z. REC_GRAPH e f m z /\ y = f z m)"
  apply h3
  { apply rec_graph_zero }
  { simp }
  { simp }
  { intro; conjs
    { apply rec_graph_suc; assumption }
    { simp }
    { intro; exists "y'"; simp_at h7; simp_at h4; simp } }
qed

theorem rec_graph_unique: !(e:'a) f n. ?y. REC_GRAPH e f n y /\ !z. REC_GRAPH e f n z ==> z = y
proof
  intro; gen "n"; apply num_induct
  { exists "e"; split
    { apply rec_graph_zero }
    { intro; use rec_graph_cases "e" "f" "0" "z"; simp_at h2; assumption } }
  { intro; exists "f y n"; split
    { apply rec_graph_suc; assumption }
    { intro; use rec_graph_cases "e" "f" "SUC n" "z"
      use h5 "n"; use h2 "z'"; simp } }
qed

theorem num_rec: !(e:'a) f. ?g. g 0 = e /\ !n. g (SUC n) = f (g n) n
proof
  intro
  have "!n. REC_GRAPH e f n (@y. REC_GRAPH e f n (y:'a))"
    { intro; use rec_graph_unique "e" "f" "n"
      use select_ax "\y. REC_GRAPH e f n (y:'a)" "y"; assumption }
  exists "\n. @y. REC_GRAPH e f n (y:'a)"
  split
  { use h1 "0"; use rec_graph_cases "e" "f" "0" "@y. REC_GRAPH e f 0 (y:'a)"
    simp_at h3; assumption }
  { intro
    use h1 "n"; use h1 "SUC n"
    use rec_graph_suc "e" "f" "n" "@y. REC_GRAPH e f n (y:'a)"
    use rec_graph_unique "e" "f" "SUC n"
    use h6 "@y. REC_GRAPH e f (SUC n) (y:'a)"
    use h6 "f (@y. REC_GRAPH e f n (y:'a)) n"
    meson }
qed

theorem add_exists: ?f. (!n. f 0 n = n) /\ (!m n. f (SUC m) n = SUC (f m n))
proof
  use num_rec "\(n:num). n" "\(g:num -> num) (m:num) n. SUC (g n)"
  exists "g"
  simp
qed

specify add_def + add_exists;

theorem add_simps [simp]: (!n. 0 + n = n) /\ (!m n. SUC m + n = SUC (m + n))
proof use add_def; split { assumption } { assumption } qed

theorem add_zero [simp]: !n. n + 0 = n
proof apply num_induct { simp } { intro; simp } qed

theorem add_suc [simp]: !m n. m + SUC n = SUC (m + n)
proof intro; gen "m"; apply num_induct { simp } { intro; simp } qed

theorem add_comm: !m n. m + n = n + m
proof intro; gen "m"; apply num_induct { simp } { intro; simp } qed

theorem add_assoc: !m n k. (m + n) + k = m + (n + k)
proof intro; gen "m"; apply num_induct { simp } { intro; simp } qed

define < m n = ?k. n = m + SUC k;

theorem not_lt_zero [simp]: !n. ~(n < 0)
proof intro; simp_at h1 [lt_def] qed

theorem lt_suc_self [simp]: !n. n < SUC n
proof intro; unfold [lt_def]; exists "0"; simp qed

theorem lt_suc: !m n. m < SUC n <=> m < n \/ m = n
proof
  intro; split
  { intro; simp_at h1 [lt_def]; use num_cases "k"; cases h2
    { right; simp }
    { left; unfold [lt_def]; exists "m'"; simp } }
  { intro; cases h1
    { unfold_at h1 [lt_def]; unfold [lt_def]; exists "SUC k"; simp }
    { simp } }
qed

theorem wf_induct: !P. (!n. (!m. m < n ==> P m) ==> P n) ==> !n. P n
proof
  intro
  have "!n m. m < n ==> P m"
    { apply num_induct { simp } { intro; simp_at h3 [lt_suc]; cases h3
        { use h2 "m"; assumption }
        { simp; apply h1; assumption } } }
  apply h1; use h2 "n"; assumption
qed

theorem measure_induct: !(m:'a -> num) P. (!x. (!y. m y < m x ==> P y) ==> P x) ==> !x. P x
proof
  intro
  have "!n x. m x = n ==> P (x:'a)"
    { apply wf_induct; intro; apply h1; intro; use h2 "m y"; simp_at h4
      use h5; use h6 "y"; assumption }
  use h2 "m x" "x"; assumption
qed
