define read_done (h:num -> num) b n (input:num -> num) = !i. i < n ==> h (b + i) = input i;

define written (h:num -> num) b k m (output:num -> num) = m = k /\ (!i. i < k ==> output i = h (b + i));

theorem upper_io: !R W h p r z w n input nf vf.
  loaded six_machine h p /\ aligned p /\ p + six_size < WORD /\ untouched W p (p + six_size) /\
  fine r h /\ stack R W r 0 /\ r 0 + r 1 < WORD /\ r 1 < 9223372036854775808 /\
  (!i. i < r 1 ==> R (r 0 + i) /\ W (r 0 + i) /\ ~(r 31 <= r 0 + i + 0 /\ r 0 + i < r 31)) /\
  r 2 = n /\ n <= r 1 /\ read_done h (r 0) n input ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\
    (!m output. written h1 (r 0) (k 0) m output ==>
      m = n /\ (!j. j < n ==> (spec_lower (input j) ==> output j + 32 = input j) /\ (~spec_lower (input j) ==> output j = input j)))
proof
  intro
  have rd "read_done h (r 0) n input" { assumption }
  unfold_at rd [read_done_def]
  have inp "!i. i < n ==> h (r 0 + i) = (input:num -> num) i" { assumption }
  have rn "r 2 = n" { assumption }
  note run six_machine_code "R" "W" "h" "p" "r" "z" "w"
  obtain "?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ (?u. (sq_len u = r 1 /\ (!i. i < r 1 ==> h1 (r 0 + i) = sq_at u i)) /\ pel_upper_ensures (sq_of (r 1) (view r h 0)) (r 2) u (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + 0 /\ x < r 31) /\ ~(r 0 <= x /\ x < r 0 + r 1) ==> h1 x = h x)"
    { apply run >> assumption | { unfold [pel_upper_requires_def]; rewrite [rn]; assumption } | { unfold [pel_upper_requires_def]; simp [rn]; assumption } }
  have hu "!i. i < r 1 ==> h1 (r 0 + i) = sq_at u i" { assumption }
  have en "pel_upper_ensures (sq_of (r 1) (view r h 0)) (r 2) u (k 0)" { assumption }
  unfold_at en [pel_upper_ensures_def, rn]
  have k0 "k 0 = n" { assumption }
  have up "!v_j. 0 <= v_j /\ v_j < n ==> spec_lower (sq_at (sq_of (r 1) (view r h 0)) v_j) ==> sq_at u v_j + 32 = sq_at (sq_of (r 1) (view r h 0)) v_j" { assumption }
  have same "!v_j. 0 <= v_j /\ v_j < n ==> ~spec_lower (sq_at (sq_of (r 1) (view r h 0)) v_j) ==> sq_at u v_j = sq_at (sq_of (r 1) (view r h 0)) v_j" { assumption }
  have le "n <= r 1" { assumption }
  exists "k" "z1" "w1" "h1" "nf1" "vf1"; split
  { assumption }
  { intro1; intro1; intro1
    have wr "written h1 (r 0) (k 0) m output" { assumption }
    unfold_at wr [written_def, k0]
    have out "!i. i < n ==> (output:num -> num) i = h1 (r 0 + i)" { assumption }
    split
    { assumption }
    { intro1; intro1
      have jl "j < r 1" { arith }
      have v "sq_at (sq_of (r 1) (view r h 0)) j = input j" { have a "sq_at (sq_of (r 1) (view r h 0)) j = view r h 0 j" { apply sq_at_of; assumption }; rewrite [a]; unfold [view_def]; apply inp; assumption }
      have o "(output:num -> num) j = sq_at u j"
        { have a1 "(output:num -> num) j = h1 (r 0 + j)" { apply out; assumption }
          have a2 "h1 (r 0 + j) = sq_at u j" { apply hu; assumption }
          rewrite [a1, a2] }
      split
      { intro; have t "sq_at u j + 32 = sq_at (sq_of (r 1) (view r h 0)) j" { apply up { arith } { assumption } { rewrite [v]; assumption } }
        unfold_at t [v]; rewrite [o]; assumption }
      { intro; have t "sq_at u j = sq_at (sq_of (r 1) (view r h 0)) j" { apply same { arith } { assumption } { rewrite [v]; assumption } }
        rewrite [o, t, v] } } }
qed
