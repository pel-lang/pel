define same_bytes =
  Seq (Assign 5 (Lit 0))
  (If (Equal (Len 0) (Len 2))
    (Seq (Assign 4 (Lit 0))
    (Seq (Assign 5 (Lit 1))
      (While (And (Less (Var 4) (Len 2)) (Equal (Var 5) (Lit 1)))
        (\s l a. l 0 = l 2 /\ l 2 < WORD /\ s 4 <= l 2 /\
          (s 5 = 1 /\ (!j. j < s 4 ==> a 0 j = a 2 j) \/
           s 5 = 0 /\ s 4 < l 2 /\ ~(a 0 (s 4) = a 2 (s 4))))
        (\s l a. DIFF (l 2) (s 4) + s 5)
        (If (Equal (Read 0 (Var 4)) (Read 2 (Var 4)))
          (Assign 4 (Plus (Var 4) (Lit 1)))
          (Assign 5 (Lit 0))))))
    Skip);

define equal_slices (l:num -> num) (a:num -> num -> num) x y =
  l x = l y /\ (!j. j < l y ==> a x j = a y j);

theorem same_bytes_verified:
  verified (\s l a. l 2 < WORD) same_bytes
    (\s l a. (s 5 = 1 <=> equal_slices l a 0 2) /\ (s 5 = 0 \/ s 5 = 1))
proof
  unfold [verified_def, same_bytes_def]; split
  { intro
    have w0 "0 < WORD /\ 1 < WORD" { split >> arith [WORD_def] }
    cases "(l:num -> num) 0 = l 2"
    { simp [UPDATE_def]; apply arith_zero_le }
    { simp [UPDATE_def, equal_slices_def] } }
  { simp [UPDATE_def]; conjs >> intro1 >> intro1 >> intro1
    { intro; arith [WORD_def] }
    { intro
      have out "~((s:num -> num) 4 < l 2 /\ s 5 = 1)" { assumption }
      have len "(l:num -> num) 0 = l 2" { assumption }
      have dis "(s:num -> num) 5 = 1 /\ (!j. j < s 4 ==> (a:num -> num -> num) 0 j = a 2 j) \/ s 5 = 0 /\ s 4 < l 2 /\ ~(a 0 (s 4) = a 2 (s 4))" { assumption }
      cases dis
      { have one "(s:num -> num) 5 = 1" { assumption }
        have all "!j. j < s 4 ==> (a:num -> num -> num) 0 j = a 2 j" { assumption }
        have ge "(l:num -> num) 2 <= s 4"
          { cases "(s:num -> num) 4 < l 2"
            { have t "(s:num -> num) 4 < l 2 /\ s 5 = 1" { split >> assumption }; absurd }
            { arith } }
        have eq "equal_slices l a 0 2"
          { unfold [equal_slices_def]; split { assumption } { intro; apply all; arith } }
        have q "(equal_slices l a 0 2 <=> T) /\ ((s:num -> num) 5 = 1 <=> T)" { split >> split >> intro >> assumption | simp }
        rewrite [q]; simp }
      { have ne "~equal_slices l a 0 2"
          { intro; have t "equal_slices l a 0 2" { assumption }
            unfold_at t [equal_slices_def]
            have lt "(s:num -> num) 4 < l 2" { assumption }
            have eq "(a:num -> num -> num) 0 (s 4) = a 2 (s 4)"
              { have all "!j. j < (l:num -> num) 2 ==> (a:num -> num -> num) 0 j = a 2 j" { assumption }
                apply all; assumption }
            absurd }
        have q "(equal_slices l a 0 2 <=> F) /\ (s:num -> num) 5 = 0" { split { simp } { assumption } }
        rewrite [q]; simp } }
    { intro
      have small "(l:num -> num) 2 < WORD" { assumption }
      have lt "(s:num -> num) 4 < l 2" { assumption }
      cases "(a:num -> num -> num) 0 (s 4) = a 2 (s 4)"
      { have c "(a:num -> num -> num) 0 (s 4) = a 2 (s 4) <=> T" { split >> intro >> assumption | simp }
        rewrite [c, cond_true]; conjs
        { arith [WORD_def] }
        { arith }
        { arith }
        { intro
          have all "!j. j < (s:num -> num) 4 ==> (a:num -> num -> num) 0 j = a 2 j" { have dis "(s:num -> num) 5 = 1 /\ (!j. j < s 4 ==> (a:num -> num -> num) 0 j = a 2 j) \/ s 5 = 0 /\ s 4 < l 2 /\ ~(a 0 (s 4) = a 2 (s 4))" { assumption }; cases dis { assumption } { absurd } }
          note o arith_lt_total "j" "(s:num -> num) 4"
          cases o
          { apply all; assumption }
          { have e "j = (s:num -> num) 4" { arith }
            rewrite [e]; assumption } }
        { note d1 diff_spec "(l:num -> num) 2" "(s:num -> num) 4"
          have le2 "(s:num -> num) 4 + 1 <= l 2" { arith }
          note d2 diff_spec "(l:num -> num) 2" "(s:num -> num) 4 + 1"
          arith } }
      { have c "(a:num -> num -> num) 0 (s 4) = a 2 (s 4) <=> F" { simp }
        rewrite [c, cond_false]; conjs
        { arith [WORD_def] }
        { intro; absurd }
        { arith } } } }
qed

define put_u32 =
  BorrowMut 4 0 (Var 2) (Lit 4)
    (Seq (Write 4 (Lit 0) (Shr8 (Shr8 (Shr8 (Var 3)))))
    (Seq (Write 4 (Lit 1) (Shr8 (Shr8 (Var 3))))
    (Seq (Write 4 (Lit 2) (Shr8 (Var 3)))
      (Write 4 (Lit 3) (Var 3)))));

define be32 (b:num -> num) at =
  16777216 * b at + 65536 * b (at + 1) + 256 * b (at + 2) + b (at + 3);

theorem div_mod_256: !v. v = 256 * DIV v 256 + MOD v 256 /\ MOD v 256 < 256
proof
  intro
  have pos "0 < 256" { simp }
  note ex div_exists "256"
  use ex "v"
  have eq "q * 256 + r = v" { arith }
  note d arith_div "v" "256" "q" "r"
  note m arith_mod "v" "256" "q" "r"
  rewrite [d, m]
  have com "256 * q = q * 256" { apply arith_mult_comm }
  split { arith } { assumption }
qed

theorem put_u32_verified: !old at v n.
  verified (\s l a. s 2 = at /\ s 3 = v /\ l 0 = n /\ a 0 = old /\
      at + 4 <= n /\ n < WORD /\ v < 4294967296)
    put_u32
    (\s l a. be32 (a 0) at = v /\ (!j. j < at \/ at + 4 <= j ==> a 0 j = old j))
proof
  intro; unfold [verified_def, put_u32_def]; split
  { intro; simp [UPDATE_def, fits_def]
    conjs
    { arith [WORD_def] } { arith [WORD_def] } { arith [WORD_def] }
    { arith [WORD_def] } { arith [WORD_def] }
    { have p1 "!g. splice old at 4 g (at + 1) = g 1" { intro; apply splice_at; simp }
      have p2 "!g. splice old at 4 g (at + 2) = g 2" { intro; apply splice_at; simp }
      have p3 "!g. splice old at 4 g (at + 3) = g 3" { intro; apply splice_at; simp }
      have p0 "!g. splice old at 4 g at = g 0"
        { intro
          have z "splice old at 4 g (at + 0) = g 0" { apply splice_at; simp }
          have y "at + 0 = at" { simp }
          unfold_at z [y]; assumption }
      unfold [be32_def]; rewrite [p0, p1, p2, p3]
      note d0 div_mod_256 "v"
      note d1 div_mod_256 "DIV v 256"
      note d2 div_mod_256 "DIV (DIV v 256) 256"
      note d3 div_mod_256 "DIV (DIV (DIV v 256) 256) 256"
      have top "DIV (DIV (DIV (DIV v 256) 256) 256) 256 = 0"
        { note o arith_lt_total "0" "DIV (DIV (DIV (DIV v 256) 256) 256) 256"
          cases o
          { have bad "1 < 1" { arith }; simp_at bad }
          { arith [arith_zero_le] } }
      have rf "!(x:num). x = x <=> T" { intro; simp }
      rewrite [rf, cond_true, cond_false]
      arith }
    { intro
      have out "~(at <= j /\ j < at + 4)" { intro; cases h8 >> arith }
      note q splice_out "old" "at" "4"
      apply q; assumption } }
  { simp }
qed
