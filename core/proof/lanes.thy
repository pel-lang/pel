theorem run_exists: ?g. (!(P:num -> bool). g 0 P = 0) /\
  (!n P. g (SUC n) P = if P 0 then 1 + g n (\i. P (i + 1)) else 0)
proof
  use num_rec "\(P:num -> bool). 0" "\(g:(num -> bool) -> num) (n:num) P. if P 0 then 1 + g (\i. P (i + 1)) else 0"
  exists "g"; split >> intro >> simp
qed

specify run_def run run_exists;

theorem run_most: !n (P:num -> bool). run n P <= n
proof
  apply num_induct
  { intro; rewrite [run_def]; arith }
  { intro; rewrite [run_def]; cases "(P:num -> bool) 0"
    { note t h1 "\(i:num). P (i + 1)"; simp [h2]; arith }
    { simp [h2]; arith } }
qed

theorem run_each: !n (P:num -> bool) j. j < run n P ==> P j
proof
  apply num_induct
  { intro; unfold_at h1 [run_def]; arith }
  { intro; cases "(P:num -> bool) 0"
    { cases "j = 0"
      { rewrite [h4]; assumption }
      { have yes "P 0 = T" { simp }
        unfold_at h2 [run_def, yes]
        have less "j < 1 + run n (\i. P (i + 1))" { simp_at h2 []; assumption }
        have back "DIFF j 1 + 1 = j" { note d diff_spec "j" "1"; have u "j = 1 + DIFF j 1" { apply d; arith }; arith }
        note each h1 "\(i:num). P (i + 1)" "DIFF j 1"
        have low "DIFF j 1 < run n (\i. P (i + 1))" { arith }
        have part "P (DIFF j 1 + 1)" { apply each; assumption }
        unfold_at part [back]; assumption } }
    { have no "P 0 = F" { simp }
      unfold_at h2 [run_def, no]; simp_at h2 []; arith } }
qed

theorem run_ends: !n (P:num -> bool) k. k <= n ==> (!j. j < k ==> P j) ==> (k < n ==> ~P k) ==> run n P = k
proof
  apply num_induct
  { intro; rewrite [run_def]; arith }
  { intro; cases "k = 0"
    { have zero "k = 0" { assumption }
      have none "~P 0" { have at "~P k" { apply h4; arith }; unfold_at at [zero]; assumption }
      rewrite [run_def, zero]; simp [none] }
    { have some "P 0" { apply h3; arith }
      have back "DIFF k 1 + 1 = k" { note d diff_spec "k" "1"; have u "k = 1 + DIFF k 1" { apply d; arith }; arith }
      have rest "run n (\i. P (i + 1)) = DIFF k 1"
      { note past h1 "\(i:num). P (i + 1)" "DIFF k 1"
        apply past
        { arith }
        { intro; apply h3; arith }
        { intro; have top "~P k" { apply h4; arith }; have now "P (DIFF k 1 + 1)" { assumption }; unfold_at now [back]; absurd } }
      have yes "P 0 = T" { simp }
      rewrite [run_def, yes, rest, select_yes]; arith } }
qed

theorem length_of: !n k x. k <= n ==> x < pow2 k ==> (0 < k ==> pow2 (DIFF k 1) <= x) ==> alen n x = k
proof
  apply num_induct
  { intro; rewrite [alen_def]; arith }
  { intro; cases "k = 0"
    { have zero "k = 0" { assumption }
      unfold_at h3 [zero, pow2_zero]
      have none "x = 0" { arith }
      rewrite [alen_def, none, zero]; simp }
    { have back "SUC (DIFF k 1) = k" { note d diff_spec "k" "1"; have u "k = 1 + DIFF k 1" { apply d; arith }; arith }
      have low "pow2 (DIFF k 1) <= x" { apply h4; arith }
      note pos pow2_pos "DIFF k 1"
      have some "~(x = 0)" { arith }
      have two "0 < 2" { arith }
      note half div_mod "x" "2"
      note grow pow2_suc "DIFF k 1"; unfold_at grow [back]
      have rest "alen n (DIV x 2) = DIFF k 1"
      { apply h1
        { arith }
        { arith }
        { intro
          have again "SUC (DIFF (DIFF k 1) 1) = DIFF k 1" { note d diff_spec "DIFF k 1" "1"; have u "DIFF k 1 = 1 + DIFF (DIFF k 1) 1" { apply d; arith }; arith }
          note less pow2_suc "DIFF (DIFF k 1) 1"; unfold_at less [again]; arith } }
      rewrite [alen_def]; simp [some, rest]; arith } }
qed

define octets a b c d e f g h =
  a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * (h:num)))))));

theorem octet_step: !x y k a. x < 256 ==> arev (SUC k) 256 (x + 256 * y) a = arev k 256 y (a * 256 + x)
proof
  intro
  have low "MOD (x + 256 * y) 256 = x" { apply arith_mod "x + 256 * y" "256" "y" "x" >> arith }
  have high "DIV (x + 256 * y) 256 = y" { apply arith_div "x + 256 * y" "256" "y" "x" >> arith }
  rewrite [arev_def, low, high]
qed

theorem reversed_octets: !b0 b1 b2 b3 b4 b5 b6 b7. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  aone 1 3 (octets b0 b1 b2 b3 b4 b5 b6 b7) = octets b7 b6 b5 b4 b3 b2 b1 b0
proof
  intro
  have eight "DIV (abits 1) 8 = 8" { simp [abits_def] }
  have form "aone 1 3 (octets b0 b1 b2 b3 b4 b5 b6 b7) = arev 8 256 (octets b0 b1 b2 b3 b4 b5 b6 b7) 0" { simp [aone_def, abits_def] }
  rewrite [form]; unfold [octets_def]
  have s0 "arev 8 256 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) 0 = arev 7 256 (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))))) (0 + b0)"
  { have big "SUC 7 = 8" { simp }
    note t octet_step "b0" "b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))))" "7" "0"
    have go "arev (SUC 7) 256 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) 0 = arev 7 256 (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))))) (0 * 256 + b0)" { apply t; assumption }
    unfold_at go [big]; assumption }
  have s1 "arev 7 256 (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))))) (0 + b0) = arev 6 256 (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))) (((0 + b0)) * 256 + b1)"
  { have big "SUC 6 = 7" { simp }
    note t octet_step "b1" "b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))" "6" "(0 + b0)"
    have go "arev (SUC 6) 256 (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))))) (0 + b0) = arev 6 256 (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))) (((0 + b0)) * 256 + b1)" { apply t; assumption }
    unfold_at go [big]; assumption }
  have s2 "arev 6 256 (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))) (((0 + b0)) * 256 + b1) = arev 5 256 (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))) (((((0 + b0)) * 256 + b1)) * 256 + b2)"
  { have big "SUC 5 = 6" { simp }
    note t octet_step "b2" "b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))" "5" "(((0 + b0)) * 256 + b1)"
    have go "arev (SUC 5) 256 (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))) (((0 + b0)) * 256 + b1) = arev 5 256 (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))) (((((0 + b0)) * 256 + b1)) * 256 + b2)" { apply t; assumption }
    unfold_at go [big]; assumption }
  have s3 "arev 5 256 (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))) (((((0 + b0)) * 256 + b1)) * 256 + b2) = arev 4 256 (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))) (((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)"
  { have big "SUC 4 = 5" { simp }
    note t octet_step "b3" "b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))" "4" "(((((0 + b0)) * 256 + b1)) * 256 + b2)"
    have go "arev (SUC 4) 256 (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))) (((((0 + b0)) * 256 + b1)) * 256 + b2) = arev 4 256 (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))) (((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)" { apply t; assumption }
    unfold_at go [big]; assumption }
  have s4 "arev 4 256 (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))) (((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3) = arev 3 256 (b5 + 256 * (b6 + 256 * (b7))) (((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)"
  { have big "SUC 3 = 4" { simp }
    note t octet_step "b4" "b5 + 256 * (b6 + 256 * (b7))" "3" "(((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)"
    have go "arev (SUC 3) 256 (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))) (((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3) = arev 3 256 (b5 + 256 * (b6 + 256 * (b7))) (((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)" { apply t; assumption }
    unfold_at go [big]; assumption }
  have s5 "arev 3 256 (b5 + 256 * (b6 + 256 * (b7))) (((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4) = arev 2 256 (b6 + 256 * (b7)) (((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)"
  { have big "SUC 2 = 3" { simp }
    note t octet_step "b5" "b6 + 256 * (b7)" "2" "(((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)"
    have go "arev (SUC 2) 256 (b5 + 256 * (b6 + 256 * (b7))) (((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4) = arev 2 256 (b6 + 256 * (b7)) (((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)" { apply t; assumption }
    unfold_at go [big]; assumption }
  have s6 "arev 2 256 (b6 + 256 * (b7)) (((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5) = arev 1 256 (b7) (((((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)) * 256 + b6)"
  { have big "SUC 1 = 2" { simp }
    note t octet_step "b6" "b7" "1" "(((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)"
    have go "arev (SUC 1) 256 (b6 + 256 * (b7)) (((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5) = arev 1 256 (b7) (((((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)) * 256 + b6)" { apply t; assumption }
    unfold_at go [big]; assumption }
  have s7 "arev 1 256 (b7) (((((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)) * 256 + b6) = arev 0 256 (0) (((((((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)) * 256 + b6)) * 256 + b7)"
  { have big "SUC 0 = 1" { simp }
    note t octet_step "b7" "0" "0" "(((((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)) * 256 + b6)"
    have go "arev (SUC 0) 256 (b7 + 256 * (0)) (((((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)) * 256 + b6) = arev 0 256 (0) (((((((((((((((0 + b0)) * 256 + b1)) * 256 + b2)) * 256 + b3)) * 256 + b4)) * 256 + b5)) * 256 + b6)) * 256 + b7)" { apply t; assumption }
    unfold_at go [big, add_zero]; assumption }
  rewrite [s0, s1, s2, s3, s4, s5, s6, s7, arev_def]; arith
qed

theorem clean_octets: !(P:num -> bool) b0 b1 b2 b3 b4 b5 b6 b7. (P 0 ==> b0 = 0) ==> (~P 0 ==> b0 = 255) ==> (P 1 ==> b1 = 0) ==> (~P 1 ==> b1 = 255) ==> (P 2 ==> b2 = 0) ==> (~P 2 ==> b2 = 255) ==> (P 3 ==> b3 = 0) ==> (~P 3 ==> b3 = 255) ==> (P 4 ==> b4 = 0) ==> (~P 4 ==> b4 = 255) ==> (P 5 ==> b5 = 0) ==> (~P 5 ==> b5 = 255) ==> (P 6 ==> b6 = 0) ==> (~P 6 ==> b6 = 255) ==> (P 7 ==> b7 = 0) ==> (~P 7 ==> b7 = 255) ==>
  aone 1 4 (aone 1 3 (octets b0 b1 b2 b3 b4 b5 b6 b7)) = 8 * run 8 P
proof
  intro
  have small "!j. 0 <= j" { intro; arith }
  have n0 "b0 < 256" { cases "(P:num -> bool) 0" { have z "b0 = 0" { apply h1; assumption }; arith } { have z "b0 = 255" { apply h2; assumption }; arith } }
  have n1 "b1 < 256" { cases "(P:num -> bool) 1" { have z "b1 = 0" { apply h3; assumption }; arith } { have z "b1 = 255" { apply h4; assumption }; arith } }
  have n2 "b2 < 256" { cases "(P:num -> bool) 2" { have z "b2 = 0" { apply h5; assumption }; arith } { have z "b2 = 255" { apply h6; assumption }; arith } }
  have n3 "b3 < 256" { cases "(P:num -> bool) 3" { have z "b3 = 0" { apply h7; assumption }; arith } { have z "b3 = 255" { apply h8; assumption }; arith } }
  have n4 "b4 < 256" { cases "(P:num -> bool) 4" { have z "b4 = 0" { apply h9; assumption }; arith } { have z "b4 = 255" { apply h10; assumption }; arith } }
  have n5 "b5 < 256" { cases "(P:num -> bool) 5" { have z "b5 = 0" { apply h11; assumption }; arith } { have z "b5 = 255" { apply h12; assumption }; arith } }
  have n6 "b6 < 256" { cases "(P:num -> bool) 6" { have z "b6 = 0" { apply h13; assumption }; arith } { have z "b6 = 255" { apply h14; assumption }; arith } }
  have n7 "b7 < 256" { cases "(P:num -> bool) 7" { have z "b7 = 0" { apply h15; assumption }; arith } { have z "b7 = 255" { apply h16; assumption }; arith } }
  have turn "aone 1 3 (octets b0 b1 b2 b3 b4 b5 b6 b7) = octets b7 b6 b5 b4 b3 b2 b1 b0" { apply reversed_octets >> assumption }
  rewrite [turn]; simp [aone_def, aclz_def, abits_def]; unfold [octets_def]
  cases "(P:num -> bool) 0"
  { have yes0 "P 0" { assumption }
    cases "(P:num -> bool) 1"
    { have yes1 "P 1" { assumption }
      cases "(P:num -> bool) 2"
      { have yes2 "P 2" { assumption }
        cases "(P:num -> bool) 3"
        { have yes3 "P 3" { assumption }
          cases "(P:num -> bool) 4"
          { have yes4 "P 4" { assumption }
            cases "(P:num -> bool) 5"
            { have yes5 "P 5" { assumption }
              cases "(P:num -> bool) 6"
              { have yes6 "P 6" { assumption }
                cases "(P:num -> bool) 7"
                { have yes7 "P 7" { assumption }
                  have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 0" { apply h3; assumption }; have e2 "b2 = 0" { apply h5; assumption }; have e3 "b3 = 0" { apply h7; assumption }; have e4 "b4 = 0" { apply h9; assumption }; have e5 "b5 = 0" { apply h11; assumption }; have e6 "b6 = 0" { apply h13; assumption }; have e7 "b7 = 0" { apply h15; assumption }; 
                  have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 0" { apply length_of { arith } { simp [pow2_zero]; arith } { intro; arith } }
                  have all "run 8 P = 8" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { cases "j = 1" { have same "j = 1" { assumption }; rewrite [same]; assumption } { cases "j = 2" { have same "j = 2" { assumption }; rewrite [same]; assumption } { cases "j = 3" { have same "j = 3" { assumption }; rewrite [same]; assumption } { cases "j = 4" { have same "j = 4" { assumption }; rewrite [same]; assumption } { cases "j = 5" { have same "j = 5" { assumption }; rewrite [same]; assumption } { cases "j = 6" { have same "j = 6" { assumption }; rewrite [same]; assumption } { cases "j = 7" { have same "j = 7" { assumption }; rewrite [same]; assumption } { arith } } } } } } } } } { intro; arith } }
                  rewrite [whole, all]; diffs; arith }
                { have no "~P 7" { assumption }
                  have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 0" { apply h3; assumption }; have e2 "b2 = 0" { apply h5; assumption }; have e3 "b3 = 0" { apply h7; assumption }; have e4 "b4 = 0" { apply h9; assumption }; have e5 "b5 = 0" { apply h11; assumption }; have e6 "b6 = 0" { apply h13; assumption }; have e7 "b7 = 255" { apply h16; assumption }
                  have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 8" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 8 1 = 7" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
                  have some "run 8 P = 7" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { cases "j = 1" { have same "j = 1" { assumption }; rewrite [same]; assumption } { cases "j = 2" { have same "j = 2" { assumption }; rewrite [same]; assumption } { cases "j = 3" { have same "j = 3" { assumption }; rewrite [same]; assumption } { cases "j = 4" { have same "j = 4" { assumption }; rewrite [same]; assumption } { cases "j = 5" { have same "j = 5" { assumption }; rewrite [same]; assumption } { cases "j = 6" { have same "j = 6" { assumption }; rewrite [same]; assumption } { arith } } } } } } } } { intro1; assumption } }
                  rewrite [whole, some]; diffs; arith }
              }
              { have no "~P 6" { assumption }
                have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 0" { apply h3; assumption }; have e2 "b2 = 0" { apply h5; assumption }; have e3 "b3 = 0" { apply h7; assumption }; have e4 "b4 = 0" { apply h9; assumption }; have e5 "b5 = 0" { apply h11; assumption }; have e6 "b6 = 255" { apply h14; assumption }
                have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 16" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 16 1 = 15" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
                have some "run 8 P = 6" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { cases "j = 1" { have same "j = 1" { assumption }; rewrite [same]; assumption } { cases "j = 2" { have same "j = 2" { assumption }; rewrite [same]; assumption } { cases "j = 3" { have same "j = 3" { assumption }; rewrite [same]; assumption } { cases "j = 4" { have same "j = 4" { assumption }; rewrite [same]; assumption } { cases "j = 5" { have same "j = 5" { assumption }; rewrite [same]; assumption } { arith } } } } } } } { intro1; assumption } }
                rewrite [whole, some]; diffs; arith }
            }
            { have no "~P 5" { assumption }
              have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 0" { apply h3; assumption }; have e2 "b2 = 0" { apply h5; assumption }; have e3 "b3 = 0" { apply h7; assumption }; have e4 "b4 = 0" { apply h9; assumption }; have e5 "b5 = 255" { apply h12; assumption }
              have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 24" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 24 1 = 23" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
              have some "run 8 P = 5" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { cases "j = 1" { have same "j = 1" { assumption }; rewrite [same]; assumption } { cases "j = 2" { have same "j = 2" { assumption }; rewrite [same]; assumption } { cases "j = 3" { have same "j = 3" { assumption }; rewrite [same]; assumption } { cases "j = 4" { have same "j = 4" { assumption }; rewrite [same]; assumption } { arith } } } } } } { intro1; assumption } }
              rewrite [whole, some]; diffs; arith }
          }
          { have no "~P 4" { assumption }
            have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 0" { apply h3; assumption }; have e2 "b2 = 0" { apply h5; assumption }; have e3 "b3 = 0" { apply h7; assumption }; have e4 "b4 = 255" { apply h10; assumption }
            have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 32" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 32 1 = 31" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
            have some "run 8 P = 4" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { cases "j = 1" { have same "j = 1" { assumption }; rewrite [same]; assumption } { cases "j = 2" { have same "j = 2" { assumption }; rewrite [same]; assumption } { cases "j = 3" { have same "j = 3" { assumption }; rewrite [same]; assumption } { arith } } } } } { intro1; assumption } }
            rewrite [whole, some]; diffs; arith }
        }
        { have no "~P 3" { assumption }
          have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 0" { apply h3; assumption }; have e2 "b2 = 0" { apply h5; assumption }; have e3 "b3 = 255" { apply h8; assumption }
          have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 40" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 40 1 = 39" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
          have some "run 8 P = 3" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { cases "j = 1" { have same "j = 1" { assumption }; rewrite [same]; assumption } { cases "j = 2" { have same "j = 2" { assumption }; rewrite [same]; assumption } { arith } } } } { intro1; assumption } }
          rewrite [whole, some]; diffs; arith }
      }
      { have no "~P 2" { assumption }
        have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 0" { apply h3; assumption }; have e2 "b2 = 255" { apply h6; assumption }
        have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 48" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 48 1 = 47" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
        have some "run 8 P = 2" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { cases "j = 1" { have same "j = 1" { assumption }; rewrite [same]; assumption } { arith } } } { intro1; assumption } }
        rewrite [whole, some]; diffs; arith }
    }
    { have no "~P 1" { assumption }
      have e0 "b0 = 0" { apply h1; assumption }; have e1 "b1 = 255" { apply h4; assumption }
      have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 56" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 56 1 = 55" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
      have some "run 8 P = 1" { apply run_ends { arith } { intro; cases "j = 0" { have same "j = 0" { assumption }; rewrite [same]; assumption } { arith } } { intro1; assumption } }
      rewrite [whole, some]; diffs; arith }
  }
  { have no "~P 0" { assumption }
    have e0 "b0 = 255" { apply h2; assumption }
    have whole "alen 64 (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) = 64" { apply length_of { arith } { simp [pow2_num]; arith } { intro; have low "DIFF 64 1 = 63" { diffs; arith }; rewrite [low]; simp [pow2_num]; arith } }
    have some "run 8 P = 0" { apply run_ends { arith } { intro; arith } { intro1; assumption } }
    rewrite [whole, some]; diffs; arith }
qed
theorem lanes_at: !(r:num -> num) t j. lanes r t j = r (64 + 16 * t + j)
proof intro; unfold [lanes_def, slice_def]; simp qed

theorem run_stop: !n (P:num -> bool). run n P < n ==> ~P (run n P)
proof
  apply num_induct
  { intro; arith }
  { intro; cases "(P:num -> bool) 0"
    { have yes "P 0 = T" { simp }
      have form "run (SUC n) P = 1 + run n (\i. P (i + 1))" { rewrite [run_def, yes, select_yes] }
      note past h1 "\(i:num). P (i + 1)"
      have less "run n (\i. P (i + 1)) < n" { arith }
      have stop "~P (run n (\i. P (i + 1)) + 1)" { apply past; assumption }
      have whole "run (SUC n) P = run n (\i. P (i + 1)) + 1" { arith }
      have now "P (run (SUC n) P)" { assumption }
      unfold_at now [whole]; absurd }
    { have no "P 0 = F" { simp }
      have form "run (SUC n) P = 0" { rewrite [run_def, no, select_no] }
      have now "P (run (SUC n) P)" { assumption }
      unfold_at now [form]; absurd } }
qed

theorem run_halves: !(P:num -> bool). run 16 P = (if run 8 P = 8 then 8 + run 8 (\i. P (8 + i)) else run 8 P)
proof
  intro; note most run_most "8" "P"; cases "run 8 P = 8"
  { have full "run 8 P = 8" { assumption }
    note rest run_most "8" "\(i:num). P (8 + i)"
    have ends "run 16 P = 8 + run 8 (\i. P (8 + i))"
    { apply run_ends
      { arith }
      { intro; cases "j < 8"
        { apply run_each "8" "P"; arith }
        { have back "8 + DIFF j 8 = j" { note d diff_spec "j" "8"; have u "j = 8 + DIFF j 8" { apply d; arith }; arith }
          note each run_each "8" "\(i:num). P (8 + i)" "DIFF j 8"
          have part "P (8 + DIFF j 8)" { apply each; arith }
          unfold_at part [back]; assumption } }
      { intro1; note stop run_stop "8" "\(i:num). P (8 + i)"; apply stop; arith } }
    rewrite [ends, full, reflexive, select_yes] }
  { have part "(run 8 P = 8) = F" { simp }
    rewrite [part, select_no]
    apply run_ends
    { arith }
    { intro; apply run_each "8" "P"; assumption }
    { intro1; apply run_stop; arith } }
qed

theorem low_lanes: !(r:num -> num) t b0 b1 b2 b3 b4 b5 b6 b7.
  b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  r (64 + 16 * t) = b0 ==> r (64 + 16 * t + 1) = b1 ==> r (64 + 16 * t + 2) = b2 ==> r (64 + 16 * t + 3) = b3 ==>
  r (64 + 16 * t + 4) = b4 ==> r (64 + 16 * t + 5) = b5 ==> r (64 + 16 * t + 6) = b6 ==> r (64 + 16 * t + 7) = b7 ==>
  dget r t = octets b0 b1 b2 b3 b4 b5 b6 b7
proof
  intro; unfold [dget_def, lanes_at, octets_def]
  have z "64 + 16 * t + 0 = 64 + 16 * t" { arith }
  rewrite [z, h9, h10, h11, h12, h13, h14, h15, h16]
  simp [byte_value, h1, h2, h3, h4, h5, h6, h7, h8]
qed

theorem high_lanes: !(r:num -> num) t b0 b1 b2 b3 b4 b5 b6 b7.
  b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  r (64 + 16 * t + 8) = b0 ==> r (64 + 16 * t + 9) = b1 ==> r (64 + 16 * t + 10) = b2 ==> r (64 + 16 * t + 11) = b3 ==>
  r (64 + 16 * t + 12) = b4 ==> r (64 + 16 * t + 13) = b5 ==> r (64 + 16 * t + 14) = b6 ==> r (64 + 16 * t + 15) = b7 ==>
  hget r t = octets b0 b1 b2 b3 b4 b5 b6 b7
proof
  intro; unfold [hget_def, lanes_at, octets_def]
  rewrite [h9, h10, h11, h12, h13, h14, h15, h16]
  simp [byte_value, h1, h2, h3, h4, h5, h6, h7, h8]
qed

define flagged (r:num -> num) t P = !j. j < 16 ==> r (64 + 16 * t + j) = (if P j then 0 else 255);

theorem flag_small: !p. (if p then 0 else 255) < 256
proof intro; cases "p" >> simp qed

theorem count_low: !(r:num -> num) t P. flagged r t P ==> aone 1 4 (aone 1 3 (dget r t)) = 8 * run 8 P
proof
  intro; unfold_at h1 [flagged_def]
  have z "64 + 16 * t = 64 + 16 * t + 0" { arith }
  have form "dget r t = octets (if P 0 then 0 else 255) (if P 1 then 0 else 255) (if P 2 then 0 else 255) (if P 3 then 0 else 255) (if P 4 then 0 else 255) (if P 5 then 0 else 255) (if P 6 then 0 else 255) (if P 7 then 0 else 255)"
  { apply low_lanes >> { { apply flag_small } | { apply h1; arith } | { have first "r (64 + 16 * t + 0) = (if P 0 then 0 else 255)" { apply h1; arith }; unfold_at first [add_zero]; assumption } } }
  rewrite [form]; apply clean_octets >> { intro; simp }
qed

theorem count_high: !(r:num -> num) t P. flagged r t P ==> aone 1 4 (aone 1 3 (hget r t)) = 8 * run 8 (\i. P (8 + i))
proof
  intro; unfold_at h1 [flagged_def]
  have form "hget r t = octets (if P 8 then 0 else 255) (if P 9 then 0 else 255) (if P 10 then 0 else 255) (if P 11 then 0 else 255) (if P 12 then 0 else 255) (if P 13 then 0 else 255) (if P 14 then 0 else 255) (if P 15 then 0 else 255)"
  { apply high_lanes >> { { apply flag_small } | { apply h1; arith } } }
  rewrite [form]; apply clean_octets >> { intro; simp_at h2 []; simp }
qed
theorem split_lane: !y t. 64 + 16 * t <= y ==> y < 64 + 16 * t + 16 ==> ?j. j < 16 /\ y = 64 + 16 * t + j
proof
  intro; exists "DIFF y (64 + 16 * t)"
  note d diff_spec "y" "64 + 16 * t"
  have u "y = 64 + 16 * t + DIFF y (64 + 16 * t)" { apply d; assumption }
  split >> arith
qed

theorem lane_load: !t n m a q f R W r z c p h nf vf P.
  f p = Vector (Vldr 16 t n m) ==> WADD p 4 = q ==> r n + r m = a ==> a + 16 < WORD ==>
  (!j. j < 16 ==> R (a + j)) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = h (a + j)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have base "WADD (r n) (r m) = a" { apply wadd_small { assumption } { arith } }
  have each "!j. j < 16 ==> WADD a j = a + j" { intro; apply wadd_small { simp } { arith } }
  have ok "(!i. i < 16 ==> R (WADD a i)) = T"
  { have yes "!i. i < 16 ==> R (WADD a i)" { intro; note e each "i"; rewrite [e]; apply h5; assumption }
    simp }
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vldr 16 t n m)" { assumption }
  rewrite [go_def, vgo_def, base, ok, select_yes, pc]
  apply h6
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. if i < 16 then h (WADD a i) else 0" "j"
    have got "splice r (64 + 16 * t) 16 (\i. if i < 16 then h (WADD a i) else 0) (64 + 16 * t + j) = (if j < 16 then h (WADD a j) else 0)" { apply at; assumption }
    note e each "j"; have low "(j < 16) = T" { simp }
    rewrite [got, low, select_yes, e] }
qed

theorem lane_same: !t n m X Y q f R W r z c p h nf vf P.
  f p = Vector (Vceq t n m) ==> WADD p 4 = q ==>
  (!j. j < 16 ==> r (64 + 16 * n + j) = X j) ==> (!j. j < 16 ==> r (64 + 16 * m + j) = Y j) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = (if X j = Y j then 255 else 0)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vceq t n m)" { assumption }
  rewrite [go_def, vgo_def, pc]
  apply h5
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. if lanes r n i = lanes r m i then 255 else 0" "j"
    have got "splice r (64 + 16 * t) 16 (\i. if lanes r n i = lanes r m i then 255 else 0) (64 + 16 * t + j) = (if lanes r n j = lanes r m j then 255 else 0)" { apply at; assumption }
    have x "r (64 + 16 * n + j) = X j" { apply h3; assumption }
    have y "r (64 + 16 * m + j) = Y j" { apply h4; assumption }
    have val "(if lanes r n j = lanes r m j then 255 else 0) = (if X j = Y j then 255 else 0)" { rewrite [lanes_at, x, y] }
    rewrite [got, val] }
qed

theorem lane_least: !t n m X Y q f R W r z c p h nf vf P.
  f p = Vector (Vmin t n m) ==> WADD p 4 = q ==>
  (!j. j < 16 ==> r (64 + 16 * n + j) = X j) ==> (!j. j < 16 ==> r (64 + 16 * m + j) = Y j) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = (if X j <= Y j then X j else Y j)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vmin t n m)" { assumption }
  rewrite [go_def, vgo_def, pc]
  apply h5
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. MIN (lanes r n i) (lanes r m i)" "j"
    have got "splice r (64 + 16 * t) 16 (\i. MIN (lanes r n i) (lanes r m i)) (64 + 16 * t + j) = MIN (lanes r n j) (lanes r m j)" { apply at; assumption }
    have x "r (64 + 16 * n + j) = X j" { apply h3; assumption }
    have y "r (64 + 16 * m + j) = Y j" { apply h4; assumption }
    have val "MIN (lanes r n j) (lanes r m j) = (if X j <= Y j then X j else Y j)" { rewrite [lanes_at, x, y, MIN_def] }
    rewrite [got, val] }
qed

theorem lane_other: !(k:num -> num) r t u j. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
  ~(u = t) ==> j < 16 ==> k (64 + 16 * u + j) = r (64 + 16 * u + j)
proof
  intro; apply h1; intro
  have same "u = (t:num)" { arith }; absurd
qed
theorem octets_word: !b0 b1 b2 b3 b4 b5 b6 b7. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==>
  b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==> octets b0 b1 b2 b3 b4 b5 b6 b7 < WORD
proof intro; unfold [octets_def, WORD_def]; arith qed

theorem turned_low: !(r:num -> num) t. aone 1 3 (dget r t) < WORD
proof
  intro
  have small "!x. MOD x 256 < 256" { intro; have pos "0 < 256" { arith }; note d div_mod "x" "256"; arith }
  have form "dget r t = octets (MOD (lanes r t 0) 256) (MOD (lanes r t 1) 256) (MOD (lanes r t 2) 256) (MOD (lanes r t 3) 256) (MOD (lanes r t 4) 256) (MOD (lanes r t 5) 256) (MOD (lanes r t 6) 256) (MOD (lanes r t 7) 256)"
  { unfold [dget_def, octets_def]; simp }
  have turn "aone 1 3 (octets (MOD (lanes r t 0) 256) (MOD (lanes r t 1) 256) (MOD (lanes r t 2) 256) (MOD (lanes r t 3) 256) (MOD (lanes r t 4) 256) (MOD (lanes r t 5) 256) (MOD (lanes r t 6) 256) (MOD (lanes r t 7) 256)) = octets (MOD (lanes r t 7) 256) (MOD (lanes r t 6) 256) (MOD (lanes r t 5) 256) (MOD (lanes r t 4) 256) (MOD (lanes r t 3) 256) (MOD (lanes r t 2) 256) (MOD (lanes r t 1) 256) (MOD (lanes r t 0) 256)"
  { apply reversed_octets >> { apply small } }
  rewrite [form, turn]; apply octets_word >> { apply small }
qed

theorem turned_high: !(r:num -> num) t. aone 1 3 (hget r t) < WORD
proof
  intro
  have small "!x. MOD x 256 < 256" { intro; have pos "0 < 256" { arith }; note d div_mod "x" "256"; arith }
  have form "hget r t = octets (MOD (lanes r t 8) 256) (MOD (lanes r t 9) 256) (MOD (lanes r t 10) 256) (MOD (lanes r t 11) 256) (MOD (lanes r t 12) 256) (MOD (lanes r t 13) 256) (MOD (lanes r t 14) 256) (MOD (lanes r t 15) 256)"
  { unfold [hget_def, octets_def]; simp }
  have turn "aone 1 3 (octets (MOD (lanes r t 8) 256) (MOD (lanes r t 9) 256) (MOD (lanes r t 10) 256) (MOD (lanes r t 11) 256) (MOD (lanes r t 12) 256) (MOD (lanes r t 13) 256) (MOD (lanes r t 14) 256) (MOD (lanes r t 15) 256)) = octets (MOD (lanes r t 15) 256) (MOD (lanes r t 14) 256) (MOD (lanes r t 13) 256) (MOD (lanes r t 12) 256) (MOD (lanes r t 11) 256) (MOD (lanes r t 10) 256) (MOD (lanes r t 9) 256) (MOD (lanes r t 8) 256)"
  { apply reversed_octets >> { apply small } }
  rewrite [form, turn]; apply octets_word >> { apply small }
qed

define duo d b x y (r:num -> num) = \i. if i = d then x else if i = b then y else r i;

theorem duo_left: !d b x y r v. UPDATE (duo d b x y r) d v = duo d b v y r
proof intro; unfold [duo_def, UPDATE_def]; apply ext_eq; intro; cases "x' = (d:num)" { simp } { simp } qed

theorem duo_right: !d b x y r v. ~(d = b) ==> UPDATE (duo d b x y r) b v = duo d b x v r
proof
  intro; unfold [duo_def, UPDATE_def]; apply ext_eq; intro
  cases "x' = (d:num)"
  { have no "~(x' = b)" { intro; have e "d = b" { arith }; absurd }; simp }
  { cases "x' = (b:num)" { simp } { simp } }
qed

theorem duo_first: !d b x y r. duo d b x y r d = x
proof intro; unfold [duo_def]; simp qed

theorem duo_second: !d b x y r. ~(d = b) ==> duo d b x y r b = y
proof intro; unfold [duo_def]; have no "~(b = d)" { intro; have e "d = b" { arith }; absurd }; simp qed

theorem write_form: !i s z' c' nf' vf' q f R W r z c p h nf vf P.
  f p = i ==> go i R W r z c p h nf vf = Mach s z' c' q h nf' vf' ==>
  returns f R W (Mach s z' c' q h nf' vf') P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "i" { assumption }; rewrite [h2]; assumption
qed

theorem within_number: !x. x < WORD ==> MOD x 18446744073709551616 = x
proof
  intro; have big "WORD = 18446744073709551616" { simp [WORD_def] }
  apply arith_mod "x" "18446744073709551616" "0" "x" >> arith
qed

theorem count_lanes: !t d b X q f R W r z c p h nf vf P.
  f p = Vector (Vfmovx d t) ==> f (p + 4) = Vector (Vmovh b t) ==>
  f (p + 8) = Ext (Dp1 1 3 d d) ==> f (p + 12) = Ext (Dp1 1 3 b b) ==>
  f (p + 16) = Ext (Dp1 1 4 d d) ==> f (p + 20) = Ext (Dp1 1 4 b b) ==>
  f (p + 24) = Addi b b 64 ==> f (p + 28) = Ext (AddI 1 1 1 31 d 64) ==>
  f (p + 32) = Ext (Csel 1 0 0 d b d 0) ==> f (p + 36) = Ext (Bfm 1 2 d d 3 63) ==>
  p + 40 = q ==> q < WORD ==> d < 16 ==> b < 16 ==> ~(d = b) ==> flagged r t X ==>
  (!k e g a s. (!y. ~(y = d) ==> ~(y = b) ==> k y = r y) ==> k d = run 16 X ==>
    returns f R W (Mach k e g q h a s) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have p1 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have p2 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have p3 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have p4 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have p5 "WADD (p + 16) 4 = p + 20" { apply wadd_small >> arith }
  have p6 "WADD (p + 20) 4 = p + 24" { apply wadd_small >> arith }
  have p7 "WADD (p + 24) 4 = p + 28" { apply wadd_small >> arith }
  have p8 "WADD (p + 28) 4 = p + 32" { apply wadd_small >> arith }
  have p9 "WADD (p + 32) 4 = p + 36" { apply wadd_small >> arith }
  have pt "WADD (p + 36) 4 = q" { apply wadd_small >> arith }
  have nd "(d = 31) = F" { have u "~(d = 31)" { arith }; simp }
  have nb "(b = 31) = F" { have u "~(b = 31)" { arith }; simp }
  have low "aone 1 4 (aone 1 3 (dget r t)) = 8 * run 8 X" { apply count_low; assumption }
  have high "aone 1 4 (aone 1 3 (hget r t)) = 8 * run 8 (\i. X (8 + i))" { apply count_high; assumption }
  note most run_most "8" "X"
  note more run_most "8" "\(i:num). X (8 + i)"
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  note s0 dget_small "r" "t"; note s1 hget_small "r" "t"
  note s2 turned_low "r" "t"; note s3 turned_high "r" "t"
  have m0 "MOD (dget r t) 18446744073709551616 = dget r t" { apply within_number; assumption }
  have m1 "MOD (hget r t) 18446744073709551616 = hget r t" { apply within_number; assumption }
  have m2 "MOD (aone 1 3 (dget r t)) 18446744073709551616 = aone 1 3 (dget r t)" { apply within_number; assumption }
  have m3 "MOD (aone 1 3 (hget r t)) 18446744073709551616 = aone 1 3 (hget r t)" { apply within_number; assumption }
  have m4 "MOD (8 * run 8 X) 18446744073709551616 = 8 * run 8 X" { apply within_number; arith }
  have m5 "MOD (8 * run 8 (\i. X (8 + i))) 18446744073709551616 = 8 * run 8 (\i. X (8 + i))" { apply within_number; arith }
  have m6 "MOD (8 * run 8 (\i. X (8 + i)) + 64) 18446744073709551616 = 8 * run 8 (\i. X (8 + i)) + 64" { apply within_number; arith }
  have low1 "duo d b (dget r t) (r b) r d = dget r t" { apply duo_first }
  have base "UPDATE r d (dget r t) = duo d b (dget r t) (r b) r"
  { unfold [duo_def, UPDATE_def]; apply ext_eq; intro; cases "x = (d:num)" { simp } { cases "x = (b:num)" { simp } { simp } } }
  have same "hget (duo d b (dget r t) (r b) r) t = hget r t"
  { unfold [hget_def, lanes_at]
    have away "!j. duo d b (dget r t) (r b) r (64 + 16 * t + j) = r (64 + 16 * t + j)"
    { intro; unfold [duo_def]; have n1 "~(64 + 16 * t + j = d)" { arith }; have n2 "~(64 + 16 * t + j = b)" { arith }; simp }
    rewrite [away] }
  apply write_form "Vector (Vfmovx d t)" "duo d b (dget r t) (r b) r" "z" "c" "nf" "vf" "p + 4" { assumption } { rewrite [go_def, vgo_def, p1, base] }
  apply write_form "Vector (Vmovh b t)" "duo d b (dget r t) (hget r t) r" "z" "c" "nf" "vf" "p + 8" { assumption } { have sw "UPDATE (duo d b (dget r t) (r b) r) b (hget r t) = duo d b (dget r t) (hget r t) r" { apply duo_right; assumption }; rewrite [go_def, vgo_def, p2, same, sw] }
  apply write_form "Ext (Dp1 1 3 d d)" "duo d b (aone 1 3 (dget r t)) (hget r t) r" "z" "c" "nf" "vf" "p + 12" { assumption } { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, duo_first, alim_def]; simp [m0, m2, duo_left, p3] }
  apply write_form "Ext (Dp1 1 3 b b)" "duo d b (aone 1 3 (dget r t)) (aone 1 3 (hget r t)) r" "z" "c" "nf" "vf" "p + 16" { assumption }
  { have at "duo d b (aone 1 3 (dget r t)) (hget r t) r b = hget r t" { apply duo_second; assumption }
    have sw "UPDATE (duo d b (aone 1 3 (dget r t)) (hget r t) r) b (aone 1 3 (hget r t)) = duo d b (aone 1 3 (dget r t)) (aone 1 3 (hget r t)) r" { apply duo_right; assumption }
    rewrite [go_def, ago_def, aput_def, aget_def, nb, select_no, at, alim_def]; simp [m1, m3, sw, p4] }
  apply write_form "Ext (Dp1 1 4 d d)" "duo d b (8 * run 8 X) (aone 1 3 (hget r t)) r" "z" "c" "nf" "vf" "p + 20" { assumption }
  { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, duo_first, alim_def]; simp [m2, low, m4, duo_left, p5] }
  apply write_form "Ext (Dp1 1 4 b b)" "duo d b (8 * run 8 X) (8 * run 8 (\i. X (8 + i))) r" "z" "c" "nf" "vf" "p + 24" { assumption }
  { have at "duo d b (8 * run 8 X) (aone 1 3 (hget r t)) r b = aone 1 3 (hget r t)" { apply duo_second; assumption }
    have sw "UPDATE (duo d b (8 * run 8 X) (aone 1 3 (hget r t)) r) b (8 * run 8 (\i. X (8 + i))) = duo d b (8 * run 8 X) (8 * run 8 (\i. X (8 + i))) r" { apply duo_right; assumption }
    rewrite [go_def, ago_def, aput_def, aget_def, nb, select_no, at, alim_def]; simp [m3, high, m5, sw, p6] }
  apply write_form "Addi b b 64" "duo d b (8 * run 8 X) (8 * run 8 (\i. X (8 + i)) + 64) r" "z" "c" "nf" "vf" "p + 28" { assumption }
  { have at "duo d b (8 * run 8 X) (8 * run 8 (\i. X (8 + i))) r b = 8 * run 8 (\i. X (8 + i))" { apply duo_second; assumption }
    have sum "WADD (8 * run 8 (\i. X (8 + i))) 64 = 8 * run 8 (\i. X (8 + i)) + 64" { apply wadd_small >> arith }
    have sw "UPDATE (duo d b (8 * run 8 X) (8 * run 8 (\i. X (8 + i))) r) b (8 * run 8 (\i. X (8 + i)) + 64) = duo d b (8 * run 8 X) (8 * run 8 (\i. X (8 + i)) + 64) r" { apply duo_right; assumption }
    rewrite [go_def, at, sum, sw, p7] }
  apply compare_small "64" "d" "8 * run 8 X" "p + 32" { assumption } { apply duo_first } { arith } { arith } { assumption }
  intro
  have at "duo d b (8 * run 8 X) (8 * run 8 (\i. X (8 + i)) + 64) r b = 8 * run 8 (\i. X (8 + i)) + 64" { apply duo_second; assumption }
  have pick "(if 8 * run 8 X = 64 then 8 * run 8 (\i. X (8 + i)) + 64 else 8 * run 8 X) = 8 * run 16 X"
  { note both run_halves "X"; rewrite [both]; cases "run 8 X = 8" { have v "run 8 X = 8" { assumption }; rewrite [v]; simp; arith } { have v "~(8 * run 8 X = 64)" { arith }; simp } }
  note all run_most "16" "X"
  have m7 "MOD (8 * run 16 X) 18446744073709551616 = 8 * run 16 X" { apply within_number; arith }
  apply write_form "Ext (Csel 1 0 0 d b d 0)" "duo d b (8 * run 16 X) (8 * run 8 (\i. X (8 + i)) + 64) r" "8 * run 8 X = 64" "64 <= 8 * run 8 X" "a" "b'" "p + 36" { assumption }
  { rewrite [go_def, ago_def, aput_def, aget_def, acs_def, aholds_def, nd, nb, select_no, duo_first, at, alim_def]; simp [m4, m6, pick, m7, duo_left, p9] }
  have third "MOD (abfm 1 2 3 63 (8 * run 16 X) (8 * run 16 X)) 18446744073709551616 = run 16 X"
  { simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, abits_def, pow2_num, pow2_def]
    have cut "DIV (8 * run 16 X) 8 = run 16 X" { apply arith_div "8 * run 16 X" "8" "run 16 X" "0" >> arith }
    rewrite [cut]; arith }
  apply write_form "Ext (Bfm 1 2 d d 3 63)" "duo d b (run 16 X) (8 * run 8 (\i. X (8 + i)) + 64) r" "8 * run 8 X = 64" "64 <= 8 * run 8 X" "a" "b'" "q" { assumption }
  { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, duo_first, alim_def]; simp [m7, third, duo_left, pt] }
  apply h17
  { intro; unfold [duo_def]; simp }
  { apply duo_first }
qed

theorem lane_keep: !t u (k:num -> num) r X. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
  ~(u = t) ==> (!j. j < 16 ==> r (64 + 16 * u + j) = X j) ==> !j. j < 16 ==> k (64 + 16 * u + j) = X j
proof
  intro
  have same "k (64 + 16 * u + j) = r (64 + 16 * u + j)" { apply lane_other "k" "r" "t" >> assumption }
  rewrite [same]; apply h3; assumption
qed

theorem lane_form: !t (k:num -> num) X Y. (!j. j < 16 ==> k (64 + 16 * t + j) = X j) ==>
  (!j. j < 16 ==> X j = Y j) ==> !j. j < 16 ==> k (64 + 16 * t + j) = Y j
proof
  intro
  have a "k (64 + 16 * t + j) = X j" { apply h1; assumption }
  have b "X j = Y j" { apply h2; assumption }
  rewrite [a, b]
qed

theorem mark_other: !x (n:num). (if (if x = n then 255 else 0) = 0 then 255 else 0) = (if ~(x = n) then 255 else 0)
proof intro; cases "x = (n:num)" >> simp qed

theorem mark_from: !x n. (if (if x <= n then x else n) = n then 255 else 0) = (if n <= x then 255 else 0)
proof
  intro; cases "x <= n"
  { cases "x = n"
    { have a "n <= x" { arith }; have b "n <= n" { arith }; simp }
    { have a "~(n <= x)" { arith }; simp } }
  { have a "n <= x" { arith }; simp }
qed

theorem mark_upto: !x n. (if (if x <= n then x else n) = x then 255 else 0) = (if x <= n then 255 else 0)
proof
  intro; cases "x <= n"
  { simp }
  { have a "~(n = x)" { arith }; simp }
qed

theorem mark_both: !p q. (if (if p then 255 else 0) <= (if q then 255 else 0) then (if p then 255 else 0) else (if q then 255 else 0)) = (if p /\ q then 255 else 0)
proof intro; cases "p" >> { cases "q" >> simp } qed

theorem mark_turn: !p. (if (if p then 255 else 0) = 0 then 255 else 0) = (if p then 0 else 255)
proof intro; cases "p" >> simp qed

theorem flags_from: !t (r:num -> num) X. (!j. j < 16 ==> r (64 + 16 * t + j) = (if X j then 0 else 255)) ==> flagged r t X
proof intro; unfold [flagged_def]; assumption qed

theorem lanes_kept: !t (k:num -> num) r s. ~(t < 24) ==> t < 27 ==>
  (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
  (!y. ~(448 <= y /\ y < 496) ==> r y = s y) ==> !y. ~(448 <= y /\ y < 496) ==> k y = s y
proof
  intro
  have a "k y = r y" { apply h3; intro; have b "448 <= y /\ y < 496" { split >> arith }; absurd }
  have b "r y = s y" { apply h4; assumption }
  rewrite [a, b]
qed

theorem spread_byte: !n j. n < 256 ==> j < 8 ==> MOD (DIV (n * 72340172838076673) (pow2 (8 * j))) 256 = n
proof
  intro
  have each "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { arith }
  cases each
  { rewrite [h3]
    have size "pow2 0 = 1" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 1 = n * 72340172838076673" { apply arith_div "n * 72340172838076673" "1" "n * 72340172838076673" "n * 0" >> arith }
    have low "MOD (n * 72340172838076673) 256 = n" { apply arith_mod "n * 72340172838076673" "256" "n * 282578800148737" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 8 = 256" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 256 = n * 282578800148737" { apply arith_div "n * 72340172838076673" "256" "n * 282578800148737" "n * 1" >> arith }
    have low "MOD (n * 282578800148737) 256 = n" { apply arith_mod "n * 282578800148737" "256" "n * 1103823438081" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 16 = 65536" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 65536 = n * 1103823438081" { apply arith_div "n * 72340172838076673" "65536" "n * 1103823438081" "n * 257" >> arith }
    have low "MOD (n * 1103823438081) 256 = n" { apply arith_mod "n * 1103823438081" "256" "n * 4311810305" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 24 = 16777216" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 16777216 = n * 4311810305" { apply arith_div "n * 72340172838076673" "16777216" "n * 4311810305" "n * 65793" >> arith }
    have low "MOD (n * 4311810305) 256 = n" { apply arith_mod "n * 4311810305" "256" "n * 16843009" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 32 = 4294967296" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 4294967296 = n * 16843009" { apply arith_div "n * 72340172838076673" "4294967296" "n * 16843009" "n * 16843009" >> arith }
    have low "MOD (n * 16843009) 256 = n" { apply arith_mod "n * 16843009" "256" "n * 65793" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 40 = 1099511627776" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 1099511627776 = n * 65793" { apply arith_div "n * 72340172838076673" "1099511627776" "n * 65793" "n * 4311810305" >> arith }
    have low "MOD (n * 65793) 256 = n" { apply arith_mod "n * 65793" "256" "n * 257" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 48 = 281474976710656" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 281474976710656 = n * 257" { apply arith_div "n * 72340172838076673" "281474976710656" "n * 257" "n * 1103823438081" >> arith }
    have low "MOD (n * 257) 256 = n" { apply arith_mod "n * 257" "256" "n * 1" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 56 = 72057594037927936" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 72057594037927936 = n * 1" { apply arith_div "n * 72340172838076673" "72057594037927936" "n * 1" "n * 282578800148737" >> arith }
    have low "MOD (n * 1) 256 = n" { apply arith_mod "n * 1" "256" "n * 0" "n" >> arith }
    rewrite [size, cut, low] }
qed

theorem lane_prime: !t b n v m q f R W r z c p h nf vf P.
  f p = Vector (Vfmovd t b) ==> f m = Vector (Vinsh t b) ==> WADD p 4 = m ==> WADD m 4 = q ==>
  b < 32 ==> r b = v ==> v = n * 72340172838076673 ==> n < 256 ==>
  (!w. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> w y = r y) ==>
    (!j. j < 16 ==> w (64 + 16 * t + j) = n) ==> returns f R W (Mach w z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc1 "WADD p 4 = m" { assumption }
  have pc2 "WADD m 4 = q" { assumption }
  have value "r b = v" { assumption }
  have still "setv r t (dput v) b = v" { have away "setv r t (dput v) b = r b" { apply setv_other; left; arith }; rewrite [away, value] }
  apply write_form "Vector (Vfmovd t b)" "setv r t (dput v)" "z" "c" "nf" "vf" "m" { assumption } { rewrite [go_def, vgo_def, pc1, value] }
  apply write_form "Vector (Vinsh t b)" "hput (setv r t (dput v)) t v" "z" "c" "nf" "vf" "q" { assumption } { rewrite [go_def, vgo_hput, pc2, still] }
  apply h9
  { intro; have out "y < 64 + 16 * t \/ 64 + 16 * t + 16 <= y" { cases "y < 64 + 16 * t" { left; assumption } { right; cases "64 + 16 * t + 16 <= y" { assumption } { have in "64 + 16 * t <= y /\ y < 64 + 16 * t + 16" { split >> arith }; absurd } } }
    have a "hput (setv r t (dput v)) t v y = setv r t (dput v) y" { unfold [hput_def]; apply setv_other; assumption }
    have b "setv r t (dput v) y = r y" { apply setv_other; assumption }
    rewrite [a, b] }
  { intro
    have up "lanes (hput (setv r t (dput v)) t v) t j = n"
    { unfold [hput_def]
      have at "lanes (setv (setv r t (dput v)) t (\i. if i < 8 then lanes (setv r t (dput v)) t i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) t j = (if j < 8 then lanes (setv r t (dput v)) t j else MOD (DIV v (pow2 (8 * DIFF j 8))) 256)" { note g setv_lane "setv r t (dput v)" "t" "\i. if i < 8 then lanes (setv r t (dput v)) t i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256" "j"; apply g; assumption }
      rewrite [at]
      cases "j < 8"
      { have low "lanes (setv r t (dput v)) t j = dput v j" { apply setv_lane; assumption }
        have yes "(j < 8) = T" { simp }
        rewrite [yes, select_yes, low]; rewrite [dput_def, yes, select_yes]; rewrite [h7]; apply spread_byte >> assumption }
      { have no "(j < 8) = F" { simp }
        have back "DIFF j 8 < 8" { diffs; arith }
        rewrite [no, select_no]; rewrite [h7]; apply spread_byte >> assumption } }
    unfold_at up [lanes_at]; assumption }
qed

theorem named_state: !f R W r z c p h nf vf P.
  (!w. (!y. w y = r y) ==> returns f R W (Mach w z c p h nf vf) P) ==> returns f R W (Mach r z c p h nf vf) P
proof intro; apply h1; intro; close qed

define near (w:num -> num) r d b = !y. ~(y = d) ==> ~(y = b) ==> ~(448 <= y /\ y < 576) ==> w y = r y;

theorem near_low: !w r d b n v. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==> n < 24 ==> dget r n = v ==> dget w n = v
proof
  intro; unfold_at h1 [near_def]; unfold_at h5 [dget_def, lanes_at, add_zero]; unfold [dget_def, lanes_at]
  have each "!j. j < 16 ==> w (64 + 16 * n + j) = r (64 + 16 * n + j)" { intro; apply h1 { intro; cases h2 >> arith } { intro; cases h3 >> arith } { intro; arith } }
  have l1 "w (64 + 16 * n + 1) = r (64 + 16 * n + 1)" { apply each; arith }
  have l2 "w (64 + 16 * n + 2) = r (64 + 16 * n + 2)" { apply each; arith }
  have l3 "w (64 + 16 * n + 3) = r (64 + 16 * n + 3)" { apply each; arith }
  have l4 "w (64 + 16 * n + 4) = r (64 + 16 * n + 4)" { apply each; arith }
  have l5 "w (64 + 16 * n + 5) = r (64 + 16 * n + 5)" { apply each; arith }
  have l6 "w (64 + 16 * n + 6) = r (64 + 16 * n + 6)" { apply each; arith }
  have l7 "w (64 + 16 * n + 7) = r (64 + 16 * n + 7)" { apply each; arith }
  have z "64 + 16 * n + 0 = 64 + 16 * n" { arith }
  have base "w (64 + 16 * n) = r (64 + 16 * n)" { apply h1 { intro; cases h2 >> arith } { intro; cases h3 >> arith } { intro; arith } }
  rewrite [z, base, l1, l2, l3, l4, l5, l6, l7]; assumption
qed

theorem near_high: !w r d b n v. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==> n < 24 ==> hget r n = v ==> hget w n = v
proof
  intro; unfold_at h1 [near_def]; unfold_at h5 [hget_def, lanes_at]; unfold [hget_def, lanes_at]
  have each "!j. j < 16 ==> w (64 + 16 * n + j) = r (64 + 16 * n + j)" { intro; apply h1 { intro; cases h2 >> arith } { intro; cases h3 >> arith } { intro; arith } }
  have l0 "w (64 + 16 * n + 8) = r (64 + 16 * n + 8)" { apply each; arith }
  have l1 "w (64 + 16 * n + 9) = r (64 + 16 * n + 9)" { apply each; arith }
  have l2 "w (64 + 16 * n + 10) = r (64 + 16 * n + 10)" { apply each; arith }
  have l3 "w (64 + 16 * n + 11) = r (64 + 16 * n + 11)" { apply each; arith }
  have l4 "w (64 + 16 * n + 12) = r (64 + 16 * n + 12)" { apply each; arith }
  have l5 "w (64 + 16 * n + 13) = r (64 + 16 * n + 13)" { apply each; arith }
  have l6 "w (64 + 16 * n + 14) = r (64 + 16 * n + 14)" { apply each; arith }
  have l7 "w (64 + 16 * n + 15) = r (64 + 16 * n + 15)" { apply each; arith }
  rewrite [l0, l1, l2, l3, l4, l5, l6, l7]; assumption
qed

theorem near_reg: !w r d b n v. near w r d b ==> ~(n = d) ==> ~(n = b) ==> n < 32 ==> r n = v ==> w n = v
proof
  intro; unfold_at h1 [near_def]
  have same "w n = r n" { apply h1 { assumption } { assumption } { intro; arith } }
  rewrite [same]; assumption
qed

theorem near_saved: !w r d b s. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==>
  (!j. 16 <= j ==> ~scratch j ==> r j = s j) ==> !j. 16 <= j ==> ~scratch j ==> w j = s j
proof
  intro; unfold_at h1 [near_def]
  have out "~(448 <= j /\ j < 576)" { intro; have in "scratch j" { unfold [scratch_def]; split { arith } { right; split >> arith } }; absurd }
  have nd "~(j = d)" { intro; cases h2 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have nb "~(j = b)" { intro; cases h3 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have now "w j = r j" { apply h1 >> assumption }
  rewrite [now]; apply h4 >> assumption
qed

theorem near_linked: !w r d b s. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==>
  (!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> r j = s j) ==> !j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> w j = s j
proof
  intro; unfold_at h1 [near_def]
  have out "~(448 <= j /\ j < 576)" { intro; have in "scratch j" { unfold [scratch_def]; split { arith } { right; split >> arith } }; absurd }
  have nd "~(j = d)" { intro; cases h2 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have nb "~(j = b)" { intro; cases h3 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have now "w j = r j" { apply h1 >> assumption }
  rewrite [now]; apply h4 >> assumption
qed

theorem near_lane: !t (w:num -> num) r. 24 <= t ==> t < 32 ==>
  (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> w y = r y) ==> near w r 448 448
proof
  intro; unfold [near_def]; intro; apply h3; intro
  have in "448 <= y /\ y < 576" { split >> arith }; absurd
qed

theorem near_count: !(w:num -> num) k r d b. (!y. ~(448 <= y /\ y < 496) ==> k y = r y) ==>
  (!y. ~(y = d) ==> ~(y = b) ==> w y = k y) ==> near w r d b
proof
  intro; unfold [near_def]; intro
  have one "w y = k y" { apply h2 >> assumption }
  have two "k y = r y" { apply h1; intro; have in "448 <= y /\ y < 576" { split >> arith }; absurd }
  rewrite [one, two]
qed

theorem lane_hold: !t (w:num -> num) k d b X. (!y. ~(y = d) ==> ~(y = b) ==> w y = k y) ==> d < 64 ==> b < 64 ==>
  (!j. j < 16 ==> k (64 + 16 * t + j) = X j) ==> !j. j < 16 ==> w (64 + 16 * t + j) = X j
proof
  intro
  have same "w (64 + 16 * t + j) = k (64 + 16 * t + j)" { apply h1 >> arith }
  rewrite [same]; apply h4; assumption
qed

define laned (u:num -> num) t n = !j. j < 16 ==> u (64 + 16 * t + j) = n;

theorem laned_open: !u t n. laned u t n ==> !j. j < 16 ==> u (64 + 16 * t + j) = n
proof intro; unfold_at h1 [laned_def]; apply h1; assumption qed

theorem laned_close: !u t n. (!j. j < 16 ==> u (64 + 16 * t + j) = n) ==> laned u t n
proof intro; unfold [laned_def]; assumption qed

theorem laned_spot: !u t n b. laned u t n ==> b = 64 + 16 * t ==> !j. j < 16 ==> u (b + j) = n
proof intro; rewrite [h2]; unfold_at h1 [laned_def]; apply h1; assumption qed
