theorem view_update: !(h:num -> num) b i v j. UPDATE h (b + i) v (b + j) = UPDATE (\j. h (b + j)) i v j
proof intro; unfold [UPDATE_def]; close qed

theorem t: !(R:(num -> bool)) (W:(num -> bool)) (f:(num -> instr)) (h:(num -> num)) (h1:(num -> num)) (k1:(num -> num)) (pp1:num) (q:num) (r:(num -> num)) (v_input:(num -> num)) (v_out:(num -> num)) .
  (installed pel_main_code f q) ==>
  (q + 120 < WORD) ==>
  (!y. r y < WORD) ==>
  (!p. h p < 256) ==>
  (r 0 + r 1 < WORD) ==>
  (!i. i < r 1 ==> R (r 0 + i) /\ h (r 0 + i) = v_input i) ==>
  (r 2 + r 3 < WORD) ==>
  (!i. i < r 3 ==> R (r 2 + i) /\ h (r 2 + i) = v_out i) ==>
  (!i. i < r 3 ==> W (r 2 + i)) ==>
  (!i. !j. i < r 3 ==> j < r 1 ==> ~r 2 + i = r 0 + j) ==>
  (pel_main_requires (r 1) v_input (r 3) v_out) ==>
  (f q = Movz 4 0) ==>
  (f (q + 4) = Movz 5 0) ==>
  (f (q + 8) = Cmp 5 1) ==>
  (f (q + 12) = Bhs 96) ==>
  (f (q + 16) = Ldrb 6 0 5) ==>
  (f (q + 20) = Movz 11 97) ==>
  (f (q + 24) = Cmp 6 11) ==>
  (f (q + 28) = CsetLo 10) ==>
  (f (q + 32) = Movz 11 0) ==>
  (f (q + 36) = Cmp 10 11) ==>
  (f (q + 40) = CsetEq 10) ==>
  (f (q + 44) = Movz 11 122) ==>
  (f (q + 48) = Cmp 11 6) ==>
  (f (q + 52) = CsetLo 11) ==>
  (f (q + 56) = Movz 12 0) ==>
  (f (q + 60) = Cmp 11 12) ==>
  (f (q + 64) = CsetEq 11) ==>
  (f (q + 68) = Add 10 10 11) ==>
  (f (q + 72) = Movz 11 2) ==>
  (f (q + 76) = Cmp 10 11) ==>
  (f (q + 80) = Bne 16) ==>
  (f (q + 84) = Subi 11 6 32) ==>
  (f (q + 88) = Strb 11 2 5) ==>
  (f (q + 92) = Branch 8) ==>
  (f (q + 96) = Strb 6 2 5) ==>
  (f (q + 100) = Addi 5 5 1) ==>
  (f (q + 104) = Branch 18446744073709551520) ==>
  (f (q + 108) = Mov 4 1) ==>
  (f (q + 112) = Mov 0 4) ==>
  (f (q + 116) = Ret) ==>
  (r 1 <= r 3) ==>
  (!i. i < r 1 ==> h (r 0 + i) = v_input i) ==>
  (!i. i < r 3 ==> h (r 2 + i) = v_out i) ==>
  (0 = 0) ==>
  (pp1 = q + 8) ==>
  (k1 0 = r 0) ==>
  (k1 1 = r 1) ==>
  (k1 2 = r 2) ==>
  (k1 3 = r 3) ==>
  (!y. 16 <= y ==> k1 y = r y) ==>
  (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) ==>
  (k1 5 <= r 1) ==>
  (!v_j. 0 <= v_j /\ v_j < k1 5 ==> spec_lower (v_input v_j) ==> h1 (r 2 + v_j) + 32 = v_input v_j) ==>
  (!v_j. 0 <= v_j /\ v_j < k1 5 ==> ~spec_lower (v_input v_j) ==> h1 (r 2 + v_j) = v_input v_j) ==>
  (k1 0 = r 0) ==>
  (k1 1 = r 1) ==>
  (k1 2 = r 2) ==>
  (k1 3 = r 3) ==>
  (!i. i < r 1 ==> h1 (r 0 + i) = v_input i) ==>
  (WADD (q + 12) 96 = q + 108) ==>
  (~r 1 <= k1 5) ==>
  (WADD (r 0) (k1 5) = r 0 + k1 5) ==>
  (r 0 + k1 5 < WORD) ==>
  (R (r 0 + k1 5)) ==>
  (WADD (if 97 <= h1 (r 0 + k1 5) then 1 else 0) (if h1 (r 0 + k1 5) <= 122 then 1 else 0) = (if 97 <= h1 (r 0 + k1 5) then 1 else 0) + (if h1 (r 0 + k1 5) <= 122 then 1 else 0)) ==>
  ((if 97 <= h1 (r 0 + k1 5) then 1 else 0) + (if h1 (r 0 + k1 5) <= 122 then 1 else 0) < WORD) ==>
  (WADD (q + 80) 16 = q + 96) ==>
  (97 <= h1 (r 0 + k1 5)) ==>
  (h1 (r 0 + k1 5) <= 122) ==>
  (WSUB (h1 (r 0 + k1 5)) 32 = DIFF (h1 (r 0 + k1 5)) 32) ==>
  (h1 (r 0 + k1 5) = 32 + DIFF (h1 (r 0 + k1 5)) 32) ==>
  (WADD (r 2) (k1 5) = r 2 + k1 5) ==>
  (r 2 + k1 5 < WORD) ==>
  (W (r 2 + k1 5)) ==>
  (WADD (q + 92) 8 = q + 100) ==>
  (WADD (k1 5) 1 = k1 5 + 1) ==>
  (WADD (q + 104) 18446744073709551520 = q + 8) ==>
  (r 1 = k1 5 + 1 + DIFF (r 1) (k1 5 + 1)) ==>
  (r 1 = k1 5 + DIFF (r 1) (k1 5)) ==>
  (!v_j. 0 <= v_j /\ v_j < k1 5 + 1 ==> spec_lower (v_input v_j) ==> UPDATE h1 (r 2 + k1 5) (MOD (DIFF (h1 (r 0 + k1 5)) 32) 256) (r 2 + v_j) + 32 = v_input v_j)
proof intro
  have rngi "!i. i < r 1 ==> v_input i < 256" { intro; use_given "!i. i < r 1 ==> h (r 0 + i) = v_input i" "i"; use_given "!p. h p < 256" "r 0 + i"; close }
  have rngo "!i. i < r 3 ==> v_out i < 256" { intro; use_given "!i. i < r 3 ==> h (r 2 + i) = v_out i" "i"; use_given "!p. h p < 256" "r 2 + i"; close }
  use_given "!y. r y < WORD" "1"; use_given "!y. r y < WORD" "3"; use WORD_def
  use rngi "k1 5"
  use_given "!i. i < r 1 ==> h1 (r 0 + i) = v_input i" "k1 5"
  use ob_main_13_9 "r 1" "v_input" "r 3" "v_out" "k1 5" "\j. h1 (r 2 + j)" "h1 (r 0 + k1 5)" "k1 5 + 1" "0" "v_j"
  use view_update "h1" "r 2" "k1 5" "MOD (DIFF (h1 (r 0 + k1 5)) 32) 256" "v_j"
  close
qed
