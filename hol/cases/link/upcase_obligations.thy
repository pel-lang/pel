theorem ob_main_13_0: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out)
  ==> (0 <= len_input)
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro; close qed

theorem ob_main_13_1: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out)
  ==> (!v_j. (0 <= v_j /\ v_j < 0) ==> ((spec_lower (v_input v_j)) ==> (((v_out v_j) + 32) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro; use spec_lower_def "(v_input v_j)"; close qed

theorem ob_main_13_2: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out)
  ==> (!v_j. (0 <= v_j /\ v_j < 0) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out v_j) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro; use spec_lower_def "(v_input v_j)"; close qed

theorem ob_main_20_3: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256)
  ==> (i_1 < len_input)
proof intro; close qed

theorem ob_main_22_4: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    ((97 <= c_3) /\ (c_3 <= 122))
  ==> (32 <= c_3)
proof intro; close qed

theorem ob_main_22_5: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    ((97 <= c_3) /\ (c_3 <= 122))
  ==> (i_1 < len_out)
proof intro; close qed

theorem ob_main_26_6: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    ((97 <= c_3) /\ (c_3 <= 122))
  ==> ((i_1 + 1) < 18446744073709551616)
proof intro; close qed

theorem ob_main_13_7: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    ((97 <= c_3) /\ (c_3 <= 122)) ==>
    (i_4 < 18446744073709551616) ==>
    (i_4 = (i_1 + 1))
  ==> ((DIFF len_input i_4) < (DIFF len_input i_1))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use spec_lower_def "c_3"; close qed

theorem ob_main_13_8: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    ((97 <= c_3) /\ (c_3 <= 122)) ==>
    (i_4 < 18446744073709551616) ==>
    (i_4 = (i_1 + 1))
  ==> (i_4 <= len_input)
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use spec_lower_def "c_3"; close qed

theorem ob_main_13_9: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    ((97 <= c_3) /\ (c_3 <= 122)) ==>
    (i_4 < 18446744073709551616) ==>
    (i_4 = (i_1 + 1))
  ==> (!v_j. (0 <= v_j /\ v_j < i_4) ==> ((spec_lower (v_input v_j)) ==> ((((UPDATE v_out_2 i_1 (MOD (DIFF c_3 32) 256)) v_j) + 32) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use f7_0 "v_j"; use f8_0 "v_j"; use spec_lower_def "(v_input v_j)"; use spec_lower_def "c_3"; close qed

theorem ob_main_13_10: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    ((97 <= c_3) /\ (c_3 <= 122)) ==>
    (i_4 < 18446744073709551616) ==>
    (i_4 = (i_1 + 1))
  ==> (!v_j. (0 <= v_j /\ v_j < i_4) ==> ((~(spec_lower (v_input v_j))) ==> (((UPDATE v_out_2 i_1 (MOD (DIFF c_3 32) 256)) v_j) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use f7_0 "v_j"; use f8_0 "v_j"; use spec_lower_def "(v_input v_j)"; use spec_lower_def "c_3"; close qed

theorem ob_main_24_11: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    (~((97 <= c_3) /\ (c_3 <= 122)))
  ==> (i_1 < len_out)
proof intro; close qed

theorem ob_main_26_12: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    (~((97 <= c_3) /\ (c_3 <= 122)))
  ==> ((i_1 + 1) < 18446744073709551616)
proof intro; close qed

theorem ob_main_13_13: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    (~((97 <= c_3) /\ (c_3 <= 122))) ==>
    (i_5 < 18446744073709551616) ==>
    (i_5 = (i_1 + 1))
  ==> ((DIFF len_input i_5) < (DIFF len_input i_1))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use spec_lower_def "c_3"; close qed

theorem ob_main_13_14: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    (~((97 <= c_3) /\ (c_3 <= 122))) ==>
    (i_5 < 18446744073709551616) ==>
    (i_5 = (i_1 + 1))
  ==> (i_5 <= len_input)
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use spec_lower_def "c_3"; close qed

theorem ob_main_13_15: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    (~((97 <= c_3) /\ (c_3 <= 122))) ==>
    (i_5 < 18446744073709551616) ==>
    (i_5 = (i_1 + 1))
  ==> (!v_j. (0 <= v_j /\ v_j < i_5) ==> ((spec_lower (v_input v_j)) ==> ((((UPDATE v_out_2 i_1 (MOD c_3 256)) v_j) + 32) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use f7_0 "v_j"; use f8_0 "v_j"; use spec_lower_def "(v_input v_j)"; use spec_lower_def "c_3"; close qed

theorem ob_main_13_16: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (i_1 < len_input) ==>
    ((v_input i_1) < 256) ==>
    (c_3 < 18446744073709551616) ==>
    (c_3 = (v_input i_1)) ==>
    (~((97 <= c_3) /\ (c_3 <= 122))) ==>
    (i_5 < 18446744073709551616) ==>
    (i_5 = (i_1 + 1))
  ==> (!v_j. (0 <= v_j /\ v_j < i_5) ==> ((~(spec_lower (v_input v_j))) ==> (((UPDATE v_out_2 i_1 (MOD c_3 256)) v_j) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; intro_role f10; intro_role f11; intro_role f12; intro_role f13; intro_role f14; intro_role f15; intro; use f7_0 "v_j"; use f8_0 "v_j"; use spec_lower_def "(v_input v_j)"; use spec_lower_def "c_3"; close qed

theorem ob_main_28_17: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (~(i_1 < len_input))
  ==> (len_input = len_input)
proof intro; close qed

theorem ob_main_28_18: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (~(i_1 < len_input))
  ==> (!v_j. (0 <= v_j /\ v_j < len_input) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; each f; intro; close qed

theorem ob_main_28_19: !(len_input:num) (v_input:num -> num) (len_out:num) (v_out:num -> num) (i_1:num) (v_out_2:num -> num) (c_3:num) (i_4:num) (i_5:num).
    (len_input < 18446744073709551616) ==>
    (!i. i < len_input ==> v_input i < 256) ==>
    (len_out < 18446744073709551616) ==>
    (!i. i < len_out ==> v_out i < 256) ==>
    (len_input <= len_out) ==>
    (i_1 < 18446744073709551616) ==>
    (i_1 <= len_input) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((spec_lower (v_input v_j)) ==> (((v_out_2 v_j) + 32) = (v_input v_j)))) ==>
    (!v_j. (0 <= v_j /\ v_j < i_1) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j)))) ==>
    (~(i_1 < len_input))
  ==> (!v_j. (0 <= v_j /\ v_j < len_input) ==> ((~(spec_lower (v_input v_j))) ==> ((v_out_2 v_j) = (v_input v_j))))
proof intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro_role f0; intro_role f1; intro_role f2; intro_role f3; intro_role f4; intro_role f5; intro_role f6; intro_role f7; intro_role f8; intro_role f9; each f; intro; close qed

