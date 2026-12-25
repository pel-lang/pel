define pair_bytes = Byte 33 (Byte 105 (Byte 37 (Byte 56 (Byte 98 (Byte 252 (Byte 159 (Byte 200 (Byte 196 (Byte 192 (Byte 191 (Byte 248 (Byte 132 (Byte 0 (Byte 2 (Byte 203 (Byte 196 (Byte 255 (Byte 255 (Byte 181 (Byte 32 (Byte 105 (Byte 103 (Byte 56 (Byte 192 (Byte 3 (Byte 95 (Byte 214 (Byte 100 (Byte 192 (Byte 191 (Byte 248 (Byte 132 (Byte 0 (Byte 2 (Byte 203 (Byte 196 (Byte 255 (Byte 255 (Byte 181 (Byte 32 (Byte 105 (Byte 101 (Byte 56 (Byte 0 (Byte 4 (Byte 0 (Byte 145 (Byte 32 (Byte 105 (Byte 39 (Byte 56 (Byte 194 (Byte 252 (Byte 159 (Byte 200 (Byte 192 (Byte 3 (Byte 95 (Byte 214 End)))))))))))))))))))))))))))))))))))))))))))))))))))))))))));

theorem after: !p k n m c. p = 4 * k ==> n <= k ==> m = n + 1 ==> c = 4 * n ==> ~(p = c) ==> m <= k
proof intro; arith qed

theorem late_end: !k n m. n <= k ==> k <= m ==> m < n ==> F
proof intro; arith qed

theorem text_here: !hi h p a b c d i w. aligned p ==> 4096 <= p ==> p + 4 <= hi ==> h p = a ==> h (p + 1) = b ==> h (p + 2) = c ==> h (p + 3) = d ==>
  understood (word a b c d) = i ==> order (word a b c d) = w ==>
  within 4096 hi (fetch h) p = i /\ text_act 4096 hi h one_door p = w
proof
  intro; unfold [within_def, text_act_def, fetch_def]
  have r "4096 <= p /\ p + 4 <= hi" { split >> assumption }; have e1 "aligned p" { assumption }; have e2 "h p = a" { assumption }; have e3 "h (p + 1) = b" { assumption }; have e4 "h (p + 2) = c" { assumption }; have e5 "h (p + 3) = d" { assumption }
  have e6 "understood (word a b c d) = i" { assumption }; have e7 "order (word a b c d) = w" { assumption }
  rewrite [r, e1, cond_true, e2, e3, e4, e5, e6, e7]; split >> simp
qed

theorem pair_4096: understood (word 33 105 37 56) = Strb 1 9 5 /\ order (word 33 105 37 56) = Quiet
proof
  have w "word 33 105 37 56 = 941975841" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4100: understood (word 98 252 159 200) = Undefined /\ order (word 98 252 159 200) = Last 8 T 2 3
proof
  have w "word 98 252 159 200 = 3365928034" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_stlr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4104: understood (word 196 192 191 248) = Undefined /\ order (word 196 192 191 248) = First 8 1 4 6
proof
  have w "word 196 192 191 248 = 4173316292" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_ldapr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4108: understood (word 132 0 2 203) = Sub 4 4 2 /\ order (word 132 0 2 203) = Quiet
proof
  have w "word 132 0 2 203 = 3405906052" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4112: understood (word 196 255 255 181) = Ext (Cbr 1 1 4 18446744073709551608) /\ order (word 196 255 255 181) = Quiet
proof
  have w "word 196 255 255 181 = 3053453252" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4116: understood (word 32 105 103 56) = Ldrb 0 9 7 /\ order (word 32 105 103 56) = Quiet
proof
  have w "word 32 105 103 56 = 946301216" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4120: understood (word 192 3 95 214) = Ret /\ order (word 192 3 95 214) = Quiet
proof
  have w "word 192 3 95 214 = 3596551104" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4124: understood (word 100 192 191 248) = Undefined /\ order (word 100 192 191 248) = First 8 1 4 3
proof
  have w "word 100 192 191 248 = 4173316196" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_ldapr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4128: understood (word 132 0 2 203) = Sub 4 4 2 /\ order (word 132 0 2 203) = Quiet
proof
  have w "word 132 0 2 203 = 3405906052" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4132: understood (word 196 255 255 181) = Ext (Cbr 1 1 4 18446744073709551608) /\ order (word 196 255 255 181) = Quiet
proof
  have w "word 196 255 255 181 = 3053453252" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4136: understood (word 32 105 101 56) = Ldrb 0 9 5 /\ order (word 32 105 101 56) = Quiet
proof
  have w "word 32 105 101 56 = 946170144" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4140: understood (word 0 4 0 145) = Addi 0 0 1 /\ order (word 0 4 0 145) = Quiet
proof
  have w "word 0 4 0 145 = 2432697344" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4144: understood (word 32 105 39 56) = Strb 0 9 7 /\ order (word 32 105 39 56) = Quiet
proof
  have w "word 32 105 39 56 = 942106912" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4148: understood (word 194 252 159 200) = Undefined /\ order (word 194 252 159 200) = Last 8 T 2 6
proof
  have w "word 194 252 159 200 = 3365928130" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_stlr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_4152: understood (word 192 3 95 214) = Ret /\ order (word 192 3 95 214) = Quiet
proof
  have w "word 192 3 95 214 = 3596551104" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem pair_raw: !h. loaded pair_bytes h 4096 ==> (h 4096 = 33) /\ (h 4097 = 105) /\ (h 4098 = 37) /\ (h 4099 = 56) /\ (h 4100 = 98) /\ (h 4101 = 252) /\ (h 4102 = 159) /\ (h 4103 = 200) /\ (h 4104 = 196) /\ (h 4105 = 192) /\ (h 4106 = 191) /\ (h 4107 = 248) /\ (h 4108 = 132) /\ (h 4109 = 0) /\ (h 4110 = 2) /\ (h 4111 = 203) /\ (h 4112 = 196) /\ (h 4113 = 255) /\ (h 4114 = 255) /\ (h 4115 = 181) /\ (h 4116 = 32) /\ (h 4117 = 105) /\ (h 4118 = 103) /\ (h 4119 = 56) /\ (h 4120 = 192) /\ (h 4121 = 3) /\ (h 4122 = 95) /\ (h 4123 = 214) /\ (h 4124 = 100) /\ (h 4125 = 192) /\ (h 4126 = 191) /\ (h 4127 = 248) /\ (h 4128 = 132) /\ (h 4129 = 0) /\ (h 4130 = 2) /\ (h 4131 = 203) /\ (h 4132 = 196) /\ (h 4133 = 255) /\ (h 4134 = 255) /\ (h 4135 = 181) /\ (h 4136 = 32) /\ (h 4137 = 105) /\ (h 4138 = 101) /\ (h 4139 = 56) /\ (h 4140 = 0) /\ (h 4141 = 4) /\ (h 4142 = 0) /\ (h 4143 = 145) /\ (h 4144 = 32) /\ (h 4145 = 105) /\ (h 4146 = 39) /\ (h 4147 = 56) /\ (h 4148 = 194) /\ (h 4149 = 252) /\ (h 4150 = 159) /\ (h 4151 = 200) /\ (h 4152 = 192) /\ (h 4153 = 3) /\ (h 4154 = 95) /\ (h 4155 = 214)
proof intro; unfold_at h1 [pair_bytes_def, loaded_def]; simp_at h1 []; conjs >> assumption qed

theorem pair_same: !h p. loaded pair_bytes h 4096 ==> within 4096 4156 (fetch h) p = pair_code p /\ text_act 4096 4156 h one_door p = pair_act p
proof
  intro; note t pair_raw "h"
  have t2 "(h 4096 = 33) /\ (h 4097 = 105) /\ (h 4098 = 37) /\ (h 4099 = 56) /\ (h 4100 = 98) /\ (h 4101 = 252) /\ (h 4102 = 159) /\ (h 4103 = 200) /\ (h 4104 = 196) /\ (h 4105 = 192) /\ (h 4106 = 191) /\ (h 4107 = 248) /\ (h 4108 = 132) /\ (h 4109 = 0) /\ (h 4110 = 2) /\ (h 4111 = 203) /\ (h 4112 = 196) /\ (h 4113 = 255) /\ (h 4114 = 255) /\ (h 4115 = 181) /\ (h 4116 = 32) /\ (h 4117 = 105) /\ (h 4118 = 103) /\ (h 4119 = 56) /\ (h 4120 = 192) /\ (h 4121 = 3) /\ (h 4122 = 95) /\ (h 4123 = 214) /\ (h 4124 = 100) /\ (h 4125 = 192) /\ (h 4126 = 191) /\ (h 4127 = 248) /\ (h 4128 = 132) /\ (h 4129 = 0) /\ (h 4130 = 2) /\ (h 4131 = 203) /\ (h 4132 = 196) /\ (h 4133 = 255) /\ (h 4134 = 255) /\ (h 4135 = 181) /\ (h 4136 = 32) /\ (h 4137 = 105) /\ (h 4138 = 101) /\ (h 4139 = 56) /\ (h 4140 = 0) /\ (h 4141 = 4) /\ (h 4142 = 0) /\ (h 4143 = 145) /\ (h 4144 = 32) /\ (h 4145 = 105) /\ (h 4146 = 39) /\ (h 4147 = 56) /\ (h 4148 = 194) /\ (h 4149 = 252) /\ (h 4150 = 159) /\ (h 4151 = 200) /\ (h 4152 = 192) /\ (h 4153 = 3) /\ (h 4154 = 95) /\ (h 4155 = 214)" { apply t; assumption }
  cases t2
  by_cases "p = 4096"
  { have e "p = 4096" { assumption }; have c1 "pair_code 4096 = Strb 1 9 5" { simp [pair_code_def] }; have c2 "pair_act 4096 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4096" "33" "105" "37" "56" { unfold [aligned_def]; exists "1024"; arith } { arith } { arith } { assumption } { have s "4096 + 1 = 4097" { arith }; rewrite [s]; assumption } { have s "4096 + 2 = 4098" { arith }; rewrite [s]; assumption } { have s "4096 + 3 = 4099" { arith }; rewrite [s]; assumption } { note w pair_4096; cases w; assumption } { note w pair_4096; cases w; assumption } }
  by_cases "p = 4100"
  { have e "p = 4100" { assumption }; have c1 "pair_code 4100 = Undefined" { simp [pair_code_def] }; have c2 "pair_act 4100 = Last 8 T 2 3" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4100" "98" "252" "159" "200" { unfold [aligned_def]; exists "1025"; arith } { arith } { arith } { assumption } { have s "4100 + 1 = 4101" { arith }; rewrite [s]; assumption } { have s "4100 + 2 = 4102" { arith }; rewrite [s]; assumption } { have s "4100 + 3 = 4103" { arith }; rewrite [s]; assumption } { note w pair_4100; cases w; assumption } { note w pair_4100; cases w; assumption } }
  by_cases "p = 4104"
  { have e "p = 4104" { assumption }; have c1 "pair_code 4104 = Undefined" { simp [pair_code_def] }; have c2 "pair_act 4104 = First 8 1 4 6" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4104" "196" "192" "191" "248" { unfold [aligned_def]; exists "1026"; arith } { arith } { arith } { assumption } { have s "4104 + 1 = 4105" { arith }; rewrite [s]; assumption } { have s "4104 + 2 = 4106" { arith }; rewrite [s]; assumption } { have s "4104 + 3 = 4107" { arith }; rewrite [s]; assumption } { note w pair_4104; cases w; assumption } { note w pair_4104; cases w; assumption } }
  by_cases "p = 4108"
  { have e "p = 4108" { assumption }; have c1 "pair_code 4108 = Sub 4 4 2" { simp [pair_code_def] }; have c2 "pair_act 4108 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4108" "132" "0" "2" "203" { unfold [aligned_def]; exists "1027"; arith } { arith } { arith } { assumption } { have s "4108 + 1 = 4109" { arith }; rewrite [s]; assumption } { have s "4108 + 2 = 4110" { arith }; rewrite [s]; assumption } { have s "4108 + 3 = 4111" { arith }; rewrite [s]; assumption } { note w pair_4108; cases w; assumption } { note w pair_4108; cases w; assumption } }
  by_cases "p = 4112"
  { have e "p = 4112" { assumption }; have c1 "pair_code 4112 = Ext (Cbr 1 1 4 18446744073709551608)" { simp [pair_code_def] }; have c2 "pair_act 4112 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4112" "196" "255" "255" "181" { unfold [aligned_def]; exists "1028"; arith } { arith } { arith } { assumption } { have s "4112 + 1 = 4113" { arith }; rewrite [s]; assumption } { have s "4112 + 2 = 4114" { arith }; rewrite [s]; assumption } { have s "4112 + 3 = 4115" { arith }; rewrite [s]; assumption } { note w pair_4112; cases w; assumption } { note w pair_4112; cases w; assumption } }
  by_cases "p = 4116"
  { have e "p = 4116" { assumption }; have c1 "pair_code 4116 = Ldrb 0 9 7" { simp [pair_code_def] }; have c2 "pair_act 4116 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4116" "32" "105" "103" "56" { unfold [aligned_def]; exists "1029"; arith } { arith } { arith } { assumption } { have s "4116 + 1 = 4117" { arith }; rewrite [s]; assumption } { have s "4116 + 2 = 4118" { arith }; rewrite [s]; assumption } { have s "4116 + 3 = 4119" { arith }; rewrite [s]; assumption } { note w pair_4116; cases w; assumption } { note w pair_4116; cases w; assumption } }
  by_cases "p = 4120"
  { have e "p = 4120" { assumption }; have c1 "pair_code 4120 = Ret" { simp [pair_code_def] }; have c2 "pair_act 4120 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4120" "192" "3" "95" "214" { unfold [aligned_def]; exists "1030"; arith } { arith } { arith } { assumption } { have s "4120 + 1 = 4121" { arith }; rewrite [s]; assumption } { have s "4120 + 2 = 4122" { arith }; rewrite [s]; assumption } { have s "4120 + 3 = 4123" { arith }; rewrite [s]; assumption } { note w pair_4120; cases w; assumption } { note w pair_4120; cases w; assumption } }
  by_cases "p = 4124"
  { have e "p = 4124" { assumption }; have c1 "pair_code 4124 = Undefined" { simp [pair_code_def] }; have c2 "pair_act 4124 = First 8 1 4 3" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4124" "100" "192" "191" "248" { unfold [aligned_def]; exists "1031"; arith } { arith } { arith } { assumption } { have s "4124 + 1 = 4125" { arith }; rewrite [s]; assumption } { have s "4124 + 2 = 4126" { arith }; rewrite [s]; assumption } { have s "4124 + 3 = 4127" { arith }; rewrite [s]; assumption } { note w pair_4124; cases w; assumption } { note w pair_4124; cases w; assumption } }
  by_cases "p = 4128"
  { have e "p = 4128" { assumption }; have c1 "pair_code 4128 = Sub 4 4 2" { simp [pair_code_def] }; have c2 "pair_act 4128 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4128" "132" "0" "2" "203" { unfold [aligned_def]; exists "1032"; arith } { arith } { arith } { assumption } { have s "4128 + 1 = 4129" { arith }; rewrite [s]; assumption } { have s "4128 + 2 = 4130" { arith }; rewrite [s]; assumption } { have s "4128 + 3 = 4131" { arith }; rewrite [s]; assumption } { note w pair_4128; cases w; assumption } { note w pair_4128; cases w; assumption } }
  by_cases "p = 4132"
  { have e "p = 4132" { assumption }; have c1 "pair_code 4132 = Ext (Cbr 1 1 4 18446744073709551608)" { simp [pair_code_def] }; have c2 "pair_act 4132 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4132" "196" "255" "255" "181" { unfold [aligned_def]; exists "1033"; arith } { arith } { arith } { assumption } { have s "4132 + 1 = 4133" { arith }; rewrite [s]; assumption } { have s "4132 + 2 = 4134" { arith }; rewrite [s]; assumption } { have s "4132 + 3 = 4135" { arith }; rewrite [s]; assumption } { note w pair_4132; cases w; assumption } { note w pair_4132; cases w; assumption } }
  by_cases "p = 4136"
  { have e "p = 4136" { assumption }; have c1 "pair_code 4136 = Ldrb 0 9 5" { simp [pair_code_def] }; have c2 "pair_act 4136 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4136" "32" "105" "101" "56" { unfold [aligned_def]; exists "1034"; arith } { arith } { arith } { assumption } { have s "4136 + 1 = 4137" { arith }; rewrite [s]; assumption } { have s "4136 + 2 = 4138" { arith }; rewrite [s]; assumption } { have s "4136 + 3 = 4139" { arith }; rewrite [s]; assumption } { note w pair_4136; cases w; assumption } { note w pair_4136; cases w; assumption } }
  by_cases "p = 4140"
  { have e "p = 4140" { assumption }; have c1 "pair_code 4140 = Addi 0 0 1" { simp [pair_code_def] }; have c2 "pair_act 4140 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4140" "0" "4" "0" "145" { unfold [aligned_def]; exists "1035"; arith } { arith } { arith } { assumption } { have s "4140 + 1 = 4141" { arith }; rewrite [s]; assumption } { have s "4140 + 2 = 4142" { arith }; rewrite [s]; assumption } { have s "4140 + 3 = 4143" { arith }; rewrite [s]; assumption } { note w pair_4140; cases w; assumption } { note w pair_4140; cases w; assumption } }
  by_cases "p = 4144"
  { have e "p = 4144" { assumption }; have c1 "pair_code 4144 = Strb 0 9 7" { simp [pair_code_def] }; have c2 "pair_act 4144 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4144" "32" "105" "39" "56" { unfold [aligned_def]; exists "1036"; arith } { arith } { arith } { assumption } { have s "4144 + 1 = 4145" { arith }; rewrite [s]; assumption } { have s "4144 + 2 = 4146" { arith }; rewrite [s]; assumption } { have s "4144 + 3 = 4147" { arith }; rewrite [s]; assumption } { note w pair_4144; cases w; assumption } { note w pair_4144; cases w; assumption } }
  by_cases "p = 4148"
  { have e "p = 4148" { assumption }; have c1 "pair_code 4148 = Undefined" { simp [pair_code_def] }; have c2 "pair_act 4148 = Last 8 T 2 6" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4148" "194" "252" "159" "200" { unfold [aligned_def]; exists "1037"; arith } { arith } { arith } { assumption } { have s "4148 + 1 = 4149" { arith }; rewrite [s]; assumption } { have s "4148 + 2 = 4150" { arith }; rewrite [s]; assumption } { have s "4148 + 3 = 4151" { arith }; rewrite [s]; assumption } { note w pair_4148; cases w; assumption } { note w pair_4148; cases w; assumption } }
  by_cases "p = 4152"
  { have e "p = 4152" { assumption }; have c1 "pair_code 4152 = Ret" { simp [pair_code_def] }; have c2 "pair_act 4152 = Quiet" { simp [pair_act_def] }
    rewrite [e, c1, c2]; apply text_here "4156" "h" "4152" "192" "3" "95" "214" { unfold [aligned_def]; exists "1038"; arith } { arith } { arith } { assumption } { have s "4152 + 1 = 4153" { arith }; rewrite [s]; assumption } { have s "4152 + 2 = 4154" { arith }; rewrite [s]; assumption } { have s "4152 + 3 = 4155" { arith }; rewrite [s]; assumption } { note w pair_4152; cases w; assumption } { note w pair_4152; cases w; assumption } }
  have n4096 "~(p = 4096)" { assumption }
  have n4100 "~(p = 4100)" { assumption }
  have n4104 "~(p = 4104)" { assumption }
  have n4108 "~(p = 4108)" { assumption }
  have n4112 "~(p = 4112)" { assumption }
  have n4116 "~(p = 4116)" { assumption }
  have n4120 "~(p = 4120)" { assumption }
  have n4124 "~(p = 4124)" { assumption }
  have n4128 "~(p = 4128)" { assumption }
  have n4132 "~(p = 4132)" { assumption }
  have n4136 "~(p = 4136)" { assumption }
  have n4140 "~(p = 4140)" { assumption }
  have n4144 "~(p = 4144)" { assumption }
  have n4148 "~(p = 4148)" { assumption }
  have n4152 "~(p = 4152)" { assumption }
  have c1 "pair_code p = Undefined" { simp [pair_code_def, n4096, n4100, n4104, n4108, n4112, n4116, n4120, n4124, n4128, n4132, n4136, n4140, n4144, n4148, n4152] }
  by_cases "4096 <= p /\ p + 4 <= 4156"
  { have r "4096 <= p /\ p + 4 <= 4156" { split >> assumption }
    have na "~aligned p" { intro; have al "aligned p" { assumption }; unfold_at al [aligned_def]; have pk "p = 4 * k" { assumption }
      have lo "1024 <= k" { arith }; have hi "k <= 1038" { arith }
      have m4096 "1025 <= k" { apply after "p" "k" "1024" "1025" "4096" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4100 "1026 <= k" { apply after "p" "k" "1025" "1026" "4100" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4104 "1027 <= k" { apply after "p" "k" "1026" "1027" "4104" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4108 "1028 <= k" { apply after "p" "k" "1027" "1028" "4108" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4112 "1029 <= k" { apply after "p" "k" "1028" "1029" "4112" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4116 "1030 <= k" { apply after "p" "k" "1029" "1030" "4116" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4120 "1031 <= k" { apply after "p" "k" "1030" "1031" "4120" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4124 "1032 <= k" { apply after "p" "k" "1031" "1032" "4124" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4128 "1033 <= k" { apply after "p" "k" "1032" "1033" "4128" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4132 "1034 <= k" { apply after "p" "k" "1033" "1034" "4132" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4136 "1035 <= k" { apply after "p" "k" "1034" "1035" "4136" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4140 "1036 <= k" { apply after "p" "k" "1035" "1036" "4140" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4144 "1037 <= k" { apply after "p" "k" "1036" "1037" "4144" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4148 "1038 <= k" { apply after "p" "k" "1037" "1038" "4148" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4152 "1039 <= k" { apply after "p" "k" "1038" "1039" "4152" { assumption } { assumption } { simp } { simp } { assumption } }
      clear m4096 m4100 m4104 m4108 m4112 m4116 m4120 m4124 m4128 m4132 m4136 m4140 m4144 m4148; apply late_end "k" "1039" "1038" { assumption } { assumption } { simp } }
    have far "~(p = 65536)" { arith }; have c2 "pair_act p = Quiet" { simp [pair_act_def, far, n4096, n4100, n4104, n4108, n4112, n4116, n4120, n4124, n4128, n4132, n4136, n4140, n4144, n4148, n4152] }
    rewrite [c1, c2]; unfold [within_def, text_act_def, fetch_def]; simp [r, na] }
  { have r "~(4096 <= p /\ p + 4 <= 4156)" { assumption }
    rewrite [c1]; unfold [within_def, text_act_def, one_door_def]; by_cases "p = 65536" { have e "p = 65536" { assumption }; rewrite [e]; split { simp } { simp [pair_act_def] } } { have ne "~(p = 65536)" { assumption }; split { simp [r] } { simp [r, ne, pair_act_def, n4096, n4100, n4104, n4108, n4112, n4116, n4120, n4124, n4128, n4132, n4136, n4140, n4144, n4148, n4152] } } }
qed

theorem pair_text: !h. loaded pair_bytes h 4096 ==> within 4096 4156 (fetch h) = pair_code /\ text_act 4096 4156 h one_door = pair_act
proof
  intro; split >> { ext; have t "within 4096 4156 (fetch h) x = pair_code x /\ text_act 4096 4156 h one_door x = pair_act x" { apply pair_same; assumption }; cases t; assumption }
qed

theorem pair_bytes_run: !a h Y N k. a < 256 ==> loaded pair_bytes h 4096 ==>
  ~(MOD (load 8 h 8200) WORD = 7) ==> ~(MOD (load 8 h 8208) WORD = 7) ==>
  late (within 4096 4156 (fetch h)) (text_act 4096 4156 h one_door) h 2 (pair_start a) no_notes 0 Y N k ==> counter (core (Y 0)) = 65536 ==>
  bank (core (Y 0)) 0 = result a /\ newest N h k 8192 = a /\ newest N h k 8193 = result a
proof
  intro; note t pair_text "h"; have t2 "within 4096 4156 (fetch h) = pair_code /\ text_act 4096 4156 h one_door = pair_act" { apply t; assumption }; cases t2
  have e1 "within 4096 4156 (fetch h) = pair_code" { assumption }; have e2 "text_act 4096 4156 h one_door = pair_act" { assumption }
  have l "late (within 4096 4156 (fetch h)) (text_act 4096 4156 h one_door) h 2 (pair_start a) no_notes 0 Y N k" { assumption }; unfold_at l [e1, e2]
  have c "counter (core (Y 0)) = 65536" { assumption }
  apply pair_runs "a" "h" "Y" "N" "k" >> { assumption | { rewrite [c]; simp [pair_act_def] } }
qed

theorem pair_rest: !p. pair_act p = Rest ==> p = 65536
proof
  intro; unfold_at h1 [pair_act_def]
  by_cases "p = 4100" { simp_at h1 [h2]; absurd }
  by_cases "p = 4104" { simp_at h1 [h3]; absurd }
  by_cases "p = 4124" { simp_at h1 [h4]; absurd }
  by_cases "p = 4148" { simp_at h1 [h5]; absurd }
  by_cases "p = 65536" { assumption }
  simp_at h1 [h2, h3, h4, h5, h6]; absurd
qed

theorem pair_bytes_end: !a h. a < 256 ==> loaded pair_bytes h 4096 ==>
  ?Y N k. late (within 4096 4156 (fetch h)) (text_act 4096 4156 h one_door) h 2 (pair_start a) no_notes 0 Y N k /\ counter (core (Y 0)) = 65536
proof
  intro; have t2 "within 4096 4156 (fetch h) = pair_code /\ text_act 4096 4156 h one_door = pair_act" { apply pair_text; assumption }; cases t2
  have e1 "within 4096 4156 (fetch h) = pair_code" { assumption }; have e2 "text_act 4096 4156 h one_door = pair_act" { assumption }
  have e "?Y N k. late pair_code pair_act h 2 (pair_start a) no_notes 0 Y N k /\ pair_act (counter (core (Y 0))) = Rest" { apply pair_ends; assumption }
  cases e; exists "Y"; exists "N"; exists "k"; rewrite [e1, e2]; split { assumption } { apply pair_rest; assumption }
qed
