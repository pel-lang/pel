define loop_bytes = Byte 33 (Byte 105 (Byte 37 (Byte 56 (Byte 66 (Byte 4 (Byte 0 (Byte 145 (Byte 98 (Byte 252 (Byte 159 (Byte 200 (Byte 196 (Byte 192 (Byte 191 (Byte 248 (Byte 132 (Byte 0 (Byte 2 (Byte 203 (Byte 196 (Byte 255 (Byte 255 (Byte 181 (Byte 32 (Byte 105 (Byte 103 (Byte 56 (Byte 32 (Byte 105 (Byte 37 (Byte 56 (Byte 68 (Byte 1 (Byte 2 (Byte 203 (Byte 4 (Byte 255 (Byte 255 (Byte 181 (Byte 192 (Byte 3 (Byte 95 (Byte 214 (Byte 100 (Byte 192 (Byte 191 (Byte 248 (Byte 132 (Byte 0 (Byte 2 (Byte 203 (Byte 196 (Byte 255 (Byte 255 (Byte 181 (Byte 32 (Byte 105 (Byte 101 (Byte 56 (Byte 0 (Byte 4 (Byte 0 (Byte 145 (Byte 32 (Byte 105 (Byte 39 (Byte 56 (Byte 194 (Byte 252 (Byte 159 (Byte 200 (Byte 192 (Byte 3 (Byte 95 (Byte 214 End)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));

theorem loop_4096: understood (word 33 105 37 56) = Strb 1 9 5 /\ order (word 33 105 37 56) = Quiet
proof
  have w "word 33 105 37 56 = 941975841" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4100: understood (word 66 4 0 145) = Addi 2 2 1 /\ order (word 66 4 0 145) = Quiet
proof
  have w "word 66 4 0 145 = 2432697410" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4104: understood (word 98 252 159 200) = Undefined /\ order (word 98 252 159 200) = Last 8 T 2 3
proof
  have w "word 98 252 159 200 = 3365928034" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_stlr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4108: understood (word 196 192 191 248) = Undefined /\ order (word 196 192 191 248) = First 8 1 4 6
proof
  have w "word 196 192 191 248 = 4173316292" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_ldapr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4112: understood (word 132 0 2 203) = Sub 4 4 2 /\ order (word 132 0 2 203) = Quiet
proof
  have w "word 132 0 2 203 = 3405906052" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4116: understood (word 196 255 255 181) = Ext (Cbr 1 1 4 18446744073709551608) /\ order (word 196 255 255 181) = Quiet
proof
  have w "word 196 255 255 181 = 3053453252" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4120: understood (word 32 105 103 56) = Ldrb 0 9 7 /\ order (word 32 105 103 56) = Quiet
proof
  have w "word 32 105 103 56 = 946301216" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4124: understood (word 32 105 37 56) = Strb 0 9 5 /\ order (word 32 105 37 56) = Quiet
proof
  have w "word 32 105 37 56 = 941975840" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4128: understood (word 68 1 2 203) = Sub 4 10 2 /\ order (word 68 1 2 203) = Quiet
proof
  have w "word 68 1 2 203 = 3405906244" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4132: understood (word 4 255 255 181) = Ext (Cbr 1 1 4 18446744073709551584) /\ order (word 4 255 255 181) = Quiet
proof
  have w "word 4 255 255 181 = 3053453060" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4136: understood (word 192 3 95 214) = Ret /\ order (word 192 3 95 214) = Quiet
proof
  have w "word 192 3 95 214 = 3596551104" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4140: understood (word 100 192 191 248) = Undefined /\ order (word 100 192 191 248) = First 8 1 4 3
proof
  have w "word 100 192 191 248 = 4173316196" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_ldapr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4144: understood (word 132 0 2 203) = Sub 4 4 2 /\ order (word 132 0 2 203) = Quiet
proof
  have w "word 132 0 2 203 = 3405906052" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4148: understood (word 196 255 255 181) = Ext (Cbr 1 1 4 18446744073709551608) /\ order (word 196 255 255 181) = Quiet
proof
  have w "word 196 255 255 181 = 3053453252" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4152: understood (word 32 105 101 56) = Ldrb 0 9 5 /\ order (word 32 105 101 56) = Quiet
proof
  have w "word 32 105 101 56 = 946170144" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4156: understood (word 0 4 0 145) = Addi 0 0 1 /\ order (word 0 4 0 145) = Quiet
proof
  have w "word 0 4 0 145 = 2432697344" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4160: understood (word 32 105 39 56) = Strb 0 9 7 /\ order (word 32 105 39 56) = Quiet
proof
  have w "word 32 105 39 56 = 942106912" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4164: understood (word 194 252 159 200) = Undefined /\ order (word 194 252 159 200) = Last 8 T 2 6
proof
  have w "word 194 252 159 200 = 3365928130" { unfold [word_def]; arith }; rewrite [w]; split { apply understood_none; apply stops_stlr; arith } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_4168: understood (word 192 3 95 214) = Ret /\ order (word 192 3 95 214) = Quiet
proof
  have w "word 192 3 95 214 = 3596551104" { unfold [word_def]; arith }; rewrite [w]; split { simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def] } { unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }
qed

theorem loop_raw: !h. loaded loop_bytes h 4096 ==> (h 4096 = 33) /\ (h 4097 = 105) /\ (h 4098 = 37) /\ (h 4099 = 56) /\ (h 4100 = 66) /\ (h 4101 = 4) /\ (h 4102 = 0) /\ (h 4103 = 145) /\ (h 4104 = 98) /\ (h 4105 = 252) /\ (h 4106 = 159) /\ (h 4107 = 200) /\ (h 4108 = 196) /\ (h 4109 = 192) /\ (h 4110 = 191) /\ (h 4111 = 248) /\ (h 4112 = 132) /\ (h 4113 = 0) /\ (h 4114 = 2) /\ (h 4115 = 203) /\ (h 4116 = 196) /\ (h 4117 = 255) /\ (h 4118 = 255) /\ (h 4119 = 181) /\ (h 4120 = 32) /\ (h 4121 = 105) /\ (h 4122 = 103) /\ (h 4123 = 56) /\ (h 4124 = 32) /\ (h 4125 = 105) /\ (h 4126 = 37) /\ (h 4127 = 56) /\ (h 4128 = 68) /\ (h 4129 = 1) /\ (h 4130 = 2) /\ (h 4131 = 203) /\ (h 4132 = 4) /\ (h 4133 = 255) /\ (h 4134 = 255) /\ (h 4135 = 181) /\ (h 4136 = 192) /\ (h 4137 = 3) /\ (h 4138 = 95) /\ (h 4139 = 214) /\ (h 4140 = 100) /\ (h 4141 = 192) /\ (h 4142 = 191) /\ (h 4143 = 248) /\ (h 4144 = 132) /\ (h 4145 = 0) /\ (h 4146 = 2) /\ (h 4147 = 203) /\ (h 4148 = 196) /\ (h 4149 = 255) /\ (h 4150 = 255) /\ (h 4151 = 181) /\ (h 4152 = 32) /\ (h 4153 = 105) /\ (h 4154 = 101) /\ (h 4155 = 56) /\ (h 4156 = 0) /\ (h 4157 = 4) /\ (h 4158 = 0) /\ (h 4159 = 145) /\ (h 4160 = 32) /\ (h 4161 = 105) /\ (h 4162 = 39) /\ (h 4163 = 56) /\ (h 4164 = 194) /\ (h 4165 = 252) /\ (h 4166 = 159) /\ (h 4167 = 200) /\ (h 4168 = 192) /\ (h 4169 = 3) /\ (h 4170 = 95) /\ (h 4171 = 214)
proof intro; unfold_at h1 [loop_bytes_def, loaded_def]; simp_at h1 []; conjs >> assumption qed

theorem loop_same: !h p. loaded loop_bytes h 4096 ==> within 4096 4172 (fetch h) p = loop_code p /\ text_act 4096 4172 h one_door p = loop_act p
proof
  intro; note t loop_raw "h"
  have t2 "(h 4096 = 33) /\ (h 4097 = 105) /\ (h 4098 = 37) /\ (h 4099 = 56) /\ (h 4100 = 66) /\ (h 4101 = 4) /\ (h 4102 = 0) /\ (h 4103 = 145) /\ (h 4104 = 98) /\ (h 4105 = 252) /\ (h 4106 = 159) /\ (h 4107 = 200) /\ (h 4108 = 196) /\ (h 4109 = 192) /\ (h 4110 = 191) /\ (h 4111 = 248) /\ (h 4112 = 132) /\ (h 4113 = 0) /\ (h 4114 = 2) /\ (h 4115 = 203) /\ (h 4116 = 196) /\ (h 4117 = 255) /\ (h 4118 = 255) /\ (h 4119 = 181) /\ (h 4120 = 32) /\ (h 4121 = 105) /\ (h 4122 = 103) /\ (h 4123 = 56) /\ (h 4124 = 32) /\ (h 4125 = 105) /\ (h 4126 = 37) /\ (h 4127 = 56) /\ (h 4128 = 68) /\ (h 4129 = 1) /\ (h 4130 = 2) /\ (h 4131 = 203) /\ (h 4132 = 4) /\ (h 4133 = 255) /\ (h 4134 = 255) /\ (h 4135 = 181) /\ (h 4136 = 192) /\ (h 4137 = 3) /\ (h 4138 = 95) /\ (h 4139 = 214) /\ (h 4140 = 100) /\ (h 4141 = 192) /\ (h 4142 = 191) /\ (h 4143 = 248) /\ (h 4144 = 132) /\ (h 4145 = 0) /\ (h 4146 = 2) /\ (h 4147 = 203) /\ (h 4148 = 196) /\ (h 4149 = 255) /\ (h 4150 = 255) /\ (h 4151 = 181) /\ (h 4152 = 32) /\ (h 4153 = 105) /\ (h 4154 = 101) /\ (h 4155 = 56) /\ (h 4156 = 0) /\ (h 4157 = 4) /\ (h 4158 = 0) /\ (h 4159 = 145) /\ (h 4160 = 32) /\ (h 4161 = 105) /\ (h 4162 = 39) /\ (h 4163 = 56) /\ (h 4164 = 194) /\ (h 4165 = 252) /\ (h 4166 = 159) /\ (h 4167 = 200) /\ (h 4168 = 192) /\ (h 4169 = 3) /\ (h 4170 = 95) /\ (h 4171 = 214)" { apply t; assumption }
  cases t2
  by_cases "p = 4096"
  { have e "p = 4096" { assumption }; have c1 "loop_code 4096 = Strb 1 9 5" { simp [loop_code_def] }; have c2 "loop_act 4096 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4096" "33" "105" "37" "56" { unfold [aligned_def]; exists "1024"; arith } { arith } { arith } { assumption } { have s "4096 + 1 = 4097" { arith }; rewrite [s]; assumption } { have s "4096 + 2 = 4098" { arith }; rewrite [s]; assumption } { have s "4096 + 3 = 4099" { arith }; rewrite [s]; assumption } { note w loop_4096; cases w; assumption } { note w loop_4096; cases w; assumption } }
  by_cases "p = 4100"
  { have e "p = 4100" { assumption }; have c1 "loop_code 4100 = Addi 2 2 1" { simp [loop_code_def] }; have c2 "loop_act 4100 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4100" "66" "4" "0" "145" { unfold [aligned_def]; exists "1025"; arith } { arith } { arith } { assumption } { have s "4100 + 1 = 4101" { arith }; rewrite [s]; assumption } { have s "4100 + 2 = 4102" { arith }; rewrite [s]; assumption } { have s "4100 + 3 = 4103" { arith }; rewrite [s]; assumption } { note w loop_4100; cases w; assumption } { note w loop_4100; cases w; assumption } }
  by_cases "p = 4104"
  { have e "p = 4104" { assumption }; have c1 "loop_code 4104 = Undefined" { simp [loop_code_def] }; have c2 "loop_act 4104 = Last 8 T 2 3" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4104" "98" "252" "159" "200" { unfold [aligned_def]; exists "1026"; arith } { arith } { arith } { assumption } { have s "4104 + 1 = 4105" { arith }; rewrite [s]; assumption } { have s "4104 + 2 = 4106" { arith }; rewrite [s]; assumption } { have s "4104 + 3 = 4107" { arith }; rewrite [s]; assumption } { note w loop_4104; cases w; assumption } { note w loop_4104; cases w; assumption } }
  by_cases "p = 4108"
  { have e "p = 4108" { assumption }; have c1 "loop_code 4108 = Undefined" { simp [loop_code_def] }; have c2 "loop_act 4108 = First 8 1 4 6" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4108" "196" "192" "191" "248" { unfold [aligned_def]; exists "1027"; arith } { arith } { arith } { assumption } { have s "4108 + 1 = 4109" { arith }; rewrite [s]; assumption } { have s "4108 + 2 = 4110" { arith }; rewrite [s]; assumption } { have s "4108 + 3 = 4111" { arith }; rewrite [s]; assumption } { note w loop_4108; cases w; assumption } { note w loop_4108; cases w; assumption } }
  by_cases "p = 4112"
  { have e "p = 4112" { assumption }; have c1 "loop_code 4112 = Sub 4 4 2" { simp [loop_code_def] }; have c2 "loop_act 4112 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4112" "132" "0" "2" "203" { unfold [aligned_def]; exists "1028"; arith } { arith } { arith } { assumption } { have s "4112 + 1 = 4113" { arith }; rewrite [s]; assumption } { have s "4112 + 2 = 4114" { arith }; rewrite [s]; assumption } { have s "4112 + 3 = 4115" { arith }; rewrite [s]; assumption } { note w loop_4112; cases w; assumption } { note w loop_4112; cases w; assumption } }
  by_cases "p = 4116"
  { have e "p = 4116" { assumption }; have c1 "loop_code 4116 = Ext (Cbr 1 1 4 18446744073709551608)" { simp [loop_code_def] }; have c2 "loop_act 4116 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4116" "196" "255" "255" "181" { unfold [aligned_def]; exists "1029"; arith } { arith } { arith } { assumption } { have s "4116 + 1 = 4117" { arith }; rewrite [s]; assumption } { have s "4116 + 2 = 4118" { arith }; rewrite [s]; assumption } { have s "4116 + 3 = 4119" { arith }; rewrite [s]; assumption } { note w loop_4116; cases w; assumption } { note w loop_4116; cases w; assumption } }
  by_cases "p = 4120"
  { have e "p = 4120" { assumption }; have c1 "loop_code 4120 = Ldrb 0 9 7" { simp [loop_code_def] }; have c2 "loop_act 4120 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4120" "32" "105" "103" "56" { unfold [aligned_def]; exists "1030"; arith } { arith } { arith } { assumption } { have s "4120 + 1 = 4121" { arith }; rewrite [s]; assumption } { have s "4120 + 2 = 4122" { arith }; rewrite [s]; assumption } { have s "4120 + 3 = 4123" { arith }; rewrite [s]; assumption } { note w loop_4120; cases w; assumption } { note w loop_4120; cases w; assumption } }
  by_cases "p = 4124"
  { have e "p = 4124" { assumption }; have c1 "loop_code 4124 = Strb 0 9 5" { simp [loop_code_def] }; have c2 "loop_act 4124 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4124" "32" "105" "37" "56" { unfold [aligned_def]; exists "1031"; arith } { arith } { arith } { assumption } { have s "4124 + 1 = 4125" { arith }; rewrite [s]; assumption } { have s "4124 + 2 = 4126" { arith }; rewrite [s]; assumption } { have s "4124 + 3 = 4127" { arith }; rewrite [s]; assumption } { note w loop_4124; cases w; assumption } { note w loop_4124; cases w; assumption } }
  by_cases "p = 4128"
  { have e "p = 4128" { assumption }; have c1 "loop_code 4128 = Sub 4 10 2" { simp [loop_code_def] }; have c2 "loop_act 4128 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4128" "68" "1" "2" "203" { unfold [aligned_def]; exists "1032"; arith } { arith } { arith } { assumption } { have s "4128 + 1 = 4129" { arith }; rewrite [s]; assumption } { have s "4128 + 2 = 4130" { arith }; rewrite [s]; assumption } { have s "4128 + 3 = 4131" { arith }; rewrite [s]; assumption } { note w loop_4128; cases w; assumption } { note w loop_4128; cases w; assumption } }
  by_cases "p = 4132"
  { have e "p = 4132" { assumption }; have c1 "loop_code 4132 = Ext (Cbr 1 1 4 18446744073709551584)" { simp [loop_code_def] }; have c2 "loop_act 4132 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4132" "4" "255" "255" "181" { unfold [aligned_def]; exists "1033"; arith } { arith } { arith } { assumption } { have s "4132 + 1 = 4133" { arith }; rewrite [s]; assumption } { have s "4132 + 2 = 4134" { arith }; rewrite [s]; assumption } { have s "4132 + 3 = 4135" { arith }; rewrite [s]; assumption } { note w loop_4132; cases w; assumption } { note w loop_4132; cases w; assumption } }
  by_cases "p = 4136"
  { have e "p = 4136" { assumption }; have c1 "loop_code 4136 = Ret" { simp [loop_code_def] }; have c2 "loop_act 4136 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4136" "192" "3" "95" "214" { unfold [aligned_def]; exists "1034"; arith } { arith } { arith } { assumption } { have s "4136 + 1 = 4137" { arith }; rewrite [s]; assumption } { have s "4136 + 2 = 4138" { arith }; rewrite [s]; assumption } { have s "4136 + 3 = 4139" { arith }; rewrite [s]; assumption } { note w loop_4136; cases w; assumption } { note w loop_4136; cases w; assumption } }
  by_cases "p = 4140"
  { have e "p = 4140" { assumption }; have c1 "loop_code 4140 = Undefined" { simp [loop_code_def] }; have c2 "loop_act 4140 = First 8 1 4 3" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4140" "100" "192" "191" "248" { unfold [aligned_def]; exists "1035"; arith } { arith } { arith } { assumption } { have s "4140 + 1 = 4141" { arith }; rewrite [s]; assumption } { have s "4140 + 2 = 4142" { arith }; rewrite [s]; assumption } { have s "4140 + 3 = 4143" { arith }; rewrite [s]; assumption } { note w loop_4140; cases w; assumption } { note w loop_4140; cases w; assumption } }
  by_cases "p = 4144"
  { have e "p = 4144" { assumption }; have c1 "loop_code 4144 = Sub 4 4 2" { simp [loop_code_def] }; have c2 "loop_act 4144 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4144" "132" "0" "2" "203" { unfold [aligned_def]; exists "1036"; arith } { arith } { arith } { assumption } { have s "4144 + 1 = 4145" { arith }; rewrite [s]; assumption } { have s "4144 + 2 = 4146" { arith }; rewrite [s]; assumption } { have s "4144 + 3 = 4147" { arith }; rewrite [s]; assumption } { note w loop_4144; cases w; assumption } { note w loop_4144; cases w; assumption } }
  by_cases "p = 4148"
  { have e "p = 4148" { assumption }; have c1 "loop_code 4148 = Ext (Cbr 1 1 4 18446744073709551608)" { simp [loop_code_def] }; have c2 "loop_act 4148 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4148" "196" "255" "255" "181" { unfold [aligned_def]; exists "1037"; arith } { arith } { arith } { assumption } { have s "4148 + 1 = 4149" { arith }; rewrite [s]; assumption } { have s "4148 + 2 = 4150" { arith }; rewrite [s]; assumption } { have s "4148 + 3 = 4151" { arith }; rewrite [s]; assumption } { note w loop_4148; cases w; assumption } { note w loop_4148; cases w; assumption } }
  by_cases "p = 4152"
  { have e "p = 4152" { assumption }; have c1 "loop_code 4152 = Ldrb 0 9 5" { simp [loop_code_def] }; have c2 "loop_act 4152 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4152" "32" "105" "101" "56" { unfold [aligned_def]; exists "1038"; arith } { arith } { arith } { assumption } { have s "4152 + 1 = 4153" { arith }; rewrite [s]; assumption } { have s "4152 + 2 = 4154" { arith }; rewrite [s]; assumption } { have s "4152 + 3 = 4155" { arith }; rewrite [s]; assumption } { note w loop_4152; cases w; assumption } { note w loop_4152; cases w; assumption } }
  by_cases "p = 4156"
  { have e "p = 4156" { assumption }; have c1 "loop_code 4156 = Addi 0 0 1" { simp [loop_code_def] }; have c2 "loop_act 4156 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4156" "0" "4" "0" "145" { unfold [aligned_def]; exists "1039"; arith } { arith } { arith } { assumption } { have s "4156 + 1 = 4157" { arith }; rewrite [s]; assumption } { have s "4156 + 2 = 4158" { arith }; rewrite [s]; assumption } { have s "4156 + 3 = 4159" { arith }; rewrite [s]; assumption } { note w loop_4156; cases w; assumption } { note w loop_4156; cases w; assumption } }
  by_cases "p = 4160"
  { have e "p = 4160" { assumption }; have c1 "loop_code 4160 = Strb 0 9 7" { simp [loop_code_def] }; have c2 "loop_act 4160 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4160" "32" "105" "39" "56" { unfold [aligned_def]; exists "1040"; arith } { arith } { arith } { assumption } { have s "4160 + 1 = 4161" { arith }; rewrite [s]; assumption } { have s "4160 + 2 = 4162" { arith }; rewrite [s]; assumption } { have s "4160 + 3 = 4163" { arith }; rewrite [s]; assumption } { note w loop_4160; cases w; assumption } { note w loop_4160; cases w; assumption } }
  by_cases "p = 4164"
  { have e "p = 4164" { assumption }; have c1 "loop_code 4164 = Undefined" { simp [loop_code_def] }; have c2 "loop_act 4164 = Last 8 T 2 6" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4164" "194" "252" "159" "200" { unfold [aligned_def]; exists "1041"; arith } { arith } { arith } { assumption } { have s "4164 + 1 = 4165" { arith }; rewrite [s]; assumption } { have s "4164 + 2 = 4166" { arith }; rewrite [s]; assumption } { have s "4164 + 3 = 4167" { arith }; rewrite [s]; assumption } { note w loop_4164; cases w; assumption } { note w loop_4164; cases w; assumption } }
  by_cases "p = 4168"
  { have e "p = 4168" { assumption }; have c1 "loop_code 4168 = Ret" { simp [loop_code_def] }; have c2 "loop_act 4168 = Quiet" { simp [loop_act_def] }
    rewrite [e, c1, c2]; apply text_here "4172" "h" "4168" "192" "3" "95" "214" { unfold [aligned_def]; exists "1042"; arith } { arith } { arith } { assumption } { have s "4168 + 1 = 4169" { arith }; rewrite [s]; assumption } { have s "4168 + 2 = 4170" { arith }; rewrite [s]; assumption } { have s "4168 + 3 = 4171" { arith }; rewrite [s]; assumption } { note w loop_4168; cases w; assumption } { note w loop_4168; cases w; assumption } }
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
  have n4156 "~(p = 4156)" { assumption }
  have n4160 "~(p = 4160)" { assumption }
  have n4164 "~(p = 4164)" { assumption }
  have n4168 "~(p = 4168)" { assumption }
  have c1 "loop_code p = Undefined" { simp [loop_code_def, n4096, n4100, n4104, n4108, n4112, n4116, n4120, n4124, n4128, n4132, n4136, n4140, n4144, n4148, n4152, n4156, n4160, n4164, n4168] }
  by_cases "4096 <= p /\ p + 4 <= 4172"
  { have r "4096 <= p /\ p + 4 <= 4172" { split >> assumption }
    have na "~aligned p" { intro; have al "aligned p" { assumption }; unfold_at al [aligned_def]; have pk "p = 4 * k" { assumption }
      have lo "1024 <= k" { arith }; have hi "k <= 1042" { arith }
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
      have m4156 "1040 <= k" { apply after "p" "k" "1039" "1040" "4156" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4160 "1041 <= k" { apply after "p" "k" "1040" "1041" "4160" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4164 "1042 <= k" { apply after "p" "k" "1041" "1042" "4164" { assumption } { assumption } { simp } { simp } { assumption } }
      have m4168 "1043 <= k" { apply after "p" "k" "1042" "1043" "4168" { assumption } { assumption } { simp } { simp } { assumption } }
      clear m4096 m4100 m4104 m4108 m4112 m4116 m4120 m4124 m4128 m4132 m4136 m4140 m4144 m4148 m4152 m4156 m4160 m4164; apply late_end "k" "1043" "1042" { assumption } { assumption } { simp } }
    have far "~(p = 65536)" { arith }; have c2 "loop_act p = Quiet" { simp [loop_act_def, far, n4096, n4100, n4104, n4108, n4112, n4116, n4120, n4124, n4128, n4132, n4136, n4140, n4144, n4148, n4152, n4156, n4160, n4164, n4168] }
    rewrite [c1, c2]; unfold [within_def, text_act_def, fetch_def]; simp [r, na] }
  { have r "~(4096 <= p /\ p + 4 <= 4172)" { assumption }
    rewrite [c1]; unfold [within_def, text_act_def, one_door_def]; by_cases "p = 65536" { have e "p = 65536" { assumption }; rewrite [e]; split { simp } { simp [loop_act_def] } } { have ne "~(p = 65536)" { assumption }; split { simp [r] } { simp [r, ne, loop_act_def, n4096, n4100, n4104, n4108, n4112, n4116, n4120, n4124, n4128, n4132, n4136, n4140, n4144, n4148, n4152, n4156, n4160, n4164, n4168] } } }
qed

theorem loop_text: !h. loaded loop_bytes h 4096 ==> within 4096 4172 (fetch h) = loop_code /\ text_act 4096 4172 h one_door = loop_act
proof
  intro; split >> { ext; have t "within 4096 4172 (fetch h) x = loop_code x /\ text_act 4096 4172 h one_door x = loop_act x" { apply loop_same; assumption }; cases t; assumption }
qed

theorem loop_bytes_run: !a n h Y N k. a < 256 ==> 0 < n ==> n < WORD ==> loaded loop_bytes h 4096 ==> words_new n h ==>
  late (within 4096 4172 (fetch h)) (text_act 4096 4172 h one_door) h (n + 1) (loop_start a n) no_notes 0 Y N k ==> counter (core (Y 0)) = 65536 ==>
  bank (core (Y 0)) 0 = MOD (a + n) 256 /\ newest N h k 8192 = MOD (a + n) 256
proof
  intro; have t2 "within 4096 4172 (fetch h) = loop_code /\ text_act 4096 4172 h one_door = loop_act" { apply loop_text; assumption }; cases t2
  have e1 "within 4096 4172 (fetch h) = loop_code" { assumption }; have e2 "text_act 4096 4172 h one_door = loop_act" { assumption }
  have l "late (within 4096 4172 (fetch h)) (text_act 4096 4172 h one_door) h (n + 1) (loop_start a n) no_notes 0 Y N k" { assumption }; unfold_at l [e1, e2]
  apply loop_runs "a" "n" "h" "Y" "N" "k" >> assumption
qed

theorem loop_bytes_end: !a n h. 0 < n ==> n < WORD ==> loaded loop_bytes h 4096 ==>
  ?Y N k. late (within 4096 4172 (fetch h)) (text_act 4096 4172 h one_door) h (n + 1) (loop_start a n) no_notes 0 Y N k /\ counter (core (Y 0)) = 65536
proof
  intro; have t2 "within 4096 4172 (fetch h) = loop_code /\ text_act 4096 4172 h one_door = loop_act" { apply loop_text; assumption }; cases t2
  have e1 "within 4096 4172 (fetch h) = loop_code" { assumption }; have e2 "text_act 4096 4172 h one_door = loop_act" { assumption }
  rewrite [e1, e2]; apply loop_ends >> assumption
qed
