theorem if_tn: !b (x:num) y. b ==> (if b then x else y) = x
proof intro; have e "b = T" { simp }; rewrite [e]; simp qed

theorem if_fn: !b (x:num) y. ~b ==> (if b then x else y) = y
proof intro; have e "b = F" { simp }; rewrite [e]; simp qed

theorem deca_ldstu_0_0: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (956301312 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 956301312 + 1024 * imm + 32 * n + t" { exists "956301312 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 956301312 + 1024 * imm + 32 * n + t" { assumption }
  have back "956301312 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 956301312 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 456 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29884416 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 933888 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 228 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 57 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 114 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (456 + immh) 256 = 1 /\ MOD (456 + immh) 256 = 200 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (456 + immh) 512 = 0 /\ MOD (456 + immh) 512 = 456 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (456 + immh) 1024 = 0 /\ MOD (456 + immh) 1024 = 456 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 956301312 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29884416 + 32 * imml + 65536 * immh + n) 32 = 933888 + imml + 2048 * immh /\ MOD (29884416 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (933888 + imml + 2048 * immh) 4096 = 228 /\ MOD (933888 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_0_1: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (960495616 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 960495616 + 1024 * imm + 32 * n + t" { exists "960495616 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 960495616 + 1024 * imm + 32 * n + t" { assumption }
  have back "960495616 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 960495616 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 458 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 30015488 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 937984 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 229 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 57 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 114 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (458 + immh) 256 = 1 /\ MOD (458 + immh) 256 = 202 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (458 + immh) 512 = 0 /\ MOD (458 + immh) 512 = 458 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (458 + immh) 1024 = 0 /\ MOD (458 + immh) 1024 = 458 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 960495616 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (30015488 + 32 * imml + 65536 * immh + n) 32 = 937984 + imml + 2048 * immh /\ MOD (30015488 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (937984 + imml + 2048 * immh) 4096 = 229 /\ MOD (937984 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_0_2: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (964689920 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 964689920 + 1024 * imm + 32 * n + t" { exists "964689920 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 964689920 + 1024 * imm + 32 * n + t" { assumption }
  have back "964689920 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 964689920 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 460 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 30146560 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 942080 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 230 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 57 /\ MOD (w) 16777216 = 8388608 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 25165824 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 115 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (460 + immh) 256 = 1 /\ MOD (460 + immh) 256 = 204 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (460 + immh) 512 = 0 /\ MOD (460 + immh) 512 = 460 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (460 + immh) 1024 = 0 /\ MOD (460 + immh) 1024 = 460 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 25165824 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 964689920 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (30146560 + 32 * imml + 65536 * immh + n) 32 = 942080 + imml + 2048 * immh /\ MOD (30146560 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (942080 + imml + 2048 * immh) 4096 = 230 /\ MOD (942080 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_0_3: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (968884224 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 968884224 + 1024 * imm + 32 * n + t" { exists "968884224 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 968884224 + 1024 * imm + 32 * n + t" { assumption }
  have back "968884224 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 968884224 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 462 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 30277632 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 946176 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 231 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 57 /\ MOD (w) 16777216 = 12582912 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 29360128 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 115 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (462 + immh) 256 = 1 /\ MOD (462 + immh) 256 = 206 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (462 + immh) 512 = 0 /\ MOD (462 + immh) 512 = 462 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (462 + immh) 1024 = 0 /\ MOD (462 + immh) 1024 = 462 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 29360128 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 968884224 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (30277632 + 32 * imml + 65536 * immh + n) 32 = 946176 + imml + 2048 * immh /\ MOD (30277632 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (946176 + imml + 2048 * immh) 4096 = 231 /\ MOD (946176 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_1_0: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (2030043136 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 2030043136 + 1024 * imm + 32 * n + t" { exists "2030043136 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 2030043136 + 1024 * imm + 32 * n + t" { assumption }
  have back "2030043136 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 2030043136 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 968 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63438848 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1982464 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 484 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 121 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 242 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (968 + immh) 256 = 3 /\ MOD (968 + immh) 256 = 200 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (968 + immh) 512 = 1 /\ MOD (968 + immh) 512 = 456 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (968 + immh) 1024 = 0 /\ MOD (968 + immh) 1024 = 968 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 956301312 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63438848 + 32 * imml + 65536 * immh + n) 32 = 1982464 + imml + 2048 * immh /\ MOD (63438848 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (1982464 + imml + 2048 * immh) 4096 = 484 /\ MOD (1982464 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_1_1: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (2034237440 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 2034237440 + 1024 * imm + 32 * n + t" { exists "2034237440 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 2034237440 + 1024 * imm + 32 * n + t" { assumption }
  have back "2034237440 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 2034237440 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 970 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63569920 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1986560 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 485 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 121 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 242 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (970 + immh) 256 = 3 /\ MOD (970 + immh) 256 = 202 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (970 + immh) 512 = 1 /\ MOD (970 + immh) 512 = 458 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (970 + immh) 1024 = 0 /\ MOD (970 + immh) 1024 = 970 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 960495616 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63569920 + 32 * imml + 65536 * immh + n) 32 = 1986560 + imml + 2048 * immh /\ MOD (63569920 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (1986560 + imml + 2048 * immh) 4096 = 485 /\ MOD (1986560 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_1_2: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (2038431744 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 2038431744 + 1024 * imm + 32 * n + t" { exists "2038431744 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 2038431744 + 1024 * imm + 32 * n + t" { assumption }
  have back "2038431744 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 2038431744 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 972 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63700992 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1990656 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 486 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 121 /\ MOD (w) 16777216 = 8388608 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 25165824 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 243 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (972 + immh) 256 = 3 /\ MOD (972 + immh) 256 = 204 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (972 + immh) 512 = 1 /\ MOD (972 + immh) 512 = 460 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (972 + immh) 1024 = 0 /\ MOD (972 + immh) 1024 = 972 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 25165824 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 964689920 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63700992 + 32 * imml + 65536 * immh + n) 32 = 1990656 + imml + 2048 * immh /\ MOD (63700992 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (1990656 + imml + 2048 * immh) 4096 = 486 /\ MOD (1990656 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_1_3: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (2042626048 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 2042626048 + 1024 * imm + 32 * n + t" { exists "2042626048 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 2042626048 + 1024 * imm + 32 * n + t" { assumption }
  have back "2042626048 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 2042626048 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 974 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63832064 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1994752 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 487 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 121 /\ MOD (w) 16777216 = 12582912 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 29360128 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 243 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (974 + immh) 256 = 3 /\ MOD (974 + immh) 256 = 206 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (974 + immh) 512 = 1 /\ MOD (974 + immh) 512 = 462 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (974 + immh) 1024 = 0 /\ MOD (974 + immh) 1024 = 974 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 29360128 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 968884224 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63832064 + 32 * imml + 65536 * immh + n) 32 = 1994752 + imml + 2048 * immh /\ MOD (63832064 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (1994752 + imml + 2048 * immh) 4096 = 487 /\ MOD (1994752 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_2_0: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (3103784960 + 1024 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) (0) (imm * (if 2 = 0 then 1 else if 2 = 1 then 2 else if 2 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 3103784960 + 1024 * imm + 32 * n + t" { exists "3103784960 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 3103784960 + 1024 * imm + 32 * n + t" { assumption }
  have back "3103784960 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 3103784960 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1480 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96993280 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3031040 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 740 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 185 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 370 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1480 + immh) 256 = 5 /\ MOD (1480 + immh) 256 = 200 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1480 + immh) 512 = 2 /\ MOD (1480 + immh) 512 = 456 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1480 + immh) 1024 = 1 /\ MOD (1480 + immh) 1024 = 456 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 956301312 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96993280 + 32 * imml + 65536 * immh + n) 32 = 3031040 + imml + 2048 * immh /\ MOD (96993280 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (3031040 + imml + 2048 * immh) 4096 = 740 /\ MOD (3031040 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_2_1: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (3107979264 + 1024 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) (0) (imm * (if 2 = 0 then 1 else if 2 = 1 then 2 else if 2 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 3107979264 + 1024 * imm + 32 * n + t" { exists "3107979264 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 3107979264 + 1024 * imm + 32 * n + t" { assumption }
  have back "3107979264 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 3107979264 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1482 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 97124352 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3035136 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 741 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 185 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 370 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1482 + immh) 256 = 5 /\ MOD (1482 + immh) 256 = 202 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1482 + immh) 512 = 2 /\ MOD (1482 + immh) 512 = 458 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1482 + immh) 1024 = 1 /\ MOD (1482 + immh) 1024 = 458 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 960495616 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (97124352 + 32 * imml + 65536 * immh + n) 32 = 3035136 + imml + 2048 * immh /\ MOD (97124352 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (3035136 + imml + 2048 * immh) 4096 = 741 /\ MOD (3035136 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_2_2: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> decode (3112173568 + 1024 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) (0) (imm * (if 2 = 0 then 1 else if 2 = 1 then 2 else if 2 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 3112173568 + 1024 * imm + 32 * n + t" { exists "3112173568 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 3112173568 + 1024 * imm + 32 * n + t" { assumption }
  have back "3112173568 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 3112173568 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1484 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 97255424 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3039232 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 742 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 185 /\ MOD (w) 16777216 = 8388608 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 25165824 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 371 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1484 + immh) 256 = 5 /\ MOD (1484 + immh) 256 = 204 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1484 + immh) 512 = 2 /\ MOD (1484 + immh) 512 = 460 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1484 + immh) 1024 = 1 /\ MOD (1484 + immh) 1024 = 460 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 25165824 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 964689920 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (97255424 + 32 * imml + 65536 * immh + n) 32 = 3039232 + imml + 2048 * immh /\ MOD (97255424 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (3039232 + imml + 2048 * immh) 4096 = 742 /\ MOD (3039232 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_3_0: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> (~(n = 31)) ==> decode (4177526784 + 1024 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) (0) (imm * (if 3 = 0 then 1 else if 3 = 1 then 2 else if 3 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 4177526784 + 1024 * imm + 32 * n + t" { exists "4177526784 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 4177526784 + 1024 * imm + 32 * n + t" { assumption }
  have back "4177526784 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 4177526784 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1992 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130547712 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4079616 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 996 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (130547712 + 32 * imml + 65536 * immh + n) 32 = 4079616 + imml + 2048 * immh /\ MOD (130547712 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 249 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 498 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1992 + immh) 256 = 7 /\ MOD (1992 + immh) 256 = 200 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1992 + immh) 512 = 3 /\ MOD (1992 + immh) 512 = 456 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (1992 + immh) 1024 = 1 /\ MOD (1992 + immh) 1024 = 968 + immh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 956301312 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (4079616 + imml + 2048 * immh) 4096 = 996 /\ MOD (4079616 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h5 we0 we back h6 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n20, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldstu_3_1: !imm n t. imm < 4096 ==> n < 32 ==> t < 32 ==> (~(n = 31)) ==> decode (4181721088 + 1024 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) (0) (imm * (if 3 = 0 then 1 else if 3 = 1 then 2 else if 3 = 2 then 4 else 8)))
proof
  intro
  obtain "?w. w = 4181721088 + 1024 * imm + 32 * n + t" { exists "4181721088 + 1024 * imm + 32 * n + t"; simp }
  have we0 "w = 4181721088 + 1024 * imm + 32 * n + t" { assumption }
  have back "4181721088 + 1024 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 4181721088 + 1024 * imml + 2097152 * immh + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1994 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130678784 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4083712 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 997 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (130678784 + 32 * imml + 65536 * immh + n) 32 = 4083712 + imml + 2048 * immh /\ MOD (130678784 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 249 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 498 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1994 + immh) 256 = 7 /\ MOD (1994 + immh) 256 = 202 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1994 + immh) 512 = 3 /\ MOD (1994 + immh) 512 = 458 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (1994 + immh) 1024 = 1 /\ MOD (1994 + immh) 1024 = 970 + immh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 960495616 + 1024 * imml + 2097152 * immh + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (4083712 + imml + 2048 * immh) 4096 = 997 /\ MOD (4083712 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h5 we0 we back h6 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n21, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem encw_ldstu: !sz kd imm n t. sz < 4 ==> kd < 4 ==> imm < 4096 ==> n < 32 ==> t < 32 ==> (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) ==> (~(sz = 3 /\ kd <= 1 /\ n = 31)) ==> decode (956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t) = Ext (Ldst (sz) (kd) (t) (n) (0) (imm * (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)))
proof
  intro_as sz kd imm n t; take r0; take r1; take r2; take r3; take r4; take q0; take q1
  have c_sz "sz = 0 \/ sz = 1 \/ sz = 2 \/ sz = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_kd "kd = 0 \/ kd = 1 \/ kd = 2 \/ kd = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  cases c_sz
  {
    cases c_kd
    {
      simp_hyp q0; simp_hyp q1; have t "decode (956301312 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))" { apply deca_ldstu_0_0 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 956301312 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (960495616 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))" { apply deca_ldstu_0_1 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 960495616 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (964689920 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))" { apply deca_ldstu_0_2 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 964689920 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (968884224 + 1024 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) (0) (imm * (if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 = 2 then 4 else 8)))" { apply deca_ldstu_0_3 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 968884224 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
  }
  {
    cases c_kd
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2030043136 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))" { apply deca_ldstu_1_0 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 2030043136 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2034237440 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))" { apply deca_ldstu_1_1 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 2034237440 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2038431744 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))" { apply deca_ldstu_1_2 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 2038431744 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2042626048 + 1024 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) (0) (imm * (if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 = 2 then 4 else 8)))" { apply deca_ldstu_1_3 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 2042626048 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
  }
  {
    cases c_kd
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3103784960 + 1024 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) (0) (imm * (if 2 = 0 then 1 else if 2 = 1 then 2 else if 2 = 2 then 4 else 8)))" { apply deca_ldstu_2_0 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 3103784960 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3107979264 + 1024 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) (0) (imm * (if 2 = 0 then 1 else if 2 = 1 then 2 else if 2 = 2 then 4 else 8)))" { apply deca_ldstu_2_1 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 3107979264 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3112173568 + 1024 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) (0) (imm * (if 2 = 0 then 1 else if 2 = 1 then 2 else if 2 = 2 then 4 else 8)))" { apply deca_ldstu_2_2 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 3112173568 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1
    }
  }
  {
    cases c_kd
    {
      simp_hyp q0; simp_hyp q1; have t "decode (4177526784 + 1024 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) (0) (imm * (if 3 = 0 then 1 else if 3 = 1 then 2 else if 3 = 2 then 4 else 8)))" { apply deca_ldstu_3_0 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 4177526784 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (4181721088 + 1024 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) (0) (imm * (if 3 = 0 then 1 else if 3 = 1 then 2 else if 3 = 2 then 4 else 8)))" { apply deca_ldstu_3_1 >> assumption | arith | simp }; have e "956301312 + 1073741824 * sz + 4194304 * kd + 1024 * imm + 32 * n + t = 4181721088 + 1024 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1
    }
    {
      simp_hyp q0; simp_hyp q1
    }
  }
qed

theorem deca_ldst9_0_0_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (939524096 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 939524096 + 4096 * imm + 32 * n + t" { exists "939524096 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 939524096 + 4096 * imm + 32 * n + t" { assumption }
  have back "939524096 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 939524096 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 448 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29360128 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 917504 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (917504 + 4 * imm) 4 = 229376 + imm /\ MOD (917504 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 939524096 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29360128 + 128 * imm + n) 32 = 917504 + 4 * imm /\ MOD (29360128 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 229376 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (229376 + imm) 512 = 448 /\ MOD (229376 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_0_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (939525120 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 939525120 + 4096 * imm + 32 * n + t" { exists "939525120 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 939525120 + 4096 * imm + 32 * n + t" { assumption }
  have back "939525120 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 939525120 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 448 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29360160 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 917505 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (917505 + 4 * imm) 4 = 229376 + imm /\ MOD (917505 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (29360160 + 128 * imm + n) 32 = 917505 + 4 * imm /\ MOD (29360160 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 939525120 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 229376 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (229376 + imm) 512 = 448 /\ MOD (229376 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_0_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (939527168 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 939527168 + 4096 * imm + 32 * n + t" { exists "939527168 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 939527168 + 4096 * imm + 32 * n + t" { assumption }
  have back "939527168 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 939527168 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 448 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29360224 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 917507 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (917507 + 4 * imm) 4 = 229376 + imm /\ MOD (917507 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (29360224 + 128 * imm + n) 32 = 917507 + 4 * imm /\ MOD (29360224 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 939527168 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 229376 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (229376 + imm) 512 = 448 /\ MOD (229376 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_1_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (943718400 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 943718400 + 4096 * imm + 32 * n + t" { exists "943718400 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 943718400 + 4096 * imm + 32 * n + t" { assumption }
  have back "943718400 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 943718400 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 450 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29491200 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 921600 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (921600 + 4 * imm) 4 = 230400 + imm /\ MOD (921600 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 943718400 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29491200 + 128 * imm + n) 32 = 921600 + 4 * imm /\ MOD (29491200 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 230400 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (230400 + imm) 512 = 450 /\ MOD (230400 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_1_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (943719424 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 943719424 + 4096 * imm + 32 * n + t" { exists "943719424 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 943719424 + 4096 * imm + 32 * n + t" { assumption }
  have back "943719424 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 943719424 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 450 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29491232 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 921601 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (921601 + 4 * imm) 4 = 230400 + imm /\ MOD (921601 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (29491232 + 128 * imm + n) 32 = 921601 + 4 * imm /\ MOD (29491232 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 943719424 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 230400 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (230400 + imm) 512 = 450 /\ MOD (230400 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_1_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (943721472 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 943721472 + 4096 * imm + 32 * n + t" { exists "943721472 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 943721472 + 4096 * imm + 32 * n + t" { assumption }
  have back "943721472 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 943721472 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 450 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29491296 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 921603 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (921603 + 4 * imm) 4 = 230400 + imm /\ MOD (921603 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (29491296 + 128 * imm + n) 32 = 921603 + 4 * imm /\ MOD (29491296 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 943721472 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 230400 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (230400 + imm) 512 = 450 /\ MOD (230400 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_2_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (947912704 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 947912704 + 4096 * imm + 32 * n + t" { exists "947912704 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 947912704 + 4096 * imm + 32 * n + t" { assumption }
  have back "947912704 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 947912704 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 452 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29622272 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 925696 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (925696 + 4 * imm) 4 = 231424 + imm /\ MOD (925696 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 947912704 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29622272 + 128 * imm + n) 32 = 925696 + 4 * imm /\ MOD (29622272 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 231424 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (231424 + imm) 512 = 452 /\ MOD (231424 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_2_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (947913728 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 947913728 + 4096 * imm + 32 * n + t" { exists "947913728 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 947913728 + 4096 * imm + 32 * n + t" { assumption }
  have back "947913728 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 947913728 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 452 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29622304 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 925697 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (925697 + 4 * imm) 4 = 231424 + imm /\ MOD (925697 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 947913728 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29622304 + 128 * imm + n) 32 = 925697 + 4 * imm /\ MOD (29622304 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 231424 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (231424 + imm) 512 = 452 /\ MOD (231424 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_2_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (947915776 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 947915776 + 4096 * imm + 32 * n + t" { exists "947915776 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 947915776 + 4096 * imm + 32 * n + t" { assumption }
  have back "947915776 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 947915776 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 452 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29622368 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 925699 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (925699 + 4 * imm) 4 = 231424 + imm /\ MOD (925699 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 947915776 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29622368 + 128 * imm + n) 32 = 925699 + 4 * imm /\ MOD (29622368 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 231424 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (231424 + imm) 512 = 452 /\ MOD (231424 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_3_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (952107008 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 952107008 + 4096 * imm + 32 * n + t" { exists "952107008 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 952107008 + 4096 * imm + 32 * n + t" { assumption }
  have back "952107008 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 952107008 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 454 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29753344 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 929792 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 12582912 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 12582912 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 12582912 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (929792 + 4 * imm) 4 = 232448 + imm /\ MOD (929792 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 952107008 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29753344 + 128 * imm + n) 32 = 929792 + 4 * imm /\ MOD (29753344 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 232448 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (232448 + imm) 512 = 454 /\ MOD (232448 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_3_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (952108032 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 952108032 + 4096 * imm + 32 * n + t" { exists "952108032 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 952108032 + 4096 * imm + 32 * n + t" { assumption }
  have back "952108032 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 952108032 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 454 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29753376 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 929793 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 12583936 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 12583936 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 12583936 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (929793 + 4 * imm) 4 = 232448 + imm /\ MOD (929793 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 952108032 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29753376 + 128 * imm + n) 32 = 929793 + 4 * imm /\ MOD (29753376 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 232448 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (232448 + imm) 512 = 454 /\ MOD (232448 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_0_3_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (952110080 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 952110080 + 4096 * imm + 32 * n + t" { exists "952110080 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 952110080 + 4096 * imm + 32 * n + t" { assumption }
  have back "952110080 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 952110080 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 454 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29753440 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 929795 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 12585984 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 12585984 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 12585984 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (929795 + 4 * imm) 4 = 232448 + imm /\ MOD (929795 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 952110080 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (29753440 + 128 * imm + n) 32 = 929795 + 4 * imm /\ MOD (29753440 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 232448 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (232448 + imm) 512 = 454 /\ MOD (232448 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_0_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (2013265920 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2013265920 + 4096 * imm + 32 * n + t" { exists "2013265920 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2013265920 + 4096 * imm + 32 * n + t" { assumption }
  have back "2013265920 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2013265920 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 960 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62914560 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1966080 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1966080 + 4 * imm) 4 = 491520 + imm /\ MOD (1966080 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 939524096 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (62914560 + 128 * imm + n) 32 = 1966080 + 4 * imm /\ MOD (62914560 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 491520 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (491520 + imm) 512 = 960 /\ MOD (491520 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_0_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2013266944 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2013266944 + 4096 * imm + 32 * n + t" { exists "2013266944 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2013266944 + 4096 * imm + 32 * n + t" { assumption }
  have back "2013266944 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2013266944 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 960 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62914592 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1966081 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1966081 + 4 * imm) 4 = 491520 + imm /\ MOD (1966081 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (62914592 + 128 * imm + n) 32 = 1966081 + 4 * imm /\ MOD (62914592 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 939525120 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 491520 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (491520 + imm) 512 = 960 /\ MOD (491520 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_0_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2013268992 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2013268992 + 4096 * imm + 32 * n + t" { exists "2013268992 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2013268992 + 4096 * imm + 32 * n + t" { assumption }
  have back "2013268992 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2013268992 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 960 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62914656 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1966083 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1966083 + 4 * imm) 4 = 491520 + imm /\ MOD (1966083 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (62914656 + 128 * imm + n) 32 = 1966083 + 4 * imm /\ MOD (62914656 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 939527168 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 491520 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (491520 + imm) 512 = 960 /\ MOD (491520 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_1_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (2017460224 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2017460224 + 4096 * imm + 32 * n + t" { exists "2017460224 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2017460224 + 4096 * imm + 32 * n + t" { assumption }
  have back "2017460224 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2017460224 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 962 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63045632 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1970176 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1970176 + 4 * imm) 4 = 492544 + imm /\ MOD (1970176 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 943718400 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (63045632 + 128 * imm + n) 32 = 1970176 + 4 * imm /\ MOD (63045632 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 492544 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (492544 + imm) 512 = 962 /\ MOD (492544 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_1_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2017461248 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2017461248 + 4096 * imm + 32 * n + t" { exists "2017461248 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2017461248 + 4096 * imm + 32 * n + t" { assumption }
  have back "2017461248 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2017461248 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 962 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63045664 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1970177 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1970177 + 4 * imm) 4 = 492544 + imm /\ MOD (1970177 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (63045664 + 128 * imm + n) 32 = 1970177 + 4 * imm /\ MOD (63045664 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 943719424 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 492544 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (492544 + imm) 512 = 962 /\ MOD (492544 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_1_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2017463296 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2017463296 + 4096 * imm + 32 * n + t" { exists "2017463296 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2017463296 + 4096 * imm + 32 * n + t" { assumption }
  have back "2017463296 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2017463296 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 962 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63045728 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1970179 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1970179 + 4 * imm) 4 = 492544 + imm /\ MOD (1970179 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (63045728 + 128 * imm + n) 32 = 1970179 + 4 * imm /\ MOD (63045728 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 943721472 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 492544 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (492544 + imm) 512 = 962 /\ MOD (492544 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_2_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (2021654528 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2021654528 + 4096 * imm + 32 * n + t" { exists "2021654528 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2021654528 + 4096 * imm + 32 * n + t" { assumption }
  have back "2021654528 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2021654528 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 964 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63176704 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1974272 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1974272 + 4 * imm) 4 = 493568 + imm /\ MOD (1974272 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 947912704 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (63176704 + 128 * imm + n) 32 = 1974272 + 4 * imm /\ MOD (63176704 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 493568 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (493568 + imm) 512 = 964 /\ MOD (493568 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_2_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2021655552 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2021655552 + 4096 * imm + 32 * n + t" { exists "2021655552 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2021655552 + 4096 * imm + 32 * n + t" { assumption }
  have back "2021655552 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2021655552 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 964 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63176736 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1974273 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1974273 + 4 * imm) 4 = 493568 + imm /\ MOD (1974273 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 947913728 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (63176736 + 128 * imm + n) 32 = 1974273 + 4 * imm /\ MOD (63176736 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 493568 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (493568 + imm) 512 = 964 /\ MOD (493568 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_2_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2021657600 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2021657600 + 4096 * imm + 32 * n + t" { exists "2021657600 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2021657600 + 4096 * imm + 32 * n + t" { assumption }
  have back "2021657600 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2021657600 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 964 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63176800 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1974275 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1974275 + 4 * imm) 4 = 493568 + imm /\ MOD (1974275 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 947915776 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (63176800 + 128 * imm + n) 32 = 1974275 + 4 * imm /\ MOD (63176800 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 493568 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (493568 + imm) 512 = 964 /\ MOD (493568 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_3_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (2025848832 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2025848832 + 4096 * imm + 32 * n + t" { exists "2025848832 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2025848832 + 4096 * imm + 32 * n + t" { assumption }
  have back "2025848832 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2025848832 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 966 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63307776 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1978368 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 12582912 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 12582912 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 12582912 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1978368 + 4 * imm) 4 = 494592 + imm /\ MOD (1978368 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 952107008 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (63307776 + 128 * imm + n) 32 = 1978368 + 4 * imm /\ MOD (63307776 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 494592 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (494592 + imm) 512 = 966 /\ MOD (494592 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_3_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2025849856 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2025849856 + 4096 * imm + 32 * n + t" { exists "2025849856 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2025849856 + 4096 * imm + 32 * n + t" { assumption }
  have back "2025849856 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2025849856 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 966 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63307808 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1978369 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 12583936 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 12583936 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 12583936 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1978369 + 4 * imm) 4 = 494592 + imm /\ MOD (1978369 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 952108032 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (63307808 + 128 * imm + n) 32 = 1978369 + 4 * imm /\ MOD (63307808 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 494592 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (494592 + imm) 512 = 966 /\ MOD (494592 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_1_3_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (2025851904 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2025851904 + 4096 * imm + 32 * n + t" { exists "2025851904 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 2025851904 + 4096 * imm + 32 * n + t" { assumption }
  have back "2025851904 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2025851904 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 966 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63307872 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1978371 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 12585984 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 12585984 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 12585984 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1978371 + 4 * imm) 4 = 494592 + imm /\ MOD (1978371 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 952110080 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (63307872 + 128 * imm + n) 32 = 1978371 + 4 * imm /\ MOD (63307872 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 494592 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (494592 + imm) 512 = 966 /\ MOD (494592 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_0_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (3087007744 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3087007744 + 4096 * imm + 32 * n + t" { exists "3087007744 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3087007744 + 4096 * imm + 32 * n + t" { assumption }
  have back "3087007744 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3087007744 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1472 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96468992 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3014656 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3014656 + 4 * imm) 4 = 753664 + imm /\ MOD (3014656 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 939524096 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (96468992 + 128 * imm + n) 32 = 3014656 + 4 * imm /\ MOD (96468992 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 753664 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (753664 + imm) 512 = 1472 /\ MOD (753664 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_0_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (3087008768 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3087008768 + 4096 * imm + 32 * n + t" { exists "3087008768 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3087008768 + 4096 * imm + 32 * n + t" { assumption }
  have back "3087008768 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3087008768 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1472 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96469024 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3014657 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3014657 + 4 * imm) 4 = 753664 + imm /\ MOD (3014657 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (96469024 + 128 * imm + n) 32 = 3014657 + 4 * imm /\ MOD (96469024 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 939525120 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 753664 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (753664 + imm) 512 = 1472 /\ MOD (753664 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_0_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (3087010816 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3087010816 + 4096 * imm + 32 * n + t" { exists "3087010816 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3087010816 + 4096 * imm + 32 * n + t" { assumption }
  have back "3087010816 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3087010816 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1472 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96469088 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3014659 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3014659 + 4 * imm) 4 = 753664 + imm /\ MOD (3014659 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (96469088 + 128 * imm + n) 32 = 3014659 + 4 * imm /\ MOD (96469088 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 939527168 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 753664 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (753664 + imm) 512 = 1472 /\ MOD (753664 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_1_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (3091202048 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3091202048 + 4096 * imm + 32 * n + t" { exists "3091202048 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3091202048 + 4096 * imm + 32 * n + t" { assumption }
  have back "3091202048 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3091202048 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1474 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96600064 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3018752 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3018752 + 4 * imm) 4 = 754688 + imm /\ MOD (3018752 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 943718400 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (96600064 + 128 * imm + n) 32 = 3018752 + 4 * imm /\ MOD (96600064 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 754688 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (754688 + imm) 512 = 1474 /\ MOD (754688 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_1_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (3091203072 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3091203072 + 4096 * imm + 32 * n + t" { exists "3091203072 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3091203072 + 4096 * imm + 32 * n + t" { assumption }
  have back "3091203072 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3091203072 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1474 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96600096 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3018753 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3018753 + 4 * imm) 4 = 754688 + imm /\ MOD (3018753 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (96600096 + 128 * imm + n) 32 = 3018753 + 4 * imm /\ MOD (96600096 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 943719424 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 754688 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (754688 + imm) 512 = 1474 /\ MOD (754688 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_1_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (3091205120 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3091205120 + 4096 * imm + 32 * n + t" { exists "3091205120 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3091205120 + 4096 * imm + 32 * n + t" { assumption }
  have back "3091205120 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3091205120 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1474 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96600160 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3018755 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3018755 + 4 * imm) 4 = 754688 + imm /\ MOD (3018755 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (96600160 + 128 * imm + n) 32 = 3018755 + 4 * imm /\ MOD (96600160 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 943721472 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 754688 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (754688 + imm) 512 = 1474 /\ MOD (754688 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_2_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (3095396352 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3095396352 + 4096 * imm + 32 * n + t" { exists "3095396352 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3095396352 + 4096 * imm + 32 * n + t" { assumption }
  have back "3095396352 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3095396352 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1476 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96731136 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3022848 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 8388608 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3022848 + 4 * imm) 4 = 755712 + imm /\ MOD (3022848 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 947912704 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (96731136 + 128 * imm + n) 32 = 3022848 + 4 * imm /\ MOD (96731136 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 755712 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (755712 + imm) 512 = 1476 /\ MOD (755712 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_2_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (3095397376 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3095397376 + 4096 * imm + 32 * n + t" { exists "3095397376 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3095397376 + 4096 * imm + 32 * n + t" { assumption }
  have back "3095397376 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3095397376 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1476 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96731168 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3022849 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 8389632 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3022849 + 4 * imm) 4 = 755712 + imm /\ MOD (3022849 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 947913728 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (96731168 + 128 * imm + n) 32 = 3022849 + 4 * imm /\ MOD (96731168 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 755712 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (755712 + imm) 512 = 1476 /\ MOD (755712 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_2_2_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (3095399424 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 3095399424 + 4096 * imm + 32 * n + t" { exists "3095399424 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 3095399424 + 4096 * imm + 32 * n + t" { assumption }
  have back "3095399424 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3095399424 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1476 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96731232 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3022851 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 8391680 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3022851 + 4 * imm) 4 = 755712 + imm /\ MOD (3022851 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 947915776 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (96731232 + 128 * imm + n) 32 = 3022851 + 4 * imm /\ MOD (96731232 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 755712 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (755712 + imm) 512 = 1476 /\ MOD (755712 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_3_0_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (4160749568 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 4160749568 + 4096 * imm + 32 * n + t" { exists "4160749568 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 4160749568 + 4096 * imm + 32 * n + t" { assumption }
  have back "4160749568 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4160749568 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1984 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130023424 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4063232 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (4063232 + 4 * imm) 4 = 1015808 + imm /\ MOD (4063232 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 939524096 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (130023424 + 128 * imm + n) 32 = 4063232 + 4 * imm /\ MOD (130023424 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 1015808 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1015808 + imm) 512 = 1984 /\ MOD (1015808 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_3_0_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (4160750592 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 4160750592 + 4096 * imm + 32 * n + t" { exists "4160750592 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 4160750592 + 4096 * imm + 32 * n + t" { assumption }
  have back "4160750592 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4160750592 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1984 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130023456 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4063233 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (4063233 + 4 * imm) 4 = 1015808 + imm /\ MOD (4063233 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (130023456 + 128 * imm + n) 32 = 4063233 + 4 * imm /\ MOD (130023456 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 939525120 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 1015808 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1015808 + imm) 512 = 1984 /\ MOD (1015808 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_3_0_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (4160752640 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 4160752640 + 4096 * imm + 32 * n + t" { exists "4160752640 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 4160752640 + 4096 * imm + 32 * n + t" { assumption }
  have back "4160752640 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4160752640 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1984 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130023520 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4063235 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (4063235 + 4 * imm) 4 = 1015808 + imm /\ MOD (4063235 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (130023520 + 128 * imm + n) 32 = 4063235 + 4 * imm /\ MOD (130023520 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 939527168 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 1015808 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1015808 + imm) 512 = 1984 /\ MOD (1015808 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_3_1_0: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> decode (4164943872 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 4164943872 + 4096 * imm + 32 * n + t" { exists "4164943872 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 4164943872 + 4096 * imm + 32 * n + t" { assumption }
  have back "4164943872 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4164943872 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1986 /\ MOD (w) 2097152 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130154496 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4067328 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 4194304 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (4067328 + 4 * imm) 4 = 1016832 + imm /\ MOD (4067328 + 4 * imm) 4 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 943718400 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (130154496 + 128 * imm + n) 32 = 4067328 + 4 * imm /\ MOD (130154496 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 1016832 + imm /\ MOD (w) 4096 = 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1016832 + imm) 512 = 1986 /\ MOD (1016832 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_3_1_1: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (4164944896 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 4164944896 + 4096 * imm + 32 * n + t" { exists "4164944896 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 4164944896 + 4096 * imm + 32 * n + t" { assumption }
  have back "4164944896 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4164944896 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1986 /\ MOD (w) 2097152 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130154528 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4067329 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 1024 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 4195328 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (4067329 + 4 * imm) 4 = 1016832 + imm /\ MOD (4067329 + 4 * imm) 4 = 1" { apply div_is { arith } { arith } }
  have v9 "DIV (130154528 + 128 * imm + n) 32 = 4067329 + 4 * imm /\ MOD (130154528 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 943719424 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 1016832 + imm /\ MOD (w) 4096 = 1024 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1016832 + imm) 512 = 1986 /\ MOD (1016832 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_ldst9_3_1_3: !imm n t. imm < 512 ==> n < 32 ==> t < 32 ==> ((~(n = t) \/ n = 31)) ==> decode (4164946944 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 4164946944 + 4096 * imm + 32 * n + t" { exists "4164946944 + 4096 * imm + 32 * n + t"; simp }
  have we0 "w = 4164946944 + 4096 * imm + 32 * n + t" { assumption }
  have back "4164946944 + 4096 * imm + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4164946944 + 4096 * imm + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1986 /\ MOD (w) 2097152 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130154592 + 128 * imm + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4067331 + 4 * imm /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 3072 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 4197376 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (4067331 + 4 * imm) 4 = 1016832 + imm /\ MOD (4067331 + 4 * imm) 4 = 3" { apply div_is { arith } { arith } }
  have v9 "DIV (130154592 + 128 * imm + n) 32 = 4067331 + 4 * imm /\ MOD (130154592 + 128 * imm + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 943721472 + 4096 * imm + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 4096 = 1016832 + imm /\ MOD (w) 4096 = 3072 + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1016832 + imm) 512 = 1986 /\ MOD (1016832 + imm) 512 = imm" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n75 "MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71, n75]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem encw_ldst9: !sz kd imm sel n t. sz < 4 ==> kd < 4 ==> imm < 512 ==> sel < 4 ==> n < 32 ==> t < 32 ==> (~(sel = 2)) ==> (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) ==> (sel = 0 \/ ~(n = t) \/ n = 31) ==> decode (939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t) = Ext (Ldst (sz) (kd) (t) (n) ((if sel = 0 then 0 else if sel = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))
proof
  intro_as sz kd imm sel n t; take r0; take r1; take r2; take r3; take r4; take r5; take q0; take q1; take q2
  have c_sz "sz = 0 \/ sz = 1 \/ sz = 2 \/ sz = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  have c_kd "kd = 0 \/ kd = 1 \/ kd = 2 \/ kd = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  have c_sel "sel = 0 \/ sel = 1 \/ sel = 2 \/ sel = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  cases c_sz
  {
    cases c_kd
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (939524096 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_0_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 939524096 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (939525120 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_0_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 939525120 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (939527168 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_0_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 939527168 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (943718400 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_1_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 943718400 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (943719424 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_1_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 943719424 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (943721472 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_1_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 943721472 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (947912704 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_2_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 947912704 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (947913728 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_2_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 947913728 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (947915776 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (2) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_2_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 947915776 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (952107008 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_3_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 952107008 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (952108032 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_3_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 952108032 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (952110080 + 4096 * imm + 32 * n + t) = Ext (Ldst (0) (3) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_0_3_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 952110080 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
  }
  {
    cases c_kd
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2013265920 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_0_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2013265920 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2013266944 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_0_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2013266944 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2013268992 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_0_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2013268992 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2017460224 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_1_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2017460224 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2017461248 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_1_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2017461248 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2017463296 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_1_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2017463296 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2021654528 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_2_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2021654528 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2021655552 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_2_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2021655552 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2021657600 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (2) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_2_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2021657600 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2025848832 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_3_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2025848832 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2025849856 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_3_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2025849856 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2025851904 + 4096 * imm + 32 * n + t) = Ext (Ldst (1) (3) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_1_3_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 2025851904 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
  }
  {
    cases c_kd
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3087007744 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_0_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3087007744 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3087008768 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_0_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3087008768 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3087010816 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_0_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3087010816 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3091202048 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_1_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3091202048 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3091203072 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_1_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3091203072 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3091205120 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_1_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3091205120 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3095396352 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_2_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3095396352 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3095397376 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_2_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3095397376 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3095399424 + 4096 * imm + 32 * n + t) = Ext (Ldst (2) (2) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_2_2_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 3095399424 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
  }
  {
    cases c_kd
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4160749568 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_3_0_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 4160749568 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4160750592 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_3_0_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 4160750592 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4160752640 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (0) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_3_0_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 4160752640 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4164943872 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) ((if 0 = 0 then 0 else if 0 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_3_1_0 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 4164943872 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4164944896 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) ((if 1 = 0 then 0 else if 1 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_3_1_1 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 4164944896 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4164946944 + 4096 * imm + 32 * n + t) = Ext (Ldst (3) (1) (t) (n) ((if 3 = 0 then 0 else if 3 = 1 then 2 else 1)) ((if imm < 256 then imm else imm + 18446744073709551104)))" { apply deca_ldst9_3_1_3 >> assumption | arith | simp }; have e "939524096 + 1073741824 * sz + 4194304 * kd + 4096 * imm + 1024 * sel + 32 * n + t = 4164946944 + 4096 * imm + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
    {
      cases c_sel
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
  }
qed

theorem deca_ldsr_0_0_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (941639680 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 941639680 + 65536 * m + 32 * n + t" { exists "941639680 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 941639680 + 65536 * m + 32 * n + t" { assumption }
  have back "941639680 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 941639680 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29426240 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919570 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (919570 + 64 * m) 64 = 14368 + m /\ MOD (919570 + 64 * m) 64 = 18" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (919570 + 64 * m) 4 = 229892 + 16 * m /\ MOD (919570 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57473 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57473 + 4 * m) 2 = 28736 + 2 * m /\ MOD (57473 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 941639680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29426240 + 2048 * m + n) 32 = 919570 + 64 * m /\ MOD (29426240 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 114946 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (114946 + 8 * m) 8 = 14368 + m /\ MOD (114946 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 229892 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (229892 + 16 * m) 2 = 114946 + 8 * m /\ MOD (229892 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_0_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (941643776 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 941643776 + 65536 * m + 32 * n + t" { exists "941643776 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 941643776 + 65536 * m + 32 * n + t" { assumption }
  have back "941643776 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 941643776 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29426368 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919574 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (919574 + 64 * m) 64 = 14368 + m /\ MOD (919574 + 64 * m) 64 = 22" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (919574 + 64 * m) 4 = 229893 + 16 * m /\ MOD (919574 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57473 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57473 + 4 * m) 2 = 28736 + 2 * m /\ MOD (57473 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 941643776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29426368 + 2048 * m + n) 32 = 919574 + 64 * m /\ MOD (29426368 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 114946 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (114946 + 8 * m) 8 = 14368 + m /\ MOD (114946 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 229893 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (229893 + 16 * m) 2 = 114946 + 8 * m /\ MOD (229893 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_0_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (941651968 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 941651968 + 65536 * m + 32 * n + t" { exists "941651968 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 941651968 + 65536 * m + 32 * n + t" { assumption }
  have back "941651968 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 941651968 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29426624 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919582 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (919582 + 64 * m) 64 = 14368 + m /\ MOD (919582 + 64 * m) 64 = 30" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (919582 + 64 * m) 4 = 229895 + 16 * m /\ MOD (919582 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57473 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57473 + 4 * m) 2 = 28736 + 2 * m /\ MOD (57473 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 941651968 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29426624 + 2048 * m + n) 32 = 919582 + 64 * m /\ MOD (29426624 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 114947 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (114947 + 8 * m) 8 = 14368 + m /\ MOD (114947 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 229895 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (229895 + 16 * m) 2 = 114947 + 8 * m /\ MOD (229895 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_0_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (941672448 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 941672448 + 65536 * m + 32 * n + t" { exists "941672448 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 941672448 + 65536 * m + 32 * n + t" { assumption }
  have back "941672448 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 941672448 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29427264 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919602 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (919602 + 64 * m) 64 = 14368 + m /\ MOD (919602 + 64 * m) 64 = 50" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (919602 + 64 * m) 4 = 229900 + 16 * m /\ MOD (919602 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57475 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57475 + 4 * m) 2 = 28737 + 2 * m /\ MOD (57475 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 941672448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29427264 + 2048 * m + n) 32 = 919602 + 64 * m /\ MOD (29427264 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 114950 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (114950 + 8 * m) 8 = 14368 + m /\ MOD (114950 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 229900 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (229900 + 16 * m) 2 = 114950 + 8 * m /\ MOD (229900 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_0_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (941676544 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 941676544 + 65536 * m + 32 * n + t" { exists "941676544 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 941676544 + 65536 * m + 32 * n + t" { assumption }
  have back "941676544 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 941676544 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29427392 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919606 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (919606 + 64 * m) 64 = 14368 + m /\ MOD (919606 + 64 * m) 64 = 54" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (919606 + 64 * m) 4 = 229901 + 16 * m /\ MOD (919606 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57475 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57475 + 4 * m) 2 = 28737 + 2 * m /\ MOD (57475 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 941676544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29427392 + 2048 * m + n) 32 = 919606 + 64 * m /\ MOD (29427392 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 114950 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (114950 + 8 * m) 8 = 14368 + m /\ MOD (114950 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 229901 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (229901 + 16 * m) 2 = 114950 + 8 * m /\ MOD (229901 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_0_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (941680640 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 941680640 + 65536 * m + 32 * n + t" { exists "941680640 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 941680640 + 65536 * m + 32 * n + t" { assumption }
  have back "941680640 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 941680640 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29427520 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919610 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (919610 + 64 * m) 64 = 14368 + m /\ MOD (919610 + 64 * m) 64 = 58" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (919610 + 64 * m) 4 = 229902 + 16 * m /\ MOD (919610 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57475 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57475 + 4 * m) 2 = 28737 + 2 * m /\ MOD (57475 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 941680640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29427520 + 2048 * m + n) 32 = 919610 + 64 * m /\ MOD (29427520 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 114951 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (114951 + 8 * m) 8 = 14368 + m /\ MOD (114951 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 229902 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (229902 + 16 * m) 2 = 114951 + 8 * m /\ MOD (229902 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_0_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (941684736 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 941684736 + 65536 * m + 32 * n + t" { exists "941684736 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 941684736 + 65536 * m + 32 * n + t" { assumption }
  have back "941684736 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 941684736 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29427648 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919614 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (919614 + 64 * m) 64 = 14368 + m /\ MOD (919614 + 64 * m) 64 = 62" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 224 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (919614 + 64 * m) 4 = 229903 + 16 * m /\ MOD (919614 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57475 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57475 + 4 * m) 2 = 28737 + 2 * m /\ MOD (57475 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 941684736 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29427648 + 2048 * m + n) 32 = 919614 + 64 * m /\ MOD (29427648 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 114951 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (114951 + 8 * m) 8 = 14368 + m /\ MOD (114951 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 229903 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (229903 + 16 * m) 2 = 114951 + 8 * m /\ MOD (229903 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_1_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (945833984 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 945833984 + 65536 * m + 32 * n + t" { exists "945833984 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 945833984 + 65536 * m + 32 * n + t" { assumption }
  have back "945833984 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 945833984 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29557312 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923666 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (923666 + 64 * m) 64 = 14432 + m /\ MOD (923666 + 64 * m) 64 = 18" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (923666 + 64 * m) 4 = 230916 + 16 * m /\ MOD (923666 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57729 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57729 + 4 * m) 2 = 28864 + 2 * m /\ MOD (57729 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 945833984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29557312 + 2048 * m + n) 32 = 923666 + 64 * m /\ MOD (29557312 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 115458 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (115458 + 8 * m) 8 = 14432 + m /\ MOD (115458 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 230916 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (230916 + 16 * m) 2 = 115458 + 8 * m /\ MOD (230916 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_1_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (945838080 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 945838080 + 65536 * m + 32 * n + t" { exists "945838080 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 945838080 + 65536 * m + 32 * n + t" { assumption }
  have back "945838080 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 945838080 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29557440 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923670 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (923670 + 64 * m) 64 = 14432 + m /\ MOD (923670 + 64 * m) 64 = 22" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (923670 + 64 * m) 4 = 230917 + 16 * m /\ MOD (923670 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57729 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57729 + 4 * m) 2 = 28864 + 2 * m /\ MOD (57729 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 945838080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29557440 + 2048 * m + n) 32 = 923670 + 64 * m /\ MOD (29557440 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 115458 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (115458 + 8 * m) 8 = 14432 + m /\ MOD (115458 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 230917 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (230917 + 16 * m) 2 = 115458 + 8 * m /\ MOD (230917 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_1_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (945846272 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 945846272 + 65536 * m + 32 * n + t" { exists "945846272 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 945846272 + 65536 * m + 32 * n + t" { assumption }
  have back "945846272 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 945846272 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29557696 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923678 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (923678 + 64 * m) 64 = 14432 + m /\ MOD (923678 + 64 * m) 64 = 30" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (923678 + 64 * m) 4 = 230919 + 16 * m /\ MOD (923678 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57729 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57729 + 4 * m) 2 = 28864 + 2 * m /\ MOD (57729 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 945846272 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29557696 + 2048 * m + n) 32 = 923678 + 64 * m /\ MOD (29557696 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 115459 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (115459 + 8 * m) 8 = 14432 + m /\ MOD (115459 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 230919 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (230919 + 16 * m) 2 = 115459 + 8 * m /\ MOD (230919 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_1_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (945866752 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 945866752 + 65536 * m + 32 * n + t" { exists "945866752 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 945866752 + 65536 * m + 32 * n + t" { assumption }
  have back "945866752 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 945866752 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29558336 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923698 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (923698 + 64 * m) 64 = 14432 + m /\ MOD (923698 + 64 * m) 64 = 50" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (923698 + 64 * m) 4 = 230924 + 16 * m /\ MOD (923698 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57731 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57731 + 4 * m) 2 = 28865 + 2 * m /\ MOD (57731 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 945866752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29558336 + 2048 * m + n) 32 = 923698 + 64 * m /\ MOD (29558336 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 115462 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (115462 + 8 * m) 8 = 14432 + m /\ MOD (115462 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 230924 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (230924 + 16 * m) 2 = 115462 + 8 * m /\ MOD (230924 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_1_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (945870848 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 945870848 + 65536 * m + 32 * n + t" { exists "945870848 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 945870848 + 65536 * m + 32 * n + t" { assumption }
  have back "945870848 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 945870848 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29558464 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923702 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (923702 + 64 * m) 64 = 14432 + m /\ MOD (923702 + 64 * m) 64 = 54" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (923702 + 64 * m) 4 = 230925 + 16 * m /\ MOD (923702 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57731 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57731 + 4 * m) 2 = 28865 + 2 * m /\ MOD (57731 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 945870848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29558464 + 2048 * m + n) 32 = 923702 + 64 * m /\ MOD (29558464 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 115462 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (115462 + 8 * m) 8 = 14432 + m /\ MOD (115462 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 230925 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (230925 + 16 * m) 2 = 115462 + 8 * m /\ MOD (230925 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_1_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (945874944 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 945874944 + 65536 * m + 32 * n + t" { exists "945874944 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 945874944 + 65536 * m + 32 * n + t" { assumption }
  have back "945874944 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 945874944 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29558592 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923706 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (923706 + 64 * m) 64 = 14432 + m /\ MOD (923706 + 64 * m) 64 = 58" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (923706 + 64 * m) 4 = 230926 + 16 * m /\ MOD (923706 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57731 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57731 + 4 * m) 2 = 28865 + 2 * m /\ MOD (57731 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 945874944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29558592 + 2048 * m + n) 32 = 923706 + 64 * m /\ MOD (29558592 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 115463 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (115463 + 8 * m) 8 = 14432 + m /\ MOD (115463 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 230926 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (230926 + 16 * m) 2 = 115463 + 8 * m /\ MOD (230926 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_1_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (945879040 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 945879040 + 65536 * m + 32 * n + t" { exists "945879040 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 945879040 + 65536 * m + 32 * n + t" { assumption }
  have back "945879040 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 945879040 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29558720 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923710 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (923710 + 64 * m) 64 = 14432 + m /\ MOD (923710 + 64 * m) 64 = 62" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 225 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 112 /\ MOD (w) 8388608 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (923710 + 64 * m) 4 = 230927 + 16 * m /\ MOD (923710 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 57731 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (57731 + 4 * m) 2 = 28865 + 2 * m /\ MOD (57731 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 945879040 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (29558720 + 2048 * m + n) 32 = 923710 + 64 * m /\ MOD (29558720 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 115463 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (115463 + 8 * m) 8 = 14432 + m /\ MOD (115463 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 230927 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (230927 + 16 * m) 2 = 115463 + 8 * m /\ MOD (230927 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_0_2_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950028288 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 950028288 + 65536 * m + 32 * n + t" { exists "950028288 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950028288 + 65536 * m + 32 * n + t" { assumption }
  have back "950028288 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950028288 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29688384 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927762 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927762 + 64 * m) 4 = 231940 + 16 * m /\ MOD (927762 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57985 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57985 + 4 * m) 2 = 28992 + 2 * m /\ MOD (57985 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950028288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29688384 + 2048 * m + n) 32 = 927762 + 64 * m /\ MOD (29688384 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115970 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115970 + 8 * m) 8 = 14496 + m /\ MOD (115970 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231940 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231940 + 16 * m) 2 = 115970 + 8 * m /\ MOD (231940 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_2_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950032384 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 950032384 + 65536 * m + 32 * n + t" { exists "950032384 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950032384 + 65536 * m + 32 * n + t" { assumption }
  have back "950032384 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950032384 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29688512 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927766 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927766 + 64 * m) 4 = 231941 + 16 * m /\ MOD (927766 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57985 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57985 + 4 * m) 2 = 28992 + 2 * m /\ MOD (57985 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950032384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29688512 + 2048 * m + n) 32 = 927766 + 64 * m /\ MOD (29688512 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115970 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115970 + 8 * m) 8 = 14496 + m /\ MOD (115970 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231941 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231941 + 16 * m) 2 = 115970 + 8 * m /\ MOD (231941 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_2_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950036480 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 950036480 + 65536 * m + 32 * n + t" { exists "950036480 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950036480 + 65536 * m + 32 * n + t" { assumption }
  have back "950036480 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950036480 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29688640 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927770 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927770 + 64 * m) 4 = 231942 + 16 * m /\ MOD (927770 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57985 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57985 + 4 * m) 2 = 28992 + 2 * m /\ MOD (57985 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950036480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29688640 + 2048 * m + n) 32 = 927770 + 64 * m /\ MOD (29688640 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115971 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115971 + 8 * m) 8 = 14496 + m /\ MOD (115971 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231942 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231942 + 16 * m) 2 = 115971 + 8 * m /\ MOD (231942 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_2_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950040576 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 950040576 + 65536 * m + 32 * n + t" { exists "950040576 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950040576 + 65536 * m + 32 * n + t" { assumption }
  have back "950040576 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950040576 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29688768 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927774 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927774 + 64 * m) 4 = 231943 + 16 * m /\ MOD (927774 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57985 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57985 + 4 * m) 2 = 28992 + 2 * m /\ MOD (57985 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950040576 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29688768 + 2048 * m + n) 32 = 927774 + 64 * m /\ MOD (29688768 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115971 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115971 + 8 * m) 8 = 14496 + m /\ MOD (115971 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231943 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231943 + 16 * m) 2 = 115971 + 8 * m /\ MOD (231943 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_2_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950061056 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 950061056 + 65536 * m + 32 * n + t" { exists "950061056 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950061056 + 65536 * m + 32 * n + t" { assumption }
  have back "950061056 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950061056 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29689408 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927794 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927794 + 64 * m) 4 = 231948 + 16 * m /\ MOD (927794 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57987 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57987 + 4 * m) 2 = 28993 + 2 * m /\ MOD (57987 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950061056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29689408 + 2048 * m + n) 32 = 927794 + 64 * m /\ MOD (29689408 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115974 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115974 + 8 * m) 8 = 14496 + m /\ MOD (115974 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231948 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231948 + 16 * m) 2 = 115974 + 8 * m /\ MOD (231948 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_2_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950065152 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 950065152 + 65536 * m + 32 * n + t" { exists "950065152 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950065152 + 65536 * m + 32 * n + t" { assumption }
  have back "950065152 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950065152 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29689536 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927798 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927798 + 64 * m) 4 = 231949 + 16 * m /\ MOD (927798 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57987 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57987 + 4 * m) 2 = 28993 + 2 * m /\ MOD (57987 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950065152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29689536 + 2048 * m + n) 32 = 927798 + 64 * m /\ MOD (29689536 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115974 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115974 + 8 * m) 8 = 14496 + m /\ MOD (115974 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231949 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231949 + 16 * m) 2 = 115974 + 8 * m /\ MOD (231949 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_2_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950069248 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 950069248 + 65536 * m + 32 * n + t" { exists "950069248 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950069248 + 65536 * m + 32 * n + t" { assumption }
  have back "950069248 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950069248 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29689664 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927802 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927802 + 64 * m) 4 = 231950 + 16 * m /\ MOD (927802 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57987 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57987 + 4 * m) 2 = 28993 + 2 * m /\ MOD (57987 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950069248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29689664 + 2048 * m + n) 32 = 927802 + 64 * m /\ MOD (29689664 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115975 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115975 + 8 * m) 8 = 14496 + m /\ MOD (115975 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231950 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231950 + 16 * m) 2 = 115975 + 8 * m /\ MOD (231950 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_2_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (950073344 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 950073344 + 65536 * m + 32 * n + t" { exists "950073344 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 950073344 + 65536 * m + 32 * n + t" { assumption }
  have back "950073344 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 950073344 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 453 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29689792 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 927806 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 226 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (927806 + 64 * m) 4 = 231951 + 16 * m /\ MOD (927806 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 57987 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (57987 + 4 * m) 2 = 28993 + 2 * m /\ MOD (57987 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 950073344 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29689792 + 2048 * m + n) 32 = 927806 + 64 * m /\ MOD (29689792 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14496 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14496 + m) 32 = 453 /\ MOD (14496 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 115975 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (115975 + 8 * m) 8 = 14496 + m /\ MOD (115975 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 231951 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (231951 + 16 * m) 2 = 115975 + 8 * m /\ MOD (231951 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954222592 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 954222592 + 65536 * m + 32 * n + t" { exists "954222592 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954222592 + 65536 * m + 32 * n + t" { assumption }
  have back "954222592 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954222592 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29819456 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931858 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14698496 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14698496 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14698496 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931858 + 64 * m) 4 = 232964 + 16 * m /\ MOD (931858 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58241 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58241 + 4 * m) 2 = 29120 + 2 * m /\ MOD (58241 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954222592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29819456 + 2048 * m + n) 32 = 931858 + 64 * m /\ MOD (29819456 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116482 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116482 + 8 * m) 8 = 14560 + m /\ MOD (116482 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232964 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232964 + 16 * m) 2 = 116482 + 8 * m /\ MOD (232964 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954226688 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 954226688 + 65536 * m + 32 * n + t" { exists "954226688 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954226688 + 65536 * m + 32 * n + t" { assumption }
  have back "954226688 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954226688 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29819584 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931862 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14702592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14702592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14702592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931862 + 64 * m) 4 = 232965 + 16 * m /\ MOD (931862 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58241 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58241 + 4 * m) 2 = 29120 + 2 * m /\ MOD (58241 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954226688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29819584 + 2048 * m + n) 32 = 931862 + 64 * m /\ MOD (29819584 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116482 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116482 + 8 * m) 8 = 14560 + m /\ MOD (116482 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232965 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232965 + 16 * m) 2 = 116482 + 8 * m /\ MOD (232965 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954230784 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 954230784 + 65536 * m + 32 * n + t" { exists "954230784 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954230784 + 65536 * m + 32 * n + t" { assumption }
  have back "954230784 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954230784 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29819712 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931866 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14706688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14706688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14706688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931866 + 64 * m) 4 = 232966 + 16 * m /\ MOD (931866 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58241 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58241 + 4 * m) 2 = 29120 + 2 * m /\ MOD (58241 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954230784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29819712 + 2048 * m + n) 32 = 931866 + 64 * m /\ MOD (29819712 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116483 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116483 + 8 * m) 8 = 14560 + m /\ MOD (116483 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232966 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232966 + 16 * m) 2 = 116483 + 8 * m /\ MOD (232966 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954234880 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 954234880 + 65536 * m + 32 * n + t" { exists "954234880 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954234880 + 65536 * m + 32 * n + t" { assumption }
  have back "954234880 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954234880 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29819840 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931870 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14710784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14710784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14710784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931870 + 64 * m) 4 = 232967 + 16 * m /\ MOD (931870 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58241 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58241 + 4 * m) 2 = 29120 + 2 * m /\ MOD (58241 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954234880 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29819840 + 2048 * m + n) 32 = 931870 + 64 * m /\ MOD (29819840 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116483 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116483 + 8 * m) 8 = 14560 + m /\ MOD (116483 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232967 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232967 + 16 * m) 2 = 116483 + 8 * m /\ MOD (232967 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954255360 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 954255360 + 65536 * m + 32 * n + t" { exists "954255360 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954255360 + 65536 * m + 32 * n + t" { assumption }
  have back "954255360 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954255360 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29820480 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931890 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14731264 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14731264 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14731264 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931890 + 64 * m) 4 = 232972 + 16 * m /\ MOD (931890 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58243 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58243 + 4 * m) 2 = 29121 + 2 * m /\ MOD (58243 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954255360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29820480 + 2048 * m + n) 32 = 931890 + 64 * m /\ MOD (29820480 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116486 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116486 + 8 * m) 8 = 14560 + m /\ MOD (116486 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232972 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232972 + 16 * m) 2 = 116486 + 8 * m /\ MOD (232972 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954259456 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 954259456 + 65536 * m + 32 * n + t" { exists "954259456 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954259456 + 65536 * m + 32 * n + t" { assumption }
  have back "954259456 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954259456 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29820608 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931894 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14735360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14735360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14735360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931894 + 64 * m) 4 = 232973 + 16 * m /\ MOD (931894 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58243 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58243 + 4 * m) 2 = 29121 + 2 * m /\ MOD (58243 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954259456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29820608 + 2048 * m + n) 32 = 931894 + 64 * m /\ MOD (29820608 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116486 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116486 + 8 * m) 8 = 14560 + m /\ MOD (116486 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232973 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232973 + 16 * m) 2 = 116486 + 8 * m /\ MOD (232973 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954263552 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 954263552 + 65536 * m + 32 * n + t" { exists "954263552 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954263552 + 65536 * m + 32 * n + t" { assumption }
  have back "954263552 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954263552 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29820736 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931898 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14739456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14739456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14739456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931898 + 64 * m) 4 = 232974 + 16 * m /\ MOD (931898 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58243 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58243 + 4 * m) 2 = 29121 + 2 * m /\ MOD (58243 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954263552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29820736 + 2048 * m + n) 32 = 931898 + 64 * m /\ MOD (29820736 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116487 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116487 + 8 * m) 8 = 14560 + m /\ MOD (116487 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232974 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232974 + 16 * m) 2 = 116487 + 8 * m /\ MOD (232974 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_0_3_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (954267648 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 954267648 + 65536 * m + 32 * n + t" { exists "954267648 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 954267648 + 65536 * m + 32 * n + t" { assumption }
  have back "954267648 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 954267648 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 455 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29820864 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 931902 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 227 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 56 /\ MOD (w) 16777216 = 14743552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 14743552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 113 /\ MOD (w) 8388608 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 28 /\ MOD (w) 33554432 = 14743552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (931902 + 64 * m) 4 = 232975 + 16 * m /\ MOD (931902 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 58243 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (58243 + 4 * m) 2 = 29121 + 2 * m /\ MOD (58243 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 954267648 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (29820864 + 2048 * m + n) 32 = 931902 + 64 * m /\ MOD (29820864 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 14560 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (14560 + m) 32 = 455 /\ MOD (14560 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 116487 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (116487 + 8 * m) 8 = 14560 + m /\ MOD (116487 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 232975 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (232975 + 16 * m) 2 = 116487 + 8 * m /\ MOD (232975 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015381504 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 2015381504 + 65536 * m + 32 * n + t" { exists "2015381504 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015381504 + 65536 * m + 32 * n + t" { assumption }
  have back "2015381504 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015381504 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62980672 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968146 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968146 + 64 * m) 4 = 492036 + 16 * m /\ MOD (1968146 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123009 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123009 + 4 * m) 2 = 61504 + 2 * m /\ MOD (123009 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941639680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62980672 + 2048 * m + n) 32 = 1968146 + 64 * m /\ MOD (62980672 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246018 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246018 + 8 * m) 8 = 30752 + m /\ MOD (246018 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492036 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492036 + 16 * m) 2 = 246018 + 8 * m /\ MOD (492036 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015385600 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 2015385600 + 65536 * m + 32 * n + t" { exists "2015385600 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015385600 + 65536 * m + 32 * n + t" { assumption }
  have back "2015385600 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015385600 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62980800 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968150 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968150 + 64 * m) 4 = 492037 + 16 * m /\ MOD (1968150 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123009 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123009 + 4 * m) 2 = 61504 + 2 * m /\ MOD (123009 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941643776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62980800 + 2048 * m + n) 32 = 1968150 + 64 * m /\ MOD (62980800 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246018 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246018 + 8 * m) 8 = 30752 + m /\ MOD (246018 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492037 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492037 + 16 * m) 2 = 246018 + 8 * m /\ MOD (492037 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015389696 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 2015389696 + 65536 * m + 32 * n + t" { exists "2015389696 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015389696 + 65536 * m + 32 * n + t" { assumption }
  have back "2015389696 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015389696 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62980928 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968154 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968154 + 64 * m) 4 = 492038 + 16 * m /\ MOD (1968154 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123009 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123009 + 4 * m) 2 = 61504 + 2 * m /\ MOD (123009 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941647872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62980928 + 2048 * m + n) 32 = 1968154 + 64 * m /\ MOD (62980928 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246019 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246019 + 8 * m) 8 = 30752 + m /\ MOD (246019 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492038 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492038 + 16 * m) 2 = 246019 + 8 * m /\ MOD (492038 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015393792 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 2015393792 + 65536 * m + 32 * n + t" { exists "2015393792 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015393792 + 65536 * m + 32 * n + t" { assumption }
  have back "2015393792 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015393792 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62981056 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968158 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968158 + 64 * m) 4 = 492039 + 16 * m /\ MOD (1968158 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123009 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123009 + 4 * m) 2 = 61504 + 2 * m /\ MOD (123009 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941651968 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62981056 + 2048 * m + n) 32 = 1968158 + 64 * m /\ MOD (62981056 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246019 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246019 + 8 * m) 8 = 30752 + m /\ MOD (246019 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492039 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492039 + 16 * m) 2 = 246019 + 8 * m /\ MOD (492039 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015414272 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 2015414272 + 65536 * m + 32 * n + t" { exists "2015414272 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015414272 + 65536 * m + 32 * n + t" { assumption }
  have back "2015414272 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015414272 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62981696 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968178 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968178 + 64 * m) 4 = 492044 + 16 * m /\ MOD (1968178 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123011 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123011 + 4 * m) 2 = 61505 + 2 * m /\ MOD (123011 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941672448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62981696 + 2048 * m + n) 32 = 1968178 + 64 * m /\ MOD (62981696 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246022 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246022 + 8 * m) 8 = 30752 + m /\ MOD (246022 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492044 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492044 + 16 * m) 2 = 246022 + 8 * m /\ MOD (492044 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015418368 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 2015418368 + 65536 * m + 32 * n + t" { exists "2015418368 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015418368 + 65536 * m + 32 * n + t" { assumption }
  have back "2015418368 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015418368 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62981824 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968182 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968182 + 64 * m) 4 = 492045 + 16 * m /\ MOD (1968182 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123011 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123011 + 4 * m) 2 = 61505 + 2 * m /\ MOD (123011 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941676544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62981824 + 2048 * m + n) 32 = 1968182 + 64 * m /\ MOD (62981824 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246022 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246022 + 8 * m) 8 = 30752 + m /\ MOD (246022 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492045 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492045 + 16 * m) 2 = 246022 + 8 * m /\ MOD (492045 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015422464 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 2015422464 + 65536 * m + 32 * n + t" { exists "2015422464 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015422464 + 65536 * m + 32 * n + t" { assumption }
  have back "2015422464 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015422464 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62981952 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968186 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968186 + 64 * m) 4 = 492046 + 16 * m /\ MOD (1968186 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123011 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123011 + 4 * m) 2 = 61505 + 2 * m /\ MOD (123011 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941680640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62981952 + 2048 * m + n) 32 = 1968186 + 64 * m /\ MOD (62981952 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246023 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246023 + 8 * m) 8 = 30752 + m /\ MOD (246023 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492046 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492046 + 16 * m) 2 = 246023 + 8 * m /\ MOD (492046 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_0_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2015426560 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 2015426560 + 65536 * m + 32 * n + t" { exists "2015426560 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2015426560 + 65536 * m + 32 * n + t" { assumption }
  have back "2015426560 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2015426560 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 961 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 62982080 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1968190 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 480 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1968190 + 64 * m) 4 = 492047 + 16 * m /\ MOD (1968190 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123011 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123011 + 4 * m) 2 = 61505 + 2 * m /\ MOD (123011 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 941684736 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (62982080 + 2048 * m + n) 32 = 1968190 + 64 * m /\ MOD (62982080 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30752 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30752 + m) 32 = 961 /\ MOD (30752 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246023 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246023 + 8 * m) 8 = 30752 + m /\ MOD (246023 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 492047 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (492047 + 16 * m) 2 = 246023 + 8 * m /\ MOD (492047 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019575808 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 2019575808 + 65536 * m + 32 * n + t" { exists "2019575808 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019575808 + 65536 * m + 32 * n + t" { assumption }
  have back "2019575808 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019575808 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63111744 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972242 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972242 + 64 * m) 4 = 493060 + 16 * m /\ MOD (1972242 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123265 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123265 + 4 * m) 2 = 61632 + 2 * m /\ MOD (123265 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945833984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63111744 + 2048 * m + n) 32 = 1972242 + 64 * m /\ MOD (63111744 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246530 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246530 + 8 * m) 8 = 30816 + m /\ MOD (246530 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493060 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493060 + 16 * m) 2 = 246530 + 8 * m /\ MOD (493060 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019579904 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 2019579904 + 65536 * m + 32 * n + t" { exists "2019579904 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019579904 + 65536 * m + 32 * n + t" { assumption }
  have back "2019579904 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019579904 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63111872 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972246 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972246 + 64 * m) 4 = 493061 + 16 * m /\ MOD (1972246 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123265 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123265 + 4 * m) 2 = 61632 + 2 * m /\ MOD (123265 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945838080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63111872 + 2048 * m + n) 32 = 1972246 + 64 * m /\ MOD (63111872 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246530 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246530 + 8 * m) 8 = 30816 + m /\ MOD (246530 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493061 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493061 + 16 * m) 2 = 246530 + 8 * m /\ MOD (493061 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019584000 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 2019584000 + 65536 * m + 32 * n + t" { exists "2019584000 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019584000 + 65536 * m + 32 * n + t" { assumption }
  have back "2019584000 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019584000 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63112000 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972250 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972250 + 64 * m) 4 = 493062 + 16 * m /\ MOD (1972250 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123265 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123265 + 4 * m) 2 = 61632 + 2 * m /\ MOD (123265 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945842176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63112000 + 2048 * m + n) 32 = 1972250 + 64 * m /\ MOD (63112000 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246531 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246531 + 8 * m) 8 = 30816 + m /\ MOD (246531 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493062 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493062 + 16 * m) 2 = 246531 + 8 * m /\ MOD (493062 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019588096 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 2019588096 + 65536 * m + 32 * n + t" { exists "2019588096 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019588096 + 65536 * m + 32 * n + t" { assumption }
  have back "2019588096 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019588096 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63112128 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972254 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972254 + 64 * m) 4 = 493063 + 16 * m /\ MOD (1972254 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123265 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123265 + 4 * m) 2 = 61632 + 2 * m /\ MOD (123265 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945846272 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63112128 + 2048 * m + n) 32 = 1972254 + 64 * m /\ MOD (63112128 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246531 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246531 + 8 * m) 8 = 30816 + m /\ MOD (246531 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493063 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493063 + 16 * m) 2 = 246531 + 8 * m /\ MOD (493063 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019608576 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 2019608576 + 65536 * m + 32 * n + t" { exists "2019608576 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019608576 + 65536 * m + 32 * n + t" { assumption }
  have back "2019608576 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019608576 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63112768 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972274 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972274 + 64 * m) 4 = 493068 + 16 * m /\ MOD (1972274 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123267 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123267 + 4 * m) 2 = 61633 + 2 * m /\ MOD (123267 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945866752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63112768 + 2048 * m + n) 32 = 1972274 + 64 * m /\ MOD (63112768 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246534 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246534 + 8 * m) 8 = 30816 + m /\ MOD (246534 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493068 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493068 + 16 * m) 2 = 246534 + 8 * m /\ MOD (493068 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019612672 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 2019612672 + 65536 * m + 32 * n + t" { exists "2019612672 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019612672 + 65536 * m + 32 * n + t" { assumption }
  have back "2019612672 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019612672 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63112896 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972278 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972278 + 64 * m) 4 = 493069 + 16 * m /\ MOD (1972278 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123267 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123267 + 4 * m) 2 = 61633 + 2 * m /\ MOD (123267 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945870848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63112896 + 2048 * m + n) 32 = 1972278 + 64 * m /\ MOD (63112896 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246534 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246534 + 8 * m) 8 = 30816 + m /\ MOD (246534 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493069 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493069 + 16 * m) 2 = 246534 + 8 * m /\ MOD (493069 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019616768 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 2019616768 + 65536 * m + 32 * n + t" { exists "2019616768 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019616768 + 65536 * m + 32 * n + t" { assumption }
  have back "2019616768 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019616768 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63113024 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972282 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972282 + 64 * m) 4 = 493070 + 16 * m /\ MOD (1972282 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123267 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123267 + 4 * m) 2 = 61633 + 2 * m /\ MOD (123267 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945874944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63113024 + 2048 * m + n) 32 = 1972282 + 64 * m /\ MOD (63113024 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246535 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246535 + 8 * m) 8 = 30816 + m /\ MOD (246535 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493070 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493070 + 16 * m) 2 = 246535 + 8 * m /\ MOD (493070 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_1_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2019620864 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 2019620864 + 65536 * m + 32 * n + t" { exists "2019620864 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2019620864 + 65536 * m + 32 * n + t" { assumption }
  have back "2019620864 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2019620864 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 963 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63113152 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1972286 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 481 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 240 /\ MOD (w) 8388608 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1972286 + 64 * m) 4 = 493071 + 16 * m /\ MOD (1972286 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123267 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123267 + 4 * m) 2 = 61633 + 2 * m /\ MOD (123267 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 945879040 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63113152 + 2048 * m + n) 32 = 1972286 + 64 * m /\ MOD (63113152 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30816 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30816 + m) 32 = 963 /\ MOD (30816 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 246535 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (246535 + 8 * m) 8 = 30816 + m /\ MOD (246535 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 493071 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (493071 + 16 * m) 2 = 246535 + 8 * m /\ MOD (493071 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023770112 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 2023770112 + 65536 * m + 32 * n + t" { exists "2023770112 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023770112 + 65536 * m + 32 * n + t" { assumption }
  have back "2023770112 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023770112 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63242816 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976338 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976338 + 64 * m) 4 = 494084 + 16 * m /\ MOD (1976338 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123521 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123521 + 4 * m) 2 = 61760 + 2 * m /\ MOD (123521 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950028288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63242816 + 2048 * m + n) 32 = 1976338 + 64 * m /\ MOD (63242816 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247042 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247042 + 8 * m) 8 = 30880 + m /\ MOD (247042 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494084 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494084 + 16 * m) 2 = 247042 + 8 * m /\ MOD (494084 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023774208 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 2023774208 + 65536 * m + 32 * n + t" { exists "2023774208 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023774208 + 65536 * m + 32 * n + t" { assumption }
  have back "2023774208 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023774208 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63242944 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976342 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976342 + 64 * m) 4 = 494085 + 16 * m /\ MOD (1976342 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123521 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123521 + 4 * m) 2 = 61760 + 2 * m /\ MOD (123521 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950032384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63242944 + 2048 * m + n) 32 = 1976342 + 64 * m /\ MOD (63242944 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247042 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247042 + 8 * m) 8 = 30880 + m /\ MOD (247042 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494085 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494085 + 16 * m) 2 = 247042 + 8 * m /\ MOD (494085 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023778304 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 2023778304 + 65536 * m + 32 * n + t" { exists "2023778304 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023778304 + 65536 * m + 32 * n + t" { assumption }
  have back "2023778304 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023778304 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63243072 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976346 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976346 + 64 * m) 4 = 494086 + 16 * m /\ MOD (1976346 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123521 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123521 + 4 * m) 2 = 61760 + 2 * m /\ MOD (123521 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950036480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63243072 + 2048 * m + n) 32 = 1976346 + 64 * m /\ MOD (63243072 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247043 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247043 + 8 * m) 8 = 30880 + m /\ MOD (247043 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494086 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494086 + 16 * m) 2 = 247043 + 8 * m /\ MOD (494086 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023782400 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 2023782400 + 65536 * m + 32 * n + t" { exists "2023782400 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023782400 + 65536 * m + 32 * n + t" { assumption }
  have back "2023782400 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023782400 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63243200 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976350 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976350 + 64 * m) 4 = 494087 + 16 * m /\ MOD (1976350 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123521 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123521 + 4 * m) 2 = 61760 + 2 * m /\ MOD (123521 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950040576 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63243200 + 2048 * m + n) 32 = 1976350 + 64 * m /\ MOD (63243200 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247043 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247043 + 8 * m) 8 = 30880 + m /\ MOD (247043 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494087 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494087 + 16 * m) 2 = 247043 + 8 * m /\ MOD (494087 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023802880 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 2023802880 + 65536 * m + 32 * n + t" { exists "2023802880 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023802880 + 65536 * m + 32 * n + t" { assumption }
  have back "2023802880 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023802880 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63243840 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976370 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976370 + 64 * m) 4 = 494092 + 16 * m /\ MOD (1976370 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123523 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123523 + 4 * m) 2 = 61761 + 2 * m /\ MOD (123523 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950061056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63243840 + 2048 * m + n) 32 = 1976370 + 64 * m /\ MOD (63243840 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247046 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247046 + 8 * m) 8 = 30880 + m /\ MOD (247046 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494092 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494092 + 16 * m) 2 = 247046 + 8 * m /\ MOD (494092 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023806976 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 2023806976 + 65536 * m + 32 * n + t" { exists "2023806976 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023806976 + 65536 * m + 32 * n + t" { assumption }
  have back "2023806976 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023806976 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63243968 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976374 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976374 + 64 * m) 4 = 494093 + 16 * m /\ MOD (1976374 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123523 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123523 + 4 * m) 2 = 61761 + 2 * m /\ MOD (123523 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950065152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63243968 + 2048 * m + n) 32 = 1976374 + 64 * m /\ MOD (63243968 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247046 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247046 + 8 * m) 8 = 30880 + m /\ MOD (247046 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494093 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494093 + 16 * m) 2 = 247046 + 8 * m /\ MOD (494093 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023811072 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 2023811072 + 65536 * m + 32 * n + t" { exists "2023811072 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023811072 + 65536 * m + 32 * n + t" { assumption }
  have back "2023811072 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023811072 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63244096 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976378 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976378 + 64 * m) 4 = 494094 + 16 * m /\ MOD (1976378 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123523 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123523 + 4 * m) 2 = 61761 + 2 * m /\ MOD (123523 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950069248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63244096 + 2048 * m + n) 32 = 1976378 + 64 * m /\ MOD (63244096 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247047 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247047 + 8 * m) 8 = 30880 + m /\ MOD (247047 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494094 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494094 + 16 * m) 2 = 247047 + 8 * m /\ MOD (494094 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_2_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2023815168 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 2023815168 + 65536 * m + 32 * n + t" { exists "2023815168 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2023815168 + 65536 * m + 32 * n + t" { assumption }
  have back "2023815168 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2023815168 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 965 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63244224 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1976382 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 482 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1976382 + 64 * m) 4 = 494095 + 16 * m /\ MOD (1976382 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123523 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123523 + 4 * m) 2 = 61761 + 2 * m /\ MOD (123523 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 950073344 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63244224 + 2048 * m + n) 32 = 1976382 + 64 * m /\ MOD (63244224 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30880 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30880 + m) 32 = 965 /\ MOD (30880 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247047 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247047 + 8 * m) 8 = 30880 + m /\ MOD (247047 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 494095 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (494095 + 16 * m) 2 = 247047 + 8 * m /\ MOD (494095 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2027964416 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 2027964416 + 65536 * m + 32 * n + t" { exists "2027964416 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2027964416 + 65536 * m + 32 * n + t" { assumption }
  have back "2027964416 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2027964416 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63373888 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980434 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14698496 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14698496 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14698496 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980434 + 64 * m) 4 = 495108 + 16 * m /\ MOD (1980434 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123777 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123777 + 4 * m) 2 = 61888 + 2 * m /\ MOD (123777 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954222592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63373888 + 2048 * m + n) 32 = 1980434 + 64 * m /\ MOD (63373888 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247554 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247554 + 8 * m) 8 = 30944 + m /\ MOD (247554 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495108 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495108 + 16 * m) 2 = 247554 + 8 * m /\ MOD (495108 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2027968512 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 2027968512 + 65536 * m + 32 * n + t" { exists "2027968512 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2027968512 + 65536 * m + 32 * n + t" { assumption }
  have back "2027968512 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2027968512 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63374016 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980438 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14702592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14702592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14702592 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980438 + 64 * m) 4 = 495109 + 16 * m /\ MOD (1980438 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123777 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123777 + 4 * m) 2 = 61888 + 2 * m /\ MOD (123777 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954226688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63374016 + 2048 * m + n) 32 = 1980438 + 64 * m /\ MOD (63374016 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247554 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247554 + 8 * m) 8 = 30944 + m /\ MOD (247554 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495109 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495109 + 16 * m) 2 = 247554 + 8 * m /\ MOD (495109 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2027972608 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 2027972608 + 65536 * m + 32 * n + t" { exists "2027972608 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2027972608 + 65536 * m + 32 * n + t" { assumption }
  have back "2027972608 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2027972608 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63374144 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980442 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14706688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14706688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14706688 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980442 + 64 * m) 4 = 495110 + 16 * m /\ MOD (1980442 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123777 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123777 + 4 * m) 2 = 61888 + 2 * m /\ MOD (123777 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954230784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63374144 + 2048 * m + n) 32 = 1980442 + 64 * m /\ MOD (63374144 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247555 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247555 + 8 * m) 8 = 30944 + m /\ MOD (247555 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495110 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495110 + 16 * m) 2 = 247555 + 8 * m /\ MOD (495110 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2027976704 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 2027976704 + 65536 * m + 32 * n + t" { exists "2027976704 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2027976704 + 65536 * m + 32 * n + t" { assumption }
  have back "2027976704 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2027976704 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63374272 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980446 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14710784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14710784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14710784 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980446 + 64 * m) 4 = 495111 + 16 * m /\ MOD (1980446 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123777 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123777 + 4 * m) 2 = 61888 + 2 * m /\ MOD (123777 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954234880 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63374272 + 2048 * m + n) 32 = 1980446 + 64 * m /\ MOD (63374272 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247555 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247555 + 8 * m) 8 = 30944 + m /\ MOD (247555 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495111 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495111 + 16 * m) 2 = 247555 + 8 * m /\ MOD (495111 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2027997184 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 2027997184 + 65536 * m + 32 * n + t" { exists "2027997184 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2027997184 + 65536 * m + 32 * n + t" { assumption }
  have back "2027997184 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2027997184 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63374912 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980466 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14731264 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14731264 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14731264 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980466 + 64 * m) 4 = 495116 + 16 * m /\ MOD (1980466 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123779 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123779 + 4 * m) 2 = 61889 + 2 * m /\ MOD (123779 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954255360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63374912 + 2048 * m + n) 32 = 1980466 + 64 * m /\ MOD (63374912 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247558 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247558 + 8 * m) 8 = 30944 + m /\ MOD (247558 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495116 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495116 + 16 * m) 2 = 247558 + 8 * m /\ MOD (495116 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2028001280 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 2028001280 + 65536 * m + 32 * n + t" { exists "2028001280 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2028001280 + 65536 * m + 32 * n + t" { assumption }
  have back "2028001280 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2028001280 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63375040 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980470 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14735360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14735360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14735360 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980470 + 64 * m) 4 = 495117 + 16 * m /\ MOD (1980470 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123779 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123779 + 4 * m) 2 = 61889 + 2 * m /\ MOD (123779 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954259456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63375040 + 2048 * m + n) 32 = 1980470 + 64 * m /\ MOD (63375040 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247558 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247558 + 8 * m) 8 = 30944 + m /\ MOD (247558 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495117 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495117 + 16 * m) 2 = 247558 + 8 * m /\ MOD (495117 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2028005376 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 2028005376 + 65536 * m + 32 * n + t" { exists "2028005376 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2028005376 + 65536 * m + 32 * n + t" { assumption }
  have back "2028005376 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2028005376 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63375168 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980474 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14739456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14739456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14739456 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980474 + 64 * m) 4 = 495118 + 16 * m /\ MOD (1980474 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123779 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123779 + 4 * m) 2 = 61889 + 2 * m /\ MOD (123779 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954263552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63375168 + 2048 * m + n) 32 = 1980474 + 64 * m /\ MOD (63375168 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247559 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247559 + 8 * m) 8 = 30944 + m /\ MOD (247559 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495118 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495118 + 16 * m) 2 = 247559 + 8 * m /\ MOD (495118 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_1_3_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (2028009472 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 2028009472 + 65536 * m + 32 * n + t" { exists "2028009472 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 2028009472 + 65536 * m + 32 * n + t" { assumption }
  have back "2028009472 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2028009472 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 967 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63375296 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1980478 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 483 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 120 /\ MOD (w) 16777216 = 14743552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 14743552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 241 /\ MOD (w) 8388608 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 60 /\ MOD (w) 33554432 = 14743552 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (1980478 + 64 * m) 4 = 495119 + 16 * m /\ MOD (1980478 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 123779 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (123779 + 4 * m) 2 = 61889 + 2 * m /\ MOD (123779 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 954267648 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (63375296 + 2048 * m + n) 32 = 1980478 + 64 * m /\ MOD (63375296 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 30944 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (30944 + m) 32 = 967 /\ MOD (30944 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 247559 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (247559 + 8 * m) 8 = 30944 + m /\ MOD (247559 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 495119 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (495119 + 16 * m) 2 = 247559 + 8 * m /\ MOD (495119 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089123328 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 3089123328 + 65536 * m + 32 * n + t" { exists "3089123328 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089123328 + 65536 * m + 32 * n + t" { assumption }
  have back "3089123328 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089123328 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96535104 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016722 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016722 + 64 * m) 4 = 754180 + 16 * m /\ MOD (3016722 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188545 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188545 + 4 * m) 2 = 94272 + 2 * m /\ MOD (188545 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941639680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96535104 + 2048 * m + n) 32 = 3016722 + 64 * m /\ MOD (96535104 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377090 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377090 + 8 * m) 8 = 47136 + m /\ MOD (377090 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754180 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754180 + 16 * m) 2 = 377090 + 8 * m /\ MOD (754180 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089127424 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 3089127424 + 65536 * m + 32 * n + t" { exists "3089127424 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089127424 + 65536 * m + 32 * n + t" { assumption }
  have back "3089127424 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089127424 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96535232 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016726 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016726 + 64 * m) 4 = 754181 + 16 * m /\ MOD (3016726 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188545 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188545 + 4 * m) 2 = 94272 + 2 * m /\ MOD (188545 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941643776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96535232 + 2048 * m + n) 32 = 3016726 + 64 * m /\ MOD (96535232 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377090 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377090 + 8 * m) 8 = 47136 + m /\ MOD (377090 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754181 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754181 + 16 * m) 2 = 377090 + 8 * m /\ MOD (754181 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089131520 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 3089131520 + 65536 * m + 32 * n + t" { exists "3089131520 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089131520 + 65536 * m + 32 * n + t" { assumption }
  have back "3089131520 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089131520 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96535360 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016730 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016730 + 64 * m) 4 = 754182 + 16 * m /\ MOD (3016730 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188545 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188545 + 4 * m) 2 = 94272 + 2 * m /\ MOD (188545 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941647872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96535360 + 2048 * m + n) 32 = 3016730 + 64 * m /\ MOD (96535360 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377091 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377091 + 8 * m) 8 = 47136 + m /\ MOD (377091 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754182 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754182 + 16 * m) 2 = 377091 + 8 * m /\ MOD (754182 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089135616 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 3089135616 + 65536 * m + 32 * n + t" { exists "3089135616 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089135616 + 65536 * m + 32 * n + t" { assumption }
  have back "3089135616 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089135616 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96535488 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016734 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016734 + 64 * m) 4 = 754183 + 16 * m /\ MOD (3016734 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188545 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188545 + 4 * m) 2 = 94272 + 2 * m /\ MOD (188545 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941651968 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96535488 + 2048 * m + n) 32 = 3016734 + 64 * m /\ MOD (96535488 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377091 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377091 + 8 * m) 8 = 47136 + m /\ MOD (377091 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754183 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754183 + 16 * m) 2 = 377091 + 8 * m /\ MOD (754183 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089156096 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 3089156096 + 65536 * m + 32 * n + t" { exists "3089156096 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089156096 + 65536 * m + 32 * n + t" { assumption }
  have back "3089156096 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089156096 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96536128 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016754 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016754 + 64 * m) 4 = 754188 + 16 * m /\ MOD (3016754 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188547 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188547 + 4 * m) 2 = 94273 + 2 * m /\ MOD (188547 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941672448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96536128 + 2048 * m + n) 32 = 3016754 + 64 * m /\ MOD (96536128 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377094 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377094 + 8 * m) 8 = 47136 + m /\ MOD (377094 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754188 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754188 + 16 * m) 2 = 377094 + 8 * m /\ MOD (754188 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089160192 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 3089160192 + 65536 * m + 32 * n + t" { exists "3089160192 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089160192 + 65536 * m + 32 * n + t" { assumption }
  have back "3089160192 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089160192 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96536256 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016758 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016758 + 64 * m) 4 = 754189 + 16 * m /\ MOD (3016758 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188547 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188547 + 4 * m) 2 = 94273 + 2 * m /\ MOD (188547 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941676544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96536256 + 2048 * m + n) 32 = 3016758 + 64 * m /\ MOD (96536256 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377094 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377094 + 8 * m) 8 = 47136 + m /\ MOD (377094 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754189 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754189 + 16 * m) 2 = 377094 + 8 * m /\ MOD (754189 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089164288 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 3089164288 + 65536 * m + 32 * n + t" { exists "3089164288 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089164288 + 65536 * m + 32 * n + t" { assumption }
  have back "3089164288 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089164288 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96536384 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016762 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016762 + 64 * m) 4 = 754190 + 16 * m /\ MOD (3016762 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188547 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188547 + 4 * m) 2 = 94273 + 2 * m /\ MOD (188547 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941680640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96536384 + 2048 * m + n) 32 = 3016762 + 64 * m /\ MOD (96536384 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377095 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377095 + 8 * m) 8 = 47136 + m /\ MOD (377095 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754190 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754190 + 16 * m) 2 = 377095 + 8 * m /\ MOD (754190 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_0_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3089168384 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 3089168384 + 65536 * m + 32 * n + t" { exists "3089168384 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3089168384 + 65536 * m + 32 * n + t" { assumption }
  have back "3089168384 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3089168384 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1473 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96536512 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3016766 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 736 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3016766 + 64 * m) 4 = 754191 + 16 * m /\ MOD (3016766 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188547 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188547 + 4 * m) 2 = 94273 + 2 * m /\ MOD (188547 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 941684736 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96536512 + 2048 * m + n) 32 = 3016766 + 64 * m /\ MOD (96536512 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47136 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47136 + m) 32 = 1473 /\ MOD (47136 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377095 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377095 + 8 * m) 8 = 47136 + m /\ MOD (377095 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 754191 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (754191 + 16 * m) 2 = 377095 + 8 * m /\ MOD (754191 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093317632 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 3093317632 + 65536 * m + 32 * n + t" { exists "3093317632 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093317632 + 65536 * m + 32 * n + t" { assumption }
  have back "3093317632 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093317632 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96666176 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020818 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020818 + 64 * m) 4 = 755204 + 16 * m /\ MOD (3020818 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188801 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188801 + 4 * m) 2 = 94400 + 2 * m /\ MOD (188801 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945833984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96666176 + 2048 * m + n) 32 = 3020818 + 64 * m /\ MOD (96666176 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377602 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377602 + 8 * m) 8 = 47200 + m /\ MOD (377602 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755204 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755204 + 16 * m) 2 = 377602 + 8 * m /\ MOD (755204 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093321728 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 3093321728 + 65536 * m + 32 * n + t" { exists "3093321728 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093321728 + 65536 * m + 32 * n + t" { assumption }
  have back "3093321728 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093321728 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96666304 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020822 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020822 + 64 * m) 4 = 755205 + 16 * m /\ MOD (3020822 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188801 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188801 + 4 * m) 2 = 94400 + 2 * m /\ MOD (188801 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945838080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96666304 + 2048 * m + n) 32 = 3020822 + 64 * m /\ MOD (96666304 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377602 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377602 + 8 * m) 8 = 47200 + m /\ MOD (377602 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755205 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755205 + 16 * m) 2 = 377602 + 8 * m /\ MOD (755205 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093325824 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 3093325824 + 65536 * m + 32 * n + t" { exists "3093325824 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093325824 + 65536 * m + 32 * n + t" { assumption }
  have back "3093325824 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093325824 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96666432 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020826 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020826 + 64 * m) 4 = 755206 + 16 * m /\ MOD (3020826 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188801 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188801 + 4 * m) 2 = 94400 + 2 * m /\ MOD (188801 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945842176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96666432 + 2048 * m + n) 32 = 3020826 + 64 * m /\ MOD (96666432 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377603 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377603 + 8 * m) 8 = 47200 + m /\ MOD (377603 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755206 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755206 + 16 * m) 2 = 377603 + 8 * m /\ MOD (755206 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093329920 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 3093329920 + 65536 * m + 32 * n + t" { exists "3093329920 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093329920 + 65536 * m + 32 * n + t" { assumption }
  have back "3093329920 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093329920 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96666560 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020830 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6322176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020830 + 64 * m) 4 = 755207 + 16 * m /\ MOD (3020830 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188801 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188801 + 4 * m) 2 = 94400 + 2 * m /\ MOD (188801 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945846272 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96666560 + 2048 * m + n) 32 = 3020830 + 64 * m /\ MOD (96666560 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377603 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377603 + 8 * m) 8 = 47200 + m /\ MOD (377603 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755207 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755207 + 16 * m) 2 = 377603 + 8 * m /\ MOD (755207 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093350400 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 3093350400 + 65536 * m + 32 * n + t" { exists "3093350400 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093350400 + 65536 * m + 32 * n + t" { assumption }
  have back "3093350400 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093350400 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96667200 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020850 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020850 + 64 * m) 4 = 755212 + 16 * m /\ MOD (3020850 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188803 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188803 + 4 * m) 2 = 94401 + 2 * m /\ MOD (188803 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945866752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96667200 + 2048 * m + n) 32 = 3020850 + 64 * m /\ MOD (96667200 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377606 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377606 + 8 * m) 8 = 47200 + m /\ MOD (377606 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755212 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755212 + 16 * m) 2 = 377606 + 8 * m /\ MOD (755212 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093354496 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 3093354496 + 65536 * m + 32 * n + t" { exists "3093354496 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093354496 + 65536 * m + 32 * n + t" { assumption }
  have back "3093354496 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093354496 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96667328 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020854 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020854 + 64 * m) 4 = 755213 + 16 * m /\ MOD (3020854 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188803 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188803 + 4 * m) 2 = 94401 + 2 * m /\ MOD (188803 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945870848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96667328 + 2048 * m + n) 32 = 3020854 + 64 * m /\ MOD (96667328 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377606 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377606 + 8 * m) 8 = 47200 + m /\ MOD (377606 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755213 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755213 + 16 * m) 2 = 377606 + 8 * m /\ MOD (755213 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093358592 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 3093358592 + 65536 * m + 32 * n + t" { exists "3093358592 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093358592 + 65536 * m + 32 * n + t" { assumption }
  have back "3093358592 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093358592 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96667456 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020858 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020858 + 64 * m) 4 = 755214 + 16 * m /\ MOD (3020858 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188803 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188803 + 4 * m) 2 = 94401 + 2 * m /\ MOD (188803 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945874944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96667456 + 2048 * m + n) 32 = 3020858 + 64 * m /\ MOD (96667456 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377607 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377607 + 8 * m) 8 = 47200 + m /\ MOD (377607 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755214 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755214 + 16 * m) 2 = 377607 + 8 * m /\ MOD (755214 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_1_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3093362688 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 3093362688 + 65536 * m + 32 * n + t" { exists "3093362688 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3093362688 + 65536 * m + 32 * n + t" { assumption }
  have back "3093362688 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3093362688 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1475 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96667584 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3020862 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 737 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 368 /\ MOD (w) 8388608 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3020862 + 64 * m) 4 = 755215 + 16 * m /\ MOD (3020862 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 188803 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (188803 + 4 * m) 2 = 94401 + 2 * m /\ MOD (188803 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 945879040 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96667584 + 2048 * m + n) 32 = 3020862 + 64 * m /\ MOD (96667584 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47200 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47200 + m) 32 = 1475 /\ MOD (47200 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 377607 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (377607 + 8 * m) 8 = 47200 + m /\ MOD (377607 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 755215 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (755215 + 16 * m) 2 = 377607 + 8 * m /\ MOD (755215 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097511936 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 3097511936 + 65536 * m + 32 * n + t" { exists "3097511936 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097511936 + 65536 * m + 32 * n + t" { assumption }
  have back "3097511936 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097511936 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96797248 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024914 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10504192 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024914 + 64 * m) 4 = 756228 + 16 * m /\ MOD (3024914 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189057 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189057 + 4 * m) 2 = 94528 + 2 * m /\ MOD (189057 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950028288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96797248 + 2048 * m + n) 32 = 3024914 + 64 * m /\ MOD (96797248 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378114 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378114 + 8 * m) 8 = 47264 + m /\ MOD (378114 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756228 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756228 + 16 * m) 2 = 378114 + 8 * m /\ MOD (756228 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097516032 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 3097516032 + 65536 * m + 32 * n + t" { exists "3097516032 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097516032 + 65536 * m + 32 * n + t" { assumption }
  have back "3097516032 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097516032 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96797376 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024918 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10508288 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024918 + 64 * m) 4 = 756229 + 16 * m /\ MOD (3024918 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189057 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189057 + 4 * m) 2 = 94528 + 2 * m /\ MOD (189057 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950032384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96797376 + 2048 * m + n) 32 = 3024918 + 64 * m /\ MOD (96797376 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378114 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378114 + 8 * m) 8 = 47264 + m /\ MOD (378114 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756229 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756229 + 16 * m) 2 = 378114 + 8 * m /\ MOD (756229 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097520128 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 3097520128 + 65536 * m + 32 * n + t" { exists "3097520128 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097520128 + 65536 * m + 32 * n + t" { assumption }
  have back "3097520128 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097520128 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96797504 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024922 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10512384 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024922 + 64 * m) 4 = 756230 + 16 * m /\ MOD (3024922 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189057 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189057 + 4 * m) 2 = 94528 + 2 * m /\ MOD (189057 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950036480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96797504 + 2048 * m + n) 32 = 3024922 + 64 * m /\ MOD (96797504 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378115 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378115 + 8 * m) 8 = 47264 + m /\ MOD (378115 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756230 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756230 + 16 * m) 2 = 378115 + 8 * m /\ MOD (756230 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_3_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097524224 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (3) (1))
proof
  intro
  obtain "?w. w = 3097524224 + 65536 * m + 32 * n + t" { exists "3097524224 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097524224 + 65536 * m + 32 * n + t" { assumption }
  have back "3097524224 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097524224 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 30720 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96797632 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024926 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2127872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10516480 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024926 + 64 * m) 4 = 756231 + 16 * m /\ MOD (3024926 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189057 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189057 + 4 * m) 2 = 94528 + 2 * m /\ MOD (189057 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950040576 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96797632 + 2048 * m + n) 32 = 3024926 + 64 * m /\ MOD (96797632 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 30720 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378115 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378115 + 8 * m) 8 = 47264 + m /\ MOD (378115 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756231 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756231 + 16 * m) 2 = 378115 + 8 * m /\ MOD (756231 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097544704 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 3097544704 + 65536 * m + 32 * n + t" { exists "3097544704 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097544704 + 65536 * m + 32 * n + t" { assumption }
  have back "3097544704 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097544704 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96798272 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024946 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10536960 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024946 + 64 * m) 4 = 756236 + 16 * m /\ MOD (3024946 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189059 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189059 + 4 * m) 2 = 94529 + 2 * m /\ MOD (189059 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950061056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96798272 + 2048 * m + n) 32 = 3024946 + 64 * m /\ MOD (96798272 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378118 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378118 + 8 * m) 8 = 47264 + m /\ MOD (378118 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756236 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756236 + 16 * m) 2 = 378118 + 8 * m /\ MOD (756236 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097548800 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 3097548800 + 65536 * m + 32 * n + t" { exists "3097548800 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097548800 + 65536 * m + 32 * n + t" { assumption }
  have back "3097548800 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097548800 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96798400 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024950 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10541056 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024950 + 64 * m) 4 = 756237 + 16 * m /\ MOD (3024950 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189059 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189059 + 4 * m) 2 = 94529 + 2 * m /\ MOD (189059 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950065152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96798400 + 2048 * m + n) 32 = 3024950 + 64 * m /\ MOD (96798400 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378118 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378118 + 8 * m) 8 = 47264 + m /\ MOD (378118 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756237 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756237 + 16 * m) 2 = 378118 + 8 * m /\ MOD (756237 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097552896 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 3097552896 + 65536 * m + 32 * n + t" { exists "3097552896 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097552896 + 65536 * m + 32 * n + t" { assumption }
  have back "3097552896 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097552896 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96798528 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024954 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10545152 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024954 + 64 * m) 4 = 756238 + 16 * m /\ MOD (3024954 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189059 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189059 + 4 * m) 2 = 94529 + 2 * m /\ MOD (189059 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950069248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96798528 + 2048 * m + n) 32 = 3024954 + 64 * m /\ MOD (96798528 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378119 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378119 + 8 * m) 8 = 47264 + m /\ MOD (378119 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756238 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756238 + 16 * m) 2 = 378119 + 8 * m /\ MOD (756238 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_2_2_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (3097556992 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 3097556992 + 65536 * m + 32 * n + t" { exists "3097556992 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 3097556992 + 65536 * m + 32 * n + t" { assumption }
  have back "3097556992 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3097556992 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1477 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 96798656 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3024958 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 738 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 184 /\ MOD (w) 16777216 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 369 /\ MOD (w) 8388608 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 33554432 = 92 /\ MOD (w) 33554432 = 10549248 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (3024958 + 64 * m) 4 = 756239 + 16 * m /\ MOD (3024958 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 16384 = 189059 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v10 "DIV (189059 + 4 * m) 2 = 94529 + 2 * m /\ MOD (189059 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 950073344 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (96798656 + 2048 * m + n) 32 = 3024958 + 64 * m /\ MOD (96798656 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 47264 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v14 "DIV (47264 + m) 32 = 1477 /\ MOD (47264 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 8192 = 378119 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v16 "DIV (378119 + 8 * m) 8 = 47264 + m /\ MOD (378119 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 756239 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v18 "DIV (756239 + 16 * m) 2 = 378119 + 8 * m /\ MOD (756239 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ldsr_3_0_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4162865152 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 4162865152 + 65536 * m + 32 * n + t" { exists "4162865152 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4162865152 + 65536 * m + 32 * n + t" { assumption }
  have back "4162865152 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4162865152 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130089536 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065298 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4065298 + 64 * m) 64 = 63520 + m /\ MOD (4065298 + 64 * m) 64 = 18" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4065298 + 64 * m) 4 = 1016324 + 16 * m /\ MOD (4065298 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254081 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254081 + 4 * m) 2 = 127040 + 2 * m /\ MOD (254081 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 941639680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130089536 + 2048 * m + n) 32 = 4065298 + 64 * m /\ MOD (130089536 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508162 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508162 + 8 * m) 8 = 63520 + m /\ MOD (508162 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1016324 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1016324 + 16 * m) 2 = 508162 + 8 * m /\ MOD (1016324 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_0_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4162869248 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 4162869248 + 65536 * m + 32 * n + t" { exists "4162869248 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4162869248 + 65536 * m + 32 * n + t" { assumption }
  have back "4162869248 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4162869248 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130089664 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065302 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4065302 + 64 * m) 64 = 63520 + m /\ MOD (4065302 + 64 * m) 64 = 22" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4065302 + 64 * m) 4 = 1016325 + 16 * m /\ MOD (4065302 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254081 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254081 + 4 * m) 2 = 127040 + 2 * m /\ MOD (254081 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 941643776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130089664 + 2048 * m + n) 32 = 4065302 + 64 * m /\ MOD (130089664 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508162 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508162 + 8 * m) 8 = 63520 + m /\ MOD (508162 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1016325 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1016325 + 16 * m) 2 = 508162 + 8 * m /\ MOD (1016325 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_0_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4162873344 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 4162873344 + 65536 * m + 32 * n + t" { exists "4162873344 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4162873344 + 65536 * m + 32 * n + t" { assumption }
  have back "4162873344 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4162873344 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130089792 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065306 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4065306 + 64 * m) 64 = 63520 + m /\ MOD (4065306 + 64 * m) 64 = 26" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4065306 + 64 * m) 4 = 1016326 + 16 * m /\ MOD (4065306 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254081 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254081 + 4 * m) 2 = 127040 + 2 * m /\ MOD (254081 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 941647872 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130089792 + 2048 * m + n) 32 = 4065306 + 64 * m /\ MOD (130089792 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508163 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508163 + 8 * m) 8 = 63520 + m /\ MOD (508163 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1016326 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1016326 + 16 * m) 2 = 508163 + 8 * m /\ MOD (1016326 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_0_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4162897920 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 4162897920 + 65536 * m + 32 * n + t" { exists "4162897920 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4162897920 + 65536 * m + 32 * n + t" { assumption }
  have back "4162897920 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4162897920 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130090560 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065330 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4065330 + 64 * m) 64 = 63520 + m /\ MOD (4065330 + 64 * m) 64 = 50" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4065330 + 64 * m) 4 = 1016332 + 16 * m /\ MOD (4065330 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254083 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254083 + 4 * m) 2 = 127041 + 2 * m /\ MOD (254083 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 941672448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130090560 + 2048 * m + n) 32 = 4065330 + 64 * m /\ MOD (130090560 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508166 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508166 + 8 * m) 8 = 63520 + m /\ MOD (508166 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1016332 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1016332 + 16 * m) 2 = 508166 + 8 * m /\ MOD (1016332 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_0_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4162902016 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 4162902016 + 65536 * m + 32 * n + t" { exists "4162902016 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4162902016 + 65536 * m + 32 * n + t" { assumption }
  have back "4162902016 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4162902016 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130090688 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065334 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4065334 + 64 * m) 64 = 63520 + m /\ MOD (4065334 + 64 * m) 64 = 54" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4065334 + 64 * m) 4 = 1016333 + 16 * m /\ MOD (4065334 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254083 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254083 + 4 * m) 2 = 127041 + 2 * m /\ MOD (254083 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 941676544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130090688 + 2048 * m + n) 32 = 4065334 + 64 * m /\ MOD (130090688 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508166 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508166 + 8 * m) 8 = 63520 + m /\ MOD (508166 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1016333 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1016333 + 16 * m) 2 = 508166 + 8 * m /\ MOD (1016333 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_0_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4162906112 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 4162906112 + 65536 * m + 32 * n + t" { exists "4162906112 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4162906112 + 65536 * m + 32 * n + t" { assumption }
  have back "4162906112 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4162906112 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130090816 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065338 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4065338 + 64 * m) 64 = 63520 + m /\ MOD (4065338 + 64 * m) 64 = 58" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4065338 + 64 * m) 4 = 1016334 + 16 * m /\ MOD (4065338 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254083 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254083 + 4 * m) 2 = 127041 + 2 * m /\ MOD (254083 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 941680640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130090816 + 2048 * m + n) 32 = 4065338 + 64 * m /\ MOD (130090816 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508167 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508167 + 8 * m) 8 = 63520 + m /\ MOD (508167 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1016334 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1016334 + 16 * m) 2 = 508167 + 8 * m /\ MOD (1016334 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_0_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4162910208 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 4162910208 + 65536 * m + 32 * n + t" { exists "4162910208 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4162910208 + 65536 * m + 32 * n + t" { assumption }
  have back "4162910208 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4162910208 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130090944 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065342 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4065342 + 64 * m) 64 = 63520 + m /\ MOD (4065342 + 64 * m) 64 = 62" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 992 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4065342 + 64 * m) 4 = 1016335 + 16 * m /\ MOD (4065342 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254083 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254083 + 4 * m) 2 = 127041 + 2 * m /\ MOD (254083 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 941684736 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130090944 + 2048 * m + n) 32 = 4065342 + 64 * m /\ MOD (130090944 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508167 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508167 + 8 * m) 8 = 63520 + m /\ MOD (508167 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1016335 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1016335 + 16 * m) 2 = 508167 + 8 * m /\ MOD (1016335 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_1_2_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4167059456 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (2) (0))
proof
  intro
  obtain "?w. w = 4167059456 + 65536 * m + 32 * n + t" { exists "4167059456 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4167059456 + 65536 * m + 32 * n + t" { assumption }
  have back "4167059456 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4167059456 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 18432 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130220608 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069394 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4069394 + 64 * m) 64 = 63584 + m /\ MOD (4069394 + 64 * m) 64 = 18" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 2115584 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 6309888 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4069394 + 64 * m) 4 = 1017348 + 16 * m /\ MOD (4069394 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254337 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254337 + 4 * m) 2 = 127168 + 2 * m /\ MOD (254337 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 945833984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130220608 + 2048 * m + n) 32 = 4069394 + 64 * m /\ MOD (130220608 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 18432 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508674 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508674 + 8 * m) 8 = 63584 + m /\ MOD (508674 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1017348 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1017348 + 16 * m) 2 = 508674 + 8 * m /\ MOD (1017348 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_1_2_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4167063552 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (2) (1))
proof
  intro
  obtain "?w. w = 4167063552 + 65536 * m + 32 * n + t" { exists "4167063552 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4167063552 + 65536 * m + 32 * n + t" { assumption }
  have back "4167063552 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4167063552 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 22528 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130220736 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069398 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4069398 + 64 * m) 64 = 63584 + m /\ MOD (4069398 + 64 * m) 64 = 22" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 2119680 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 6313984 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4069398 + 64 * m) 4 = 1017349 + 16 * m /\ MOD (4069398 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254337 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254337 + 4 * m) 2 = 127168 + 2 * m /\ MOD (254337 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 945838080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130220736 + 2048 * m + n) 32 = 4069398 + 64 * m /\ MOD (130220736 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 22528 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508674 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508674 + 8 * m) 8 = 63584 + m /\ MOD (508674 + 8 * m) 8 = 2" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1017349 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1017349 + 16 * m) 2 = 508674 + 8 * m /\ MOD (1017349 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_1_3_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4167067648 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (3) (0))
proof
  intro
  obtain "?w. w = 4167067648 + 65536 * m + 32 * n + t" { exists "4167067648 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4167067648 + 65536 * m + 32 * n + t" { assumption }
  have back "4167067648 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4167067648 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 26624 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130220864 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069402 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4069402 + 64 * m) 64 = 63584 + m /\ MOD (4069402 + 64 * m) 64 = 26" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 2123776 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 6318080 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4069402 + 64 * m) 4 = 1017350 + 16 * m /\ MOD (4069402 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254337 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254337 + 4 * m) 2 = 127168 + 2 * m /\ MOD (254337 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 945842176 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130220864 + 2048 * m + n) 32 = 4069402 + 64 * m /\ MOD (130220864 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 26624 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508675 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508675 + 8 * m) 8 = 63584 + m /\ MOD (508675 + 8 * m) 8 = 3" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1017350 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1017350 + 16 * m) 2 = 508675 + 8 * m /\ MOD (1017350 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_1_6_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4167092224 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (6) (0))
proof
  intro
  obtain "?w. w = 4167092224 + 65536 * m + 32 * n + t" { exists "4167092224 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4167092224 + 65536 * m + 32 * n + t" { assumption }
  have back "4167092224 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4167092224 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 51200 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130221632 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069426 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4069426 + 64 * m) 64 = 63584 + m /\ MOD (4069426 + 64 * m) 64 = 50" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 2148352 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 6342656 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4069426 + 64 * m) 4 = 1017356 + 16 * m /\ MOD (4069426 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254339 + 4 * m /\ MOD (w) 16384 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254339 + 4 * m) 2 = 127169 + 2 * m /\ MOD (254339 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 945866752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130221632 + 2048 * m + n) 32 = 4069426 + 64 * m /\ MOD (130221632 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 51200 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508678 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508678 + 8 * m) 8 = 63584 + m /\ MOD (508678 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1017356 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1017356 + 16 * m) 2 = 508678 + 8 * m /\ MOD (1017356 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_1_6_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4167096320 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (6) (1))
proof
  intro
  obtain "?w. w = 4167096320 + 65536 * m + 32 * n + t" { exists "4167096320 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4167096320 + 65536 * m + 32 * n + t" { assumption }
  have back "4167096320 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4167096320 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 55296 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130221760 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069430 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4069430 + 64 * m) 64 = 63584 + m /\ MOD (4069430 + 64 * m) 64 = 54" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 2152448 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 6346752 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4069430 + 64 * m) 4 = 1017357 + 16 * m /\ MOD (4069430 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254339 + 4 * m /\ MOD (w) 16384 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254339 + 4 * m) 2 = 127169 + 2 * m /\ MOD (254339 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 945870848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130221760 + 2048 * m + n) 32 = 4069430 + 64 * m /\ MOD (130221760 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 55296 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508678 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508678 + 8 * m) 8 = 63584 + m /\ MOD (508678 + 8 * m) 8 = 6" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1017357 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1017357 + 16 * m) 2 = 508678 + 8 * m /\ MOD (1017357 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_1_7_0: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4167100416 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (7) (0))
proof
  intro
  obtain "?w. w = 4167100416 + 65536 * m + 32 * n + t" { exists "4167100416 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4167100416 + 65536 * m + 32 * n + t" { assumption }
  have back "4167100416 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4167100416 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 59392 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130221888 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069434 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4069434 + 64 * m) 64 = 63584 + m /\ MOD (4069434 + 64 * m) 64 = 58" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 2156544 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 6350848 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4069434 + 64 * m) 4 = 1017358 + 16 * m /\ MOD (4069434 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254339 + 4 * m /\ MOD (w) 16384 = 10240 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254339 + 4 * m) 2 = 127169 + 2 * m /\ MOD (254339 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 945874944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130221888 + 2048 * m + n) 32 = 4069434 + 64 * m /\ MOD (130221888 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 59392 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508679 + 8 * m /\ MOD (w) 8192 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508679 + 8 * m) 8 = 63584 + m /\ MOD (508679 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1017358 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1017358 + 16 * m) 2 = 508679 + 8 * m /\ MOD (1017358 + 16 * m) 2 = 0" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem deca_ldsr_3_1_7_1: !m n t. m < 32 ==> n < 32 ==> t < 32 ==> decode (4167104512 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (7) (1))
proof
  intro
  obtain "?w. w = 4167104512 + 65536 * m + 32 * n + t" { exists "4167104512 + 65536 * m + 32 * n + t"; simp }
  have we0 "w = 4167104512 + 65536 * m + 32 * n + t" { assumption }
  have back "4167104512 + 65536 * m + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4167104512 + 65536 * m + 32 * n + t" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 63488 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130222016 + 2048 * m + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069438 + 64 * m /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (4069438 + 64 * m) 64 = 63584 + m /\ MOD (4069438 + 64 * m) 64 = 62" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 993 /\ MOD (w) 4194304 = 2160640 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 248 /\ MOD (w) 16777216 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 496 /\ MOD (w) 8388608 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 33554432 = 124 /\ MOD (w) 33554432 = 6354944 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v9 "DIV (4069438 + 64 * m) 4 = 1017359 + 16 * m /\ MOD (4069438 + 64 * m) 4 = 2" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 16384 = 254339 + 4 * m /\ MOD (w) 16384 = 14336 + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (254339 + 4 * m) 2 = 127169 + 2 * m /\ MOD (254339 + 4 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 945879040 + 65536 * m + 32 * n + t" { apply div_is { arith } { arith } }
  have v13 "DIV (130222016 + 2048 * m + n) 32 = 4069438 + 64 * m /\ MOD (130222016 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 63488 + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v16 "DIV (w) 8192 = 508679 + 8 * m /\ MOD (w) 8192 = 6144 + 32 * n + t" { apply div_is { arith } { arith } }
  have v17 "DIV (508679 + 8 * m) 8 = 63584 + m /\ MOD (508679 + 8 * m) 8 = 7" { apply div_is { arith } { arith } }
  have v18 "DIV (w) 4096 = 1017359 + 16 * m /\ MOD (w) 4096 = 2048 + 32 * n + t" { apply div_is { arith } { arith } }
  have v19 "DIV (1017359 + 16 * m) 2 = 508679 + 8 * m /\ MOD (1017359 + 16 * m) 2 = 1" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
qed

theorem encw_ldsr: !sz kd m opt sh n t. sz < 4 ==> kd < 4 ==> m < 32 ==> opt < 8 ==> sh < 2 ==> n < 32 ==> t < 32 ==> (opt = 2 \/ opt = 3 \/ opt = 6 \/ opt = 7) ==> (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) ==> (~(sz = 0 /\ kd <= 1 /\ opt = 3 /\ sh = 0)) ==> (~(sz = 3 /\ kd <= 1 /\ opt = 3 /\ sh = 1)) ==> decode (941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t) = Ext (Ldsr (sz) (kd) (t) (n) (m) (opt) (sh))
proof
  intro_as sz kd m opt sh n t; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take q0; take q1; take q2; take q3
  have c_sz "sz = 0 \/ sz = 1 \/ sz = 2 \/ sz = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_kd "kd = 0 \/ kd = 1 \/ kd = 2 \/ kd = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_opt "opt = 0 \/ opt = 1 \/ opt = 2 \/ opt = 3 \/ opt = 4 \/ opt = 5 \/ opt = 6 \/ opt = 7" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_sh "sh = 0 \/ sh = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  cases c_sz
  {
    cases c_kd
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (941639680 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (2) (0))" { apply deca_ldsr_0_0_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 941639680 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (941643776 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (2) (1))" { apply deca_ldsr_0_0_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 941643776 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (941651968 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (3) (1))" { apply deca_ldsr_0_0_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 941651968 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (941672448 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (6) (0))" { apply deca_ldsr_0_0_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 941672448 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (941676544 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (6) (1))" { apply deca_ldsr_0_0_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 941676544 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (941680640 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (7) (0))" { apply deca_ldsr_0_0_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 941680640 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (941684736 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (0) (t) (n) (m) (7) (1))" { apply deca_ldsr_0_0_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 941684736 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (945833984 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (2) (0))" { apply deca_ldsr_0_1_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 945833984 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (945838080 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (2) (1))" { apply deca_ldsr_0_1_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 945838080 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (945846272 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (3) (1))" { apply deca_ldsr_0_1_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 945846272 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (945866752 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (6) (0))" { apply deca_ldsr_0_1_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 945866752 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (945870848 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (6) (1))" { apply deca_ldsr_0_1_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 945870848 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (945874944 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (7) (0))" { apply deca_ldsr_0_1_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 945874944 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (945879040 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (1) (t) (n) (m) (7) (1))" { apply deca_ldsr_0_1_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 945879040 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950028288 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (2) (0))" { apply deca_ldsr_0_2_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950028288 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950032384 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (2) (1))" { apply deca_ldsr_0_2_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950032384 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950036480 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (3) (0))" { apply deca_ldsr_0_2_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950036480 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950040576 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (3) (1))" { apply deca_ldsr_0_2_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950040576 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950061056 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (6) (0))" { apply deca_ldsr_0_2_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950061056 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950065152 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (6) (1))" { apply deca_ldsr_0_2_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950065152 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950069248 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (7) (0))" { apply deca_ldsr_0_2_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950069248 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (950073344 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (2) (t) (n) (m) (7) (1))" { apply deca_ldsr_0_2_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 950073344 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954222592 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (2) (0))" { apply deca_ldsr_0_3_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954222592 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954226688 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (2) (1))" { apply deca_ldsr_0_3_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954226688 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954230784 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (3) (0))" { apply deca_ldsr_0_3_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954230784 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954234880 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (3) (1))" { apply deca_ldsr_0_3_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954234880 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954255360 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (6) (0))" { apply deca_ldsr_0_3_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954255360 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954259456 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (6) (1))" { apply deca_ldsr_0_3_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954259456 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954263552 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (7) (0))" { apply deca_ldsr_0_3_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954263552 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (954267648 + 65536 * m + 32 * n + t) = Ext (Ldsr (0) (3) (t) (n) (m) (7) (1))" { apply deca_ldsr_0_3_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 954267648 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
  }
  {
    cases c_kd
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015381504 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (2) (0))" { apply deca_ldsr_1_0_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015381504 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015385600 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (2) (1))" { apply deca_ldsr_1_0_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015385600 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015389696 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (3) (0))" { apply deca_ldsr_1_0_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015389696 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015393792 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (3) (1))" { apply deca_ldsr_1_0_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015393792 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015414272 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (6) (0))" { apply deca_ldsr_1_0_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015414272 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015418368 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (6) (1))" { apply deca_ldsr_1_0_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015418368 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015422464 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (7) (0))" { apply deca_ldsr_1_0_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015422464 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2015426560 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (0) (t) (n) (m) (7) (1))" { apply deca_ldsr_1_0_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2015426560 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019575808 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (2) (0))" { apply deca_ldsr_1_1_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019575808 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019579904 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (2) (1))" { apply deca_ldsr_1_1_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019579904 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019584000 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (3) (0))" { apply deca_ldsr_1_1_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019584000 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019588096 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (3) (1))" { apply deca_ldsr_1_1_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019588096 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019608576 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (6) (0))" { apply deca_ldsr_1_1_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019608576 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019612672 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (6) (1))" { apply deca_ldsr_1_1_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019612672 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019616768 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (7) (0))" { apply deca_ldsr_1_1_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019616768 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2019620864 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (1) (t) (n) (m) (7) (1))" { apply deca_ldsr_1_1_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2019620864 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023770112 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (2) (0))" { apply deca_ldsr_1_2_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023770112 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023774208 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (2) (1))" { apply deca_ldsr_1_2_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023774208 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023778304 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (3) (0))" { apply deca_ldsr_1_2_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023778304 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023782400 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (3) (1))" { apply deca_ldsr_1_2_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023782400 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023802880 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (6) (0))" { apply deca_ldsr_1_2_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023802880 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023806976 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (6) (1))" { apply deca_ldsr_1_2_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023806976 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023811072 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (7) (0))" { apply deca_ldsr_1_2_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023811072 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2023815168 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (2) (t) (n) (m) (7) (1))" { apply deca_ldsr_1_2_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2023815168 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2027964416 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (2) (0))" { apply deca_ldsr_1_3_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2027964416 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2027968512 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (2) (1))" { apply deca_ldsr_1_3_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2027968512 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2027972608 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (3) (0))" { apply deca_ldsr_1_3_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2027972608 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2027976704 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (3) (1))" { apply deca_ldsr_1_3_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2027976704 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2027997184 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (6) (0))" { apply deca_ldsr_1_3_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2027997184 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2028001280 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (6) (1))" { apply deca_ldsr_1_3_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2028001280 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2028005376 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (7) (0))" { apply deca_ldsr_1_3_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2028005376 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2028009472 + 65536 * m + 32 * n + t) = Ext (Ldsr (1) (3) (t) (n) (m) (7) (1))" { apply deca_ldsr_1_3_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 2028009472 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
  }
  {
    cases c_kd
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089123328 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (2) (0))" { apply deca_ldsr_2_0_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089123328 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089127424 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (2) (1))" { apply deca_ldsr_2_0_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089127424 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089131520 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (3) (0))" { apply deca_ldsr_2_0_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089131520 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089135616 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (3) (1))" { apply deca_ldsr_2_0_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089135616 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089156096 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (6) (0))" { apply deca_ldsr_2_0_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089156096 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089160192 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (6) (1))" { apply deca_ldsr_2_0_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089160192 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089164288 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (7) (0))" { apply deca_ldsr_2_0_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089164288 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3089168384 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (0) (t) (n) (m) (7) (1))" { apply deca_ldsr_2_0_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3089168384 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093317632 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (2) (0))" { apply deca_ldsr_2_1_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093317632 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093321728 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (2) (1))" { apply deca_ldsr_2_1_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093321728 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093325824 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (3) (0))" { apply deca_ldsr_2_1_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093325824 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093329920 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (3) (1))" { apply deca_ldsr_2_1_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093329920 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093350400 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (6) (0))" { apply deca_ldsr_2_1_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093350400 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093354496 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (6) (1))" { apply deca_ldsr_2_1_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093354496 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093358592 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (7) (0))" { apply deca_ldsr_2_1_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093358592 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3093362688 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (1) (t) (n) (m) (7) (1))" { apply deca_ldsr_2_1_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3093362688 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097511936 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (2) (0))" { apply deca_ldsr_2_2_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097511936 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097516032 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (2) (1))" { apply deca_ldsr_2_2_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097516032 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097520128 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (3) (0))" { apply deca_ldsr_2_2_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097520128 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097524224 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (3) (1))" { apply deca_ldsr_2_2_3_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097524224 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097544704 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (6) (0))" { apply deca_ldsr_2_2_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097544704 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097548800 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (6) (1))" { apply deca_ldsr_2_2_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097548800 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097552896 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (7) (0))" { apply deca_ldsr_2_2_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097552896 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3097556992 + 65536 * m + 32 * n + t) = Ext (Ldsr (2) (2) (t) (n) (m) (7) (1))" { apply deca_ldsr_2_2_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 3097556992 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
    }
  }
  {
    cases c_kd
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4162865152 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (2) (0))" { apply deca_ldsr_3_0_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4162865152 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4162869248 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (2) (1))" { apply deca_ldsr_3_0_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4162869248 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4162873344 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (3) (0))" { apply deca_ldsr_3_0_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4162873344 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4162897920 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (6) (0))" { apply deca_ldsr_3_0_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4162897920 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4162902016 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (6) (1))" { apply deca_ldsr_3_0_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4162902016 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4162906112 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (7) (0))" { apply deca_ldsr_3_0_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4162906112 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4162910208 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (0) (t) (n) (m) (7) (1))" { apply deca_ldsr_3_0_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4162910208 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4167059456 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (2) (0))" { apply deca_ldsr_3_1_2_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4167059456 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4167063552 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (2) (1))" { apply deca_ldsr_3_1_2_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4167063552 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4167067648 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (3) (0))" { apply deca_ldsr_3_1_3_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4167067648 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4167092224 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (6) (0))" { apply deca_ldsr_3_1_6_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4167092224 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4167096320 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (6) (1))" { apply deca_ldsr_3_1_6_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4167096320 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4167100416 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (7) (0))" { apply deca_ldsr_3_1_7_0 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4167100416 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (4167104512 + 65536 * m + 32 * n + t) = Ext (Ldsr (3) (1) (t) (n) (m) (7) (1))" { apply deca_ldsr_3_1_7_1 >> assumption | arith | simp }; have e "941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t = 4167104512 + 65536 * m + 32 * n + t" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
    }
    {
      cases c_opt
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
    }
  }
qed

theorem trip_Ldst: !sz kd t n am off. awf (Ldst sz kd t n am off) ==> decode (encode (Ext (Ldst sz kd t n am off))) = Ext (Ldst sz kd t n am off)
proof
  intro_as sz kd t n am off; take h
  unfold_at h [awf_def, cond_imp]
  have iu "am = 0 /\ MOD off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = 0 /\ DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) < 4096 /\ ~(sz = 3 /\ kd <= 1 /\ n = 31) ==> sz < 4 /\ kd < 4 /\ (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) < 4096 /\ n < 32 /\ t < 32 /\ (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) /\ (~(sz = 3 /\ kd <= 1 /\ n = 31)) /\ 0 = am /\ (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) * (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = off" { assumption }
  have i9 "~(am = 0 /\ MOD off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = 0 /\ DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) < 4096 /\ ~(sz = 3 /\ kd <= 1 /\ n = 31)) ==> sz < 4 /\ kd < 4 /\ (MOD off 512) < 512 /\ ((if am = 0 then 0 else if am = 1 then 3 else 1)) < 4 /\ n < 32 /\ t < 32 /\ (~(((if am = 0 then 0 else if am = 1 then 3 else 1)) = 2)) /\ (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) /\ (((if am = 0 then 0 else if am = 1 then 3 else 1)) = 0 \/ ~(n = t) \/ n = 31) /\ (if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 0 then 0 else if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 1 then 2 else 1) = am /\ (if (MOD off 512) < 256 then (MOD off 512) else (MOD off 512) + 18446744073709551104) = off" { assumption }
  rewrite [encode_def, aencode_def]
  cases "am = 0 /\ MOD off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = 0 /\ DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) < 4096 /\ ~(sz = 3 /\ kd <= 1 /\ n = 31)"
  {
    use iu
    have q "(if am = 0 /\ MOD off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = 0 /\ DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) < 4096 /\ ~(sz = 3 /\ kd <= 1 /\ n = 31) then 956301312 + 1073741824 * sz + 4194304 * kd + 1024 * (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) + 32 * n + t else 939524096 + 1073741824 * sz + 4194304 * kd + 4096 * (MOD off 512) + 1024 * ((if am = 0 then 0 else if am = 1 then 3 else 1)) + 32 * n + t) = 956301312 + 1073741824 * sz + 4194304 * kd + 1024 * (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) + 32 * n + t" { apply if_tn >> assumption }
    rewrite [q]
    have t "decode (956301312 + 1073741824 * sz + 4194304 * kd + 1024 * (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) + 32 * n + t) = Ext (Ldst (sz) (kd) (t) (n) (0) ((DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) * (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)))" { apply encw_ldstu >> assumption | simp }
    rewrite [t]
    have a0 "am = 0" { arith }
    have a1 "(DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) * (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = off" { assumption }
    rewrite [a0, a1]
  }
  {
    use i9
    have q "(if am = 0 /\ MOD off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = 0 /\ DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) < 4096 /\ ~(sz = 3 /\ kd <= 1 /\ n = 31) then 956301312 + 1073741824 * sz + 4194304 * kd + 1024 * (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) + 32 * n + t else 939524096 + 1073741824 * sz + 4194304 * kd + 4096 * (MOD off 512) + 1024 * ((if am = 0 then 0 else if am = 1 then 3 else 1)) + 32 * n + t) = 939524096 + 1073741824 * sz + 4194304 * kd + 4096 * (MOD off 512) + 1024 * ((if am = 0 then 0 else if am = 1 then 3 else 1)) + 32 * n + t" { apply if_fn >> assumption }
    rewrite [q]
    have t "decode (939524096 + 1073741824 * sz + 4194304 * kd + 4096 * (MOD off 512) + 1024 * ((if am = 0 then 0 else if am = 1 then 3 else 1)) + 32 * n + t) = Ext (Ldst (sz) (kd) (t) (n) ((if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 0 then 0 else if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 1 then 2 else 1)) ((if (MOD off 512) < 256 then (MOD off 512) else (MOD off 512) + 18446744073709551104)))" { apply encw_ldst9 >> assumption | simp }
    rewrite [t]
    have a0 "(if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 0 then 0 else if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 1 then 2 else 1) = am" { assumption }
    have a1 "(if (MOD off 512) < 256 then (MOD off 512) else (MOD off 512) + 18446744073709551104) = off" { assumption }
    rewrite [a0, a1]
  }
qed

theorem trip_Ldsr: !sz kd t n m opt sh. awf (Ldsr sz kd t n m opt sh) ==> decode (encode (Ext (Ldsr sz kd t n m opt sh))) = Ext (Ldsr sz kd t n m opt sh)
proof
  intro_as sz kd t n m opt sh; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t) = Ext (Ldsr (sz) (kd) (t) (n) (m) (opt) (sh))" { apply encw_ldsr >> assumption | simp }
  rewrite [t]
qed
