theorem trip_vimm8: !d n m.
  d < 32 /\ n < 32 /\ m < 8 ==>
  decode (encode (Vimm8 d n m)) = Vimm8 d n m
proof
  intro
  obtain "?w. w = encode (Vimm8 d n m)" { exists "encode (Vimm8 d n m)"; simp }
  have wd "w = encode (Vimm8 d n m)" { assumption }
  have we "w = 1325458432 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Vimm8 d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 632 /\ MOD (w) 2097152 = 58368 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 41420576 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1294393 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 316 /\ MOD (w) 4194304 = 58368 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 79 /\ MOD (w) 16777216 = 58368 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 19 /\ MOD (w) 67108864 = 50390016 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v6 "DIV (w) 524288 = 2528 /\ MOD (w) 524288 = 58368 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v7 "DIV (1294393 + 64 * m) 64 = 20224 + m /\ MOD (1294393 + 64 * m) 64 = 57"
    { apply div_is { arith } { arith } }
  have v8 "DIV (41420576 + n + 2048 * m) 32 = 1294393 + 64 * m /\ MOD (41420576 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v9 "DIV (w) 65536 = 20224 + m /\ MOD (w) 65536 = 58368 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v10 "DIV (20224 + m) 8 = 2528 /\ MOD (20224 + m) 8 = m"
    { apply div_is { arith } { arith } }
  have n53 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n10 "DIV w 32 = 81066175 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n11 "DIV w 32 = 81066303 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n12 "DIV w 1024 = 3461695 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n22 "DIV w 16777216 = 16 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n24 "DIV w 4194304 = 580 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n25 "DIV w 4194304 = 836 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n41 "DIV w 1024 = 229455 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n44 "DIV w 1024 = 2595264 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n45 "DIV w 1024 = 2595200 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n46 "DIV w 1024 = 1279495 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n47 "DIV w 1024 = 1279503 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]; arith }
  have n51 "DIV w 16777216 = 180 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  have own "DIV w 524288 = 2528 /\ MOD (DIV w 1024) 64 = 57 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
qed

theorem trip_vadd8: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vadd8 d n m)) = Vadd8 d n m
proof
  intro
  obtain "?w. w = encode (Vadd8 d n m)" { exists "encode (Vadd8 d n m)"; simp }
  have wd "w = encode (Vadd8 d n m)" { assumption }
  have we "w = 1310753792 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Vadd8 d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 625 /\ MOD (w) 2097152 = 33792 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 40961056 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1280033 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 312 /\ MOD (w) 4194304 = 2130944 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 78 /\ MOD (w) 16777216 = 2130944 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1280033 + 64 * m) 64 = 20000 + m /\ MOD (1280033 + 64 * m) 64 = 33"
    { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 19 /\ MOD (w) 67108864 = 35685376 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v7 "DIV (40961056 + n + 2048 * m) 32 = 1280033 + 64 * m /\ MOD (40961056 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (w) 65536 = 20000 + m /\ MOD (w) 65536 = 33792 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v9 "DIV (20000 + m) 32 = 625 /\ MOD (20000 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have n53 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n54 "DIV w 524288 = 2528 /\ MOD (DIV w 1024) 64 = 57 <=> F" { split { intro; have pk "0 < 524288" { simp }; note dk div_mod "w" "524288"; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n10 "DIV w 32 = 81066175 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n22 "DIV w 16777216 = 16 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n24 "DIV w 4194304 = 580 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n25 "DIV w 4194304 = 836 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n44 "DIV w 1024 = 2595264 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n51 "DIV w 16777216 = 180 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have own "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 33 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem trip_vge8: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vge8 d n m)) = Vge8 d n m
proof
  intro
  obtain "?w. w = encode (Vge8 d n m)" { exists "encode (Vge8 d n m)"; simp }
  have wd "w = encode (Vge8 d n m)" { assumption }
  have we "w = 1847606272 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Vge8 d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 881 /\ MOD (w) 2097152 = 15360 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 57737696 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1804303 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 440 /\ MOD (w) 4194304 = 2112512 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 110 /\ MOD (w) 16777216 = 2112512 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1804303 + 64 * m) 64 = 28192 + m /\ MOD (1804303 + 64 * m) 64 = 15"
    { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 27 /\ MOD (w) 67108864 = 35666944 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v7 "DIV (57737696 + n + 2048 * m) 32 = 1804303 + 64 * m /\ MOD (57737696 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (w) 65536 = 28192 + m /\ MOD (w) 65536 = 15360 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v9 "DIV (28192 + m) 32 = 881 /\ MOD (28192 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have n53 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n54 "DIV w 524288 = 2528 /\ MOD (DIV w 1024) 64 = 57 <=> F" { split { intro; have pk "0 < 524288" { simp }; note dk div_mod "w" "524288"; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n10 "DIV w 32 = 81066175 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n22 "DIV w 16777216 = 16 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n24 "DIV w 4194304 = 580 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n25 "DIV w 4194304 = 836 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n44 "DIV w 1024 = 2595264 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n51 "DIV w 16777216 = 180 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n55 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have own "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 15 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem trip_vstore8: !d n m.
  d < 32 /\ n < 31 /\ m < 31 ==>
  decode (encode (Vstore 8 d n m)) = Vstore 8 d n m
proof
  intro
  obtain "?w. w = encode (Vstore 8 d n m)" { exists "encode (Vstore 8 d n m)"; simp }
  have wd "w = encode (Vstore 8 d n m)" { assumption }
  have we "w = 4229982208 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp; arith }
  have back "encode (Vstore 8 d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 2017 /\ MOD (w) 2097152 = 26624 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 132186944 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4130842 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 1008 /\ MOD (w) 4194304 = 2123776 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 252 /\ MOD (w) 16777216 = 2123776 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 63 /\ MOD (w) 67108864 = 2123776 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v6 "DIV (4130842 + 64 * m) 64 = 64544 + m /\ MOD (4130842 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v7 "DIV (132186944 + n + 2048 * m) 32 = 4130842 + 64 * m /\ MOD (132186944 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (w) 65536 = 64544 + m /\ MOD (w) 65536 = 26624 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v9 "DIV (64544 + m) 32 = 2017 /\ MOD (64544 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have n53 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n54 "DIV w 524288 = 2528 /\ MOD (DIV w 1024) 64 = 57 <=> F" { split { intro; have pk "0 < 524288" { simp }; note dk div_mod "w" "524288"; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n10 "DIV w 32 = 81066175 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n22 "DIV w 16777216 = 16 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n24 "DIV w 4194304 = 580 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n25 "DIV w 4194304 = 836 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n44 "DIV w 1024 = 2595264 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n51 "DIV w 16777216 = 180 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n55 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n56 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 15 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have own "DIV w 2097152 = 2017 /\ MOD (DIV w 1024) 64 = 26 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rn, rm]
qed

theorem trip_vstore16: !d n m.
  d < 32 /\ n < 31 /\ m < 31 ==>
  decode (encode (Vstore 16 d n m)) = Vstore 16 d n m
proof
  intro
  obtain "?w. w = encode (Vstore 16 d n m)" { exists "encode (Vstore 16 d n m)"; simp }
  have wd "w = encode (Vstore 16 d n m)" { assumption }
  have we "w = 1017145344 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp; arith }
  have back "encode (Vstore 16 d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 485 /\ MOD (w) 2097152 = 26624 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 31785792 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 993306 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 242 /\ MOD (w) 4194304 = 2123776 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 60 /\ MOD (w) 16777216 = 10512384 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 15 /\ MOD (w) 67108864 = 10512384 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v6 "DIV (993306 + 64 * m) 64 = 15520 + m /\ MOD (993306 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v7 "DIV (31785792 + n + 2048 * m) 32 = 993306 + 64 * m /\ MOD (31785792 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (w) 65536 = 15520 + m /\ MOD (w) 65536 = 26624 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v9 "DIV (15520 + m) 32 = 485 /\ MOD (15520 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have n53 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n54 "DIV w 524288 = 2528 /\ MOD (DIV w 1024) 64 = 57 <=> F" { split { intro; have pk "0 < 524288" { simp }; note dk div_mod "w" "524288"; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n10 "DIV w 32 = 81066175 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n22 "DIV w 16777216 = 16 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n24 "DIV w 4194304 = 580 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n25 "DIV w 4194304 = 836 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n44 "DIV w 1024 = 2595264 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n51 "DIV w 16777216 = 180 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n55 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n56 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 15 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have n57 "DIV w 2097152 = 2017 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] }
  have own "DIV w 2097152 = 485 /\ MOD (DIV w 1024) 64 = 26 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rn, rm]
qed

theorem trip_vdup8: !d n.
  d < 32 /\ n < 31 ==>
  decode (encode (Vdup8 d n)) = Vdup8 d n
proof
  intro
  obtain "?w. w = encode (Vdup8 d n)" { exists "encode (Vdup8 d n)"; simp }
  have wd "w = encode (Vdup8 d n)" { assumption }
  have we "w = 1308691456 + d + 32 * n" { rewrite [wd, encode_def]; arith }
  have back "encode (Vdup8 d n) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 624 /\ MOD (w) 2097152 = 68608 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 40896608 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1278019 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 312 /\ MOD (w) 4194304 = 68608 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 78 /\ MOD (w) 16777216 = 68608 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 19 /\ MOD (w) 67108864 = 33623040 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (w) 524288 = 2496 /\ MOD (w) 524288 = 68608 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (40896608 + n) 32 = 1278019 /\ MOD (40896608 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have n53 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n10 "DIV w 32 = 81066175 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  have n11 "DIV w 32 = 81066303 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  have n12 "DIV w 1024 = 3461695 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n22 "DIV w 16777216 = 16 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n24 "DIV w 4194304 = 580 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n25 "DIV w 4194304 = 836 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n41 "DIV w 1024 = 229455 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n44 "DIV w 1024 = 2595264 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n45 "DIV w 1024 = 2595200 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n46 "DIV w 1024 = 1279495 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n47 "DIV w 1024 = 1279503 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n51 "DIV w 16777216 = 180 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n54 "DIV w 524288 = 2528 /\ MOD (DIV w 1024) 64 = 57 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n55 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n56 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 15 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n57 "DIV w 2097152 = 2017 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n58 "DIV w 2097152 = 485 /\ MOD (DIV w 1024) 64 = 26 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have own "DIV w 1024 = 1278019 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, rn] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, rn]
qed
