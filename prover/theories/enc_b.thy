theorem deca_addx_0_0_0: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (0) (0) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 89 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5832704 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 182272 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 44 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 11 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 22 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (182272 + 64 * m + 8 * opt + a) 8 = 22784 + 8 * m + opt /\ MOD (182272 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (5832704 + 2048 * m + 256 * opt + 32 * a + n) 32 = 182272 + 64 * m + 8 * opt + a /\ MOD (5832704 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 2848 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (2848 + m) 32 = 89 /\ MOD (2848 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 22784 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (22784 + 8 * m + opt) 8 = 2848 + m /\ MOD (22784 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem deca_addx_0_0_1: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (0) (1) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 345 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22609920 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 706560 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 172 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 43 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 86 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (706560 + 64 * m + 8 * opt + a) 8 = 88320 + 8 * m + opt /\ MOD (706560 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (22609920 + 2048 * m + 256 * opt + 32 * a + n) 32 = 706560 + 64 * m + 8 * opt + a /\ MOD (22609920 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 11040 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (11040 + m) 32 = 345 /\ MOD (11040 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 88320 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (88320 + 8 * m + opt) 8 = 11040 + m /\ MOD (88320 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem deca_addx_0_1_0: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (1) (0) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 601 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39387136 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1230848 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 300 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 75 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 150 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (1230848 + 64 * m + 8 * opt + a) 8 = 153856 + 8 * m + opt /\ MOD (1230848 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39387136 + 2048 * m + 256 * opt + 32 * a + n) 32 = 1230848 + 64 * m + 8 * opt + a /\ MOD (39387136 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 19232 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (19232 + m) 32 = 601 /\ MOD (19232 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 153856 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (153856 + 8 * m + opt) 8 = 19232 + m /\ MOD (153856 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem deca_addx_0_1_1: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (1) (1) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 857 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 56164352 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1755136 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 428 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 107 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 214 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (1755136 + 64 * m + 8 * opt + a) 8 = 219392 + 8 * m + opt /\ MOD (1755136 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (56164352 + 2048 * m + 256 * opt + 32 * a + n) 32 = 1755136 + 64 * m + 8 * opt + a /\ MOD (56164352 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 27424 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (27424 + m) 32 = 857 /\ MOD (27424 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 219392 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (219392 + 8 * m + opt) 8 = 27424 + m /\ MOD (219392 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem deca_addx_1_0_0: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (0) (0) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1113 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72941568 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2279424 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 556 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 139 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 278 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (2279424 + 64 * m + 8 * opt + a) 8 = 284928 + 8 * m + opt /\ MOD (2279424 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (72941568 + 2048 * m + 256 * opt + 32 * a + n) 32 = 2279424 + 64 * m + 8 * opt + a /\ MOD (72941568 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 35616 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (35616 + m) 32 = 1113 /\ MOD (35616 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 284928 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (284928 + 8 * m + opt) 8 = 35616 + m /\ MOD (284928 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem deca_addx_1_0_1: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (0) (1) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1369 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89718784 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2803712 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 684 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 171 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 342 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (2803712 + 64 * m + 8 * opt + a) 8 = 350464 + 8 * m + opt /\ MOD (2803712 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (89718784 + 2048 * m + 256 * opt + 32 * a + n) 32 = 2803712 + 64 * m + 8 * opt + a /\ MOD (89718784 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 43808 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (43808 + m) 32 = 1369 /\ MOD (43808 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 350464 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (350464 + 8 * m + opt) 8 = 43808 + m /\ MOD (350464 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem deca_addx_1_1_0: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (1) (0) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1625 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106496000 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3328000 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 812 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 203 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 406 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (3328000 + 64 * m + 8 * opt + a) 8 = 416000 + 8 * m + opt /\ MOD (3328000 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (106496000 + 2048 * m + 256 * opt + 32 * a + n) 32 = 3328000 + 64 * m + 8 * opt + a /\ MOD (106496000 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 52000 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (52000 + m) 32 = 1625 /\ MOD (52000 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 416000 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (416000 + 8 * m + opt) 8 = 52000 + m /\ MOD (416000 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem deca_addx_1_1_1: !m opt a n d. m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (1) (1) (d) (n) (m) (opt) (a))
proof
  intro
  obtain "?w. w = 3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { exists "3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { assumption }
  have back "3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1881 /\ MOD (w) 2097152 = 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 123273216 + 2048 * m + 256 * opt + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3852288 + 64 * m + 8 * opt + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 940 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 235 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 470 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (3852288 + 64 * m + 8 * opt + a) 8 = 481536 + 8 * m + opt /\ MOD (3852288 + 64 * m + 8 * opt + a) 8 = a" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (123273216 + 2048 * m + 256 * opt + 32 * a + n) 32 = 3852288 + 64 * m + 8 * opt + a /\ MOD (123273216 + 2048 * m + 256 * opt + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 60192 + m /\ MOD (w) 65536 = 8192 * opt + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (60192 + m) 32 = 1881 /\ MOD (60192 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 8192 = 481536 + 8 * m + opt /\ MOD (w) 8192 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v15 "DIV (481536 + 8 * m + opt) 8 = 60192 + m /\ MOD (481536 + 8 * m + opt) 8 = opt" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n62]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
qed

theorem encw_addx: !sf op s m opt a n d. sf < 2 ==> op < 2 ==> s < 2 ==> m < 32 ==> opt < 8 ==> a < 8 ==> n < 32 ==> d < 32 ==> (a <= 4) ==> decode (186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (sf) (op) (s) (d) (n) (m) (opt) (a))
proof
  intro_as sf op s m opt a n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take r7; take q0
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith }
  have c_op "op = 0 \/ op = 1" { assumption | arith | cases q0 >> arith }
  have c_s "s = 0 \/ s = 1" { assumption | arith | cases q0 >> arith }
  cases c_sf
  {
    cases c_op
    {
      cases c_s
      {
        simp_hyp q0; have t "decode (186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (0) (0) (d) (n) (m) (opt) (a))" { apply deca_addx_0_0_0 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 186646528 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; have t "decode (723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (0) (1) (d) (n) (m) (opt) (a))" { apply deca_addx_0_0_1 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 723517440 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_s
      {
        simp_hyp q0; have t "decode (1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (1) (0) (d) (n) (m) (opt) (a))" { apply deca_addx_0_1_0 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 1260388352 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; have t "decode (1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (0) (1) (1) (d) (n) (m) (opt) (a))" { apply deca_addx_0_1_1 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 1797259264 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
  {
    cases c_op
    {
      cases c_s
      {
        simp_hyp q0; have t "decode (2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (0) (0) (d) (n) (m) (opt) (a))" { apply deca_addx_1_0_0 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 2334130176 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; have t "decode (2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (0) (1) (d) (n) (m) (opt) (a))" { apply deca_addx_1_0_1 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 2871001088 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_s
      {
        simp_hyp q0; have t "decode (3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (1) (0) (d) (n) (m) (opt) (a))" { apply deca_addx_1_1_0 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 3407872000 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; have t "decode (3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (1) (1) (1) (d) (n) (m) (opt) (a))" { apply deca_addx_1_1_1 >> assumption | arith | simp }; have e "186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d = 3944742912 + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
qed

theorem deca_adc_0_0_0: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (436207616 + 65536 * m + 32 * n + d) = Ext (Adc (0) (0) (0) (d) (n) (m))
proof
  intro
  obtain "?w. w = 436207616 + 65536 * m + 32 * n + d" { exists "436207616 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 436207616 + 65536 * m + 32 * n + d" { assumption }
  have back "436207616 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 436207616 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 208 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 13631488 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 425984 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 104 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 52 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (425984 + 64 * m) 64 = 6656 + m /\ MOD (425984 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (13631488 + 2048 * m + n) 32 = 425984 + 64 * m /\ MOD (13631488 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 6656 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (6656 + m) 32 = 208 /\ MOD (6656 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_adc_0_0_1: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (973078528 + 65536 * m + 32 * n + d) = Ext (Adc (0) (0) (1) (d) (n) (m))
proof
  intro
  obtain "?w. w = 973078528 + 65536 * m + 32 * n + d" { exists "973078528 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 973078528 + 65536 * m + 32 * n + d" { assumption }
  have back "973078528 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 973078528 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 464 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 30408704 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 950272 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 232 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 58 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 116 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (950272 + 64 * m) 64 = 14848 + m /\ MOD (950272 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 973078528 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 973078528 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (30408704 + 2048 * m + n) 32 = 950272 + 64 * m /\ MOD (30408704 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 14848 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (14848 + m) 32 = 464 /\ MOD (14848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_adc_0_1_0: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (1509949440 + 65536 * m + 32 * n + d) = Ext (Adc (0) (1) (0) (d) (n) (m))
proof
  intro
  obtain "?w. w = 1509949440 + 65536 * m + 32 * n + d" { exists "1509949440 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 1509949440 + 65536 * m + 32 * n + d" { assumption }
  have back "1509949440 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1509949440 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 720 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47185920 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1474560 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 360 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 180 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (1474560 + 64 * m) 64 = 23040 + m /\ MOD (1474560 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1509949440 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (47185920 + 2048 * m + n) 32 = 1474560 + 64 * m /\ MOD (47185920 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 23040 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (23040 + m) 32 = 720 /\ MOD (23040 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_adc_0_1_1: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2046820352 + 65536 * m + 32 * n + d) = Ext (Adc (0) (1) (1) (d) (n) (m))
proof
  intro
  obtain "?w. w = 2046820352 + 65536 * m + 32 * n + d" { exists "2046820352 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2046820352 + 65536 * m + 32 * n + d" { assumption }
  have back "2046820352 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2046820352 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 976 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 63963136 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1998848 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 488 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 122 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 244 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (1998848 + 64 * m) 64 = 31232 + m /\ MOD (1998848 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 2046820352 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 973078528 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (63963136 + 2048 * m + n) 32 = 1998848 + 64 * m /\ MOD (63963136 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 31232 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (31232 + m) 32 = 976 /\ MOD (31232 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_adc_1_0_0: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2583691264 + 65536 * m + 32 * n + d) = Ext (Adc (1) (0) (0) (d) (n) (m))
proof
  intro
  obtain "?w. w = 2583691264 + 65536 * m + 32 * n + d" { exists "2583691264 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2583691264 + 65536 * m + 32 * n + d" { assumption }
  have back "2583691264 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2583691264 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1232 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 80740352 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2523136 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 616 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 308 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (2523136 + 64 * m) 64 = 39424 + m /\ MOD (2523136 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (80740352 + 2048 * m + n) 32 = 2523136 + 64 * m /\ MOD (80740352 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 39424 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (39424 + m) 32 = 1232 /\ MOD (39424 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_adc_1_0_1: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (3120562176 + 65536 * m + 32 * n + d) = Ext (Adc (1) (0) (1) (d) (n) (m))
proof
  intro
  obtain "?w. w = 3120562176 + 65536 * m + 32 * n + d" { exists "3120562176 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 3120562176 + 65536 * m + 32 * n + d" { assumption }
  have back "3120562176 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3120562176 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1488 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 97517568 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3047424 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 744 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 186 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 372 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (3047424 + 64 * m) 64 = 47616 + m /\ MOD (3047424 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 973078528 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 973078528 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (97517568 + 2048 * m + n) 32 = 3047424 + 64 * m /\ MOD (97517568 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 47616 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (47616 + m) 32 = 1488 /\ MOD (47616 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_adc_1_1_0: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (3657433088 + 65536 * m + 32 * n + d) = Ext (Adc (1) (1) (0) (d) (n) (m))
proof
  intro
  obtain "?w. w = 3657433088 + 65536 * m + 32 * n + d" { exists "3657433088 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 3657433088 + 65536 * m + 32 * n + d" { assumption }
  have back "3657433088 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3657433088 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1744 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114294784 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3571712 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 872 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 436 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (3571712 + 64 * m) 64 = 55808 + m /\ MOD (3571712 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1509949440 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (114294784 + 2048 * m + n) 32 = 3571712 + 64 * m /\ MOD (114294784 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 55808 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (55808 + m) 32 = 1744 /\ MOD (55808 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_adc_1_1_1: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (4194304000 + 65536 * m + 32 * n + d) = Ext (Adc (1) (1) (1) (d) (n) (m))
proof
  intro
  obtain "?w. w = 4194304000 + 65536 * m + 32 * n + d" { exists "4194304000 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 4194304000 + 65536 * m + 32 * n + d" { assumption }
  have back "4194304000 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4194304000 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 2000 /\ MOD (w) 2097152 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 131072000 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4096000 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 1000 /\ MOD (w) 4194304 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 250 /\ MOD (w) 16777216 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 500 /\ MOD (w) 8388608 = 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (4096000 + 64 * m) 64 = 64000 + m /\ MOD (4096000 + 64 * m) 64 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 2046820352 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 973078528 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 436207616 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (131072000 + 2048 * m + n) 32 = 4096000 + 64 * m /\ MOD (131072000 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 64000 + m /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (64000 + m) 32 = 2000 /\ MOD (64000 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem encw_adc: !sf op s m n d. sf < 2 ==> op < 2 ==> s < 2 ==> m < 32 ==> n < 32 ==> d < 32 ==> decode (436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d) = Ext (Adc (sf) (op) (s) (d) (n) (m))
proof
  intro_as sf op s m n d; take r0; take r1; take r2; take r3; take r4; take r5
  have c_sf "sf = 0 \/ sf = 1" { arith }
  have c_op "op = 0 \/ op = 1" { arith }
  have c_s "s = 0 \/ s = 1" { arith }
  cases c_sf
  {
    cases c_op
    {
      cases c_s
      {
        have t "decode (436207616 + 65536 * m + 32 * n + d) = Ext (Adc (0) (0) (0) (d) (n) (m))" { apply deca_adc_0_0_0 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 436207616 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (973078528 + 65536 * m + 32 * n + d) = Ext (Adc (0) (0) (1) (d) (n) (m))" { apply deca_adc_0_0_1 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 973078528 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_s
      {
        have t "decode (1509949440 + 65536 * m + 32 * n + d) = Ext (Adc (0) (1) (0) (d) (n) (m))" { apply deca_adc_0_1_0 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 1509949440 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (2046820352 + 65536 * m + 32 * n + d) = Ext (Adc (0) (1) (1) (d) (n) (m))" { apply deca_adc_0_1_1 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 2046820352 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
  {
    cases c_op
    {
      cases c_s
      {
        have t "decode (2583691264 + 65536 * m + 32 * n + d) = Ext (Adc (1) (0) (0) (d) (n) (m))" { apply deca_adc_1_0_0 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 2583691264 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (3120562176 + 65536 * m + 32 * n + d) = Ext (Adc (1) (0) (1) (d) (n) (m))" { apply deca_adc_1_0_1 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 3120562176 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_s
      {
        have t "decode (3657433088 + 65536 * m + 32 * n + d) = Ext (Adc (1) (1) (0) (d) (n) (m))" { apply deca_adc_1_1_0 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 3657433088 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (4194304000 + 65536 * m + 32 * n + d) = Ext (Adc (1) (1) (1) (d) (n) (m))" { apply deca_adc_1_1_1 >> assumption | arith | simp }; have e "436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d = 4194304000 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
qed

theorem deca_ccmp_0_0_0: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (977272832 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (0) (0) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "977272832 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "977272832 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 466 /\ MOD (w) 2097152 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 30539776 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 954368 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 233 /\ MOD (w) 4194304 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 58 /\ MOD (w) 16777216 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 37748736 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 116 /\ MOD (w) 8388608 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (954368 + 64 * v + 4 * cnd) 2 = 477184 + 32 * v + 2 * cnd /\ MOD (954368 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 61079552 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (61079552 + 4096 * v + 256 * cnd + 2 * n) 2 = 30539776 + 2048 * v + 128 * cnd + n /\ MOD (61079552 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 477184 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (477184 + 32 * v + 2 * cnd) 2 = 238592 + 16 * v + cnd /\ MOD (477184 + 32 * v + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v14 "DIV (30539776 + 2048 * v + 128 * cnd + n) 32 = 954368 + 64 * v + 4 * cnd /\ MOD (30539776 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 14912 + v /\ MOD (w) 65536 = 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (14912 + v) 32 = 466 /\ MOD (14912 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 238592 + 16 * v + cnd /\ MOD (w) 4096 = 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (238592 + 16 * v + cnd) 16 = 14912 + v /\ MOD (238592 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ccmp_0_0_1: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (977274880 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (0) (1) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "977274880 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "977274880 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 466 /\ MOD (w) 2097152 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 30539840 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 954370 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 233 /\ MOD (w) 4194304 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 58 /\ MOD (w) 16777216 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 14 /\ MOD (w) 67108864 = 37750784 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 116 /\ MOD (w) 8388608 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (954370 + 64 * v + 4 * cnd) 2 = 477185 + 32 * v + 2 * cnd /\ MOD (954370 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 61079680 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (61079680 + 4096 * v + 256 * cnd + 2 * n) 2 = 30539840 + 2048 * v + 128 * cnd + n /\ MOD (61079680 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 477185 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (477185 + 32 * v + 2 * cnd) 2 = 238592 + 16 * v + cnd /\ MOD (477185 + 32 * v + 2 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v14 "DIV (30539840 + 2048 * v + 128 * cnd + n) 32 = 954370 + 64 * v + 4 * cnd /\ MOD (30539840 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 14912 + v /\ MOD (w) 65536 = 2048 + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (14912 + v) 32 = 466 /\ MOD (14912 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 238592 + 16 * v + cnd /\ MOD (w) 4096 = 2048 + 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (238592 + 16 * v + cnd) 16 = 14912 + v /\ MOD (238592 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ccmp_0_1_0: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (2051014656 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (1) (0) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 2051014656 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "2051014656 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 2051014656 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "2051014656 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2051014656 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 978 /\ MOD (w) 2097152 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 64094208 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2002944 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 489 /\ MOD (w) 4194304 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 122 /\ MOD (w) 16777216 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 37748736 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 244 /\ MOD (w) 8388608 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (2002944 + 64 * v + 4 * cnd) 2 = 1001472 + 32 * v + 2 * cnd /\ MOD (2002944 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 128188416 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (128188416 + 4096 * v + 256 * cnd + 2 * n) 2 = 64094208 + 2048 * v + 128 * cnd + n /\ MOD (128188416 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 2051014656 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 1001472 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (1001472 + 32 * v + 2 * cnd) 2 = 500736 + 16 * v + cnd /\ MOD (1001472 + 32 * v + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v14 "DIV (64094208 + 2048 * v + 128 * cnd + n) 32 = 2002944 + 64 * v + 4 * cnd /\ MOD (64094208 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 31296 + v /\ MOD (w) 65536 = 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (31296 + v) 32 = 978 /\ MOD (31296 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 500736 + 16 * v + cnd /\ MOD (w) 4096 = 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (500736 + 16 * v + cnd) 16 = 31296 + v /\ MOD (500736 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ccmp_0_1_1: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (2051016704 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (1) (1) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 2051016704 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "2051016704 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 2051016704 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "2051016704 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2051016704 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 978 /\ MOD (w) 2097152 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 64094272 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2002946 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 489 /\ MOD (w) 4194304 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 122 /\ MOD (w) 16777216 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 30 /\ MOD (w) 67108864 = 37750784 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 244 /\ MOD (w) 8388608 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (2002946 + 64 * v + 4 * cnd) 2 = 1001473 + 32 * v + 2 * cnd /\ MOD (2002946 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 128188544 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (128188544 + 4096 * v + 256 * cnd + 2 * n) 2 = 64094272 + 2048 * v + 128 * cnd + n /\ MOD (128188544 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 2051016704 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 1001473 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (1001473 + 32 * v + 2 * cnd) 2 = 500736 + 16 * v + cnd /\ MOD (1001473 + 32 * v + 2 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v14 "DIV (64094272 + 2048 * v + 128 * cnd + n) 32 = 2002946 + 64 * v + 4 * cnd /\ MOD (64094272 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 31296 + v /\ MOD (w) 65536 = 2048 + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (31296 + v) 32 = 978 /\ MOD (31296 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 500736 + 16 * v + cnd /\ MOD (w) 4096 = 2048 + 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (500736 + 16 * v + cnd) 16 = 31296 + v /\ MOD (500736 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ccmp_1_0_0: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (3124756480 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (0) (0) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 3124756480 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "3124756480 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 3124756480 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "3124756480 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3124756480 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1490 /\ MOD (w) 2097152 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 97648640 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3051520 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 745 /\ MOD (w) 4194304 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 186 /\ MOD (w) 16777216 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 37748736 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 372 /\ MOD (w) 8388608 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (3051520 + 64 * v + 4 * cnd) 2 = 1525760 + 32 * v + 2 * cnd /\ MOD (3051520 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 195297280 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (195297280 + 4096 * v + 256 * cnd + 2 * n) 2 = 97648640 + 2048 * v + 128 * cnd + n /\ MOD (195297280 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 1525760 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (1525760 + 32 * v + 2 * cnd) 2 = 762880 + 16 * v + cnd /\ MOD (1525760 + 32 * v + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v14 "DIV (97648640 + 2048 * v + 128 * cnd + n) 32 = 3051520 + 64 * v + 4 * cnd /\ MOD (97648640 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 47680 + v /\ MOD (w) 65536 = 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (47680 + v) 32 = 1490 /\ MOD (47680 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 762880 + 16 * v + cnd /\ MOD (w) 4096 = 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (762880 + 16 * v + cnd) 16 = 47680 + v /\ MOD (762880 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ccmp_1_0_1: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (3124758528 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (0) (1) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 3124758528 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "3124758528 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 3124758528 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "3124758528 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3124758528 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1490 /\ MOD (w) 2097152 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 97648704 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3051522 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 745 /\ MOD (w) 4194304 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 186 /\ MOD (w) 16777216 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 46 /\ MOD (w) 67108864 = 37750784 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 372 /\ MOD (w) 8388608 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (3051522 + 64 * v + 4 * cnd) 2 = 1525761 + 32 * v + 2 * cnd /\ MOD (3051522 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 195297408 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (195297408 + 4096 * v + 256 * cnd + 2 * n) 2 = 97648704 + 2048 * v + 128 * cnd + n /\ MOD (195297408 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 1525761 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (1525761 + 32 * v + 2 * cnd) 2 = 762880 + 16 * v + cnd /\ MOD (1525761 + 32 * v + 2 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v14 "DIV (97648704 + 2048 * v + 128 * cnd + n) 32 = 3051522 + 64 * v + 4 * cnd /\ MOD (97648704 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 47680 + v /\ MOD (w) 65536 = 2048 + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (47680 + v) 32 = 1490 /\ MOD (47680 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 762880 + 16 * v + cnd /\ MOD (w) 4096 = 2048 + 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (762880 + 16 * v + cnd) 16 = 47680 + v /\ MOD (762880 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ccmp_1_1_0: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (4198498304 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (1) (0) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 4198498304 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "4198498304 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 4198498304 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "4198498304 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4198498304 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 2002 /\ MOD (w) 2097152 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 131203072 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4100096 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 1001 /\ MOD (w) 4194304 = 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 250 /\ MOD (w) 16777216 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 37748736 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 500 /\ MOD (w) 8388608 = 4194304 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (4100096 + 64 * v + 4 * cnd) 2 = 2050048 + 32 * v + 2 * cnd /\ MOD (4100096 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 262406144 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (262406144 + 4096 * v + 256 * cnd + 2 * n) 2 = 131203072 + 2048 * v + 128 * cnd + n /\ MOD (262406144 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 2051014656 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 2050048 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (2050048 + 32 * v + 2 * cnd) 2 = 1025024 + 16 * v + cnd /\ MOD (2050048 + 32 * v + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v14 "DIV (131203072 + 2048 * v + 128 * cnd + n) 32 = 4100096 + 64 * v + 4 * cnd /\ MOD (131203072 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 64064 + v /\ MOD (w) 65536 = 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (64064 + v) 32 = 2002 /\ MOD (64064 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 1025024 + 16 * v + cnd /\ MOD (w) 4096 = 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (1025024 + 16 * v + cnd) 16 = 64064 + v /\ MOD (1025024 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem deca_ccmp_1_1_1: !v cnd n f. v < 32 ==> cnd < 16 ==> n < 32 ==> f < 16 ==> decode (4198500352 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (1) (1) (n) (v) (cnd) (f))
proof
  intro
  obtain "?w. w = 4198500352 + 65536 * v + 4096 * cnd + 32 * n + f" { exists "4198500352 + 65536 * v + 4096 * cnd + 32 * n + f"; simp }
  have we0 "w = 4198500352 + 65536 * v + 4096 * cnd + 32 * n + f" { assumption }
  have back "4198500352 + 65536 * v + 4096 * cnd + 32 * n + f = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 4198500352 + 65536 * v + 4096 * cnd + 32 * n + f" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 2002 /\ MOD (w) 2097152 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 131203136 + 2048 * v + 128 * cnd + n /\ MOD (w) 32 = f" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4100098 + 64 * v + 4 * cnd /\ MOD (w) 1024 = 32 * n + f" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 1001 /\ MOD (w) 4194304 = 2048 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 250 /\ MOD (w) 16777216 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 62 /\ MOD (w) 67108864 = 37750784 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 500 /\ MOD (w) 8388608 = 4196352 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v7 "DIV (4100098 + 64 * v + 4 * cnd) 2 = 2050049 + 32 * v + 2 * cnd /\ MOD (4100098 + 64 * v + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 16 = 262406272 + 4096 * v + 256 * cnd + 2 * n /\ MOD (w) 16 = f" { apply div_is { arith } { arith } }
  have v9 "DIV (262406272 + 4096 * v + 256 * cnd + 2 * n) 2 = 131203136 + 2048 * v + 128 * cnd + n /\ MOD (262406272 + 4096 * v + 256 * cnd + 2 * n) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 2051016704 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2048 = 2050049 + 32 * v + 2 * cnd /\ MOD (w) 2048 = 32 * n + f" { apply div_is { arith } { arith } }
  have v13 "DIV (2050049 + 32 * v + 2 * cnd) 2 = 1025024 + 16 * v + cnd /\ MOD (2050049 + 32 * v + 2 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v14 "DIV (131203136 + 2048 * v + 128 * cnd + n) 32 = 4100098 + 64 * v + 4 * cnd /\ MOD (131203136 + 2048 * v + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 65536 = 64064 + v /\ MOD (w) 65536 = 2048 + 4096 * cnd + 32 * n + f" { apply div_is { arith } { arith } }
  have v16 "DIV (64064 + v) 32 = 2002 /\ MOD (64064 + v) 32 = v" { apply div_is { arith } { arith } }
  have v17 "DIV (w) 4096 = 1025024 + 16 * v + cnd /\ MOD (w) 4096 = 2048 + 32 * n + f" { apply div_is { arith } { arith } }
  have v18 "DIV (1025024 + 16 * v + cnd) 16 = 64064 + v /\ MOD (1025024 + 16 * v + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
qed

theorem encw_ccmp: !sf op v cnd im n f. sf < 2 ==> op < 2 ==> v < 32 ==> cnd < 16 ==> im < 2 ==> n < 32 ==> f < 16 ==> decode (977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f) = Ext (Ccmp (sf) (op) (im) (n) (v) (cnd) (f))
proof
  intro_as sf op v cnd im n f; take r0; take r1; take r2; take r3; take r4; take r5; take r6
  have c_sf "sf = 0 \/ sf = 1" { arith }
  have c_op "op = 0 \/ op = 1" { arith }
  have c_im "im = 0 \/ im = 1" { arith }
  cases c_sf
  {
    cases c_op
    {
      cases c_im
      {
        have t "decode (977272832 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (0) (0) (n) (v) (cnd) (f))" { apply deca_ccmp_0_0_0 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 977272832 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (977274880 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (0) (1) (n) (v) (cnd) (f))" { apply deca_ccmp_0_0_1 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 977274880 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_im
      {
        have t "decode (2051014656 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (1) (0) (n) (v) (cnd) (f))" { apply deca_ccmp_0_1_0 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 2051014656 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (2051016704 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (0) (1) (1) (n) (v) (cnd) (f))" { apply deca_ccmp_0_1_1 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 2051016704 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
    }
  }
  {
    cases c_op
    {
      cases c_im
      {
        have t "decode (3124756480 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (0) (0) (n) (v) (cnd) (f))" { apply deca_ccmp_1_0_0 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 3124756480 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (3124758528 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (0) (1) (n) (v) (cnd) (f))" { apply deca_ccmp_1_0_1 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 3124758528 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_im
      {
        have t "decode (4198498304 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (1) (0) (n) (v) (cnd) (f))" { apply deca_ccmp_1_1_0 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 4198498304 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
      {
        have t "decode (4198500352 + 65536 * v + 4096 * cnd + 32 * n + f) = Ext (Ccmp (1) (1) (1) (n) (v) (cnd) (f))" { apply deca_ccmp_1_1_1 >> assumption | arith | simp }; have e "977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f = 4198500352 + 65536 * v + 4096 * cnd + 32 * n + f" { arith }; rewrite [e, t]; simp
      }
    }
  }
qed

theorem deca_csel_0_0_0: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> decode (444596224 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (0) (0) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "444596224 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "444596224 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 212 /\ MOD (w) 2097152 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 13893632 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 434176 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 106 /\ MOD (w) 4194304 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 217088 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (217088 + 32 * m + 2 * cnd) 2 = 108544 + 16 * m + cnd /\ MOD (217088 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (434176 + 64 * m + 4 * cnd) 2 = 217088 + 32 * m + 2 * cnd /\ MOD (434176 + 64 * m + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v12 "DIV (13893632 + 2048 * m + 128 * cnd + n) 32 = 434176 + 64 * m + 4 * cnd /\ MOD (13893632 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 6784 + m /\ MOD (w) 65536 = 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (6784 + m) 32 = 212 /\ MOD (6784 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 108544 + 16 * m + cnd /\ MOD (w) 4096 = 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (108544 + 16 * m + cnd) 16 = 6784 + m /\ MOD (108544 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem deca_csel_0_0_1: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> decode (444597248 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (0) (1) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "444597248 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "444597248 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 212 /\ MOD (w) 2097152 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 13893664 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 434177 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 106 /\ MOD (w) 4194304 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 8389632 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 41944064 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 217088 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (217088 + 32 * m + 2 * cnd) 2 = 108544 + 16 * m + cnd /\ MOD (217088 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (434177 + 64 * m + 4 * cnd) 2 = 217088 + 32 * m + 2 * cnd /\ MOD (434177 + 64 * m + 4 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (13893664 + 2048 * m + 128 * cnd + n) 32 = 434177 + 64 * m + 4 * cnd /\ MOD (13893664 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 6784 + m /\ MOD (w) 65536 = 1024 + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (6784 + m) 32 = 212 /\ MOD (6784 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 108544 + 16 * m + cnd /\ MOD (w) 4096 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (108544 + 16 * m + cnd) 16 = 6784 + m /\ MOD (108544 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem deca_csel_0_1_0: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> decode (1518338048 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (1) (0) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 1518338048 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "1518338048 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 1518338048 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "1518338048 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1518338048 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 724 /\ MOD (w) 2097152 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47448064 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1482752 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 362 /\ MOD (w) 4194304 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 181 /\ MOD (w) 8388608 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 741376 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (741376 + 32 * m + 2 * cnd) 2 = 370688 + 16 * m + cnd /\ MOD (741376 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1518338048 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (1482752 + 64 * m + 4 * cnd) 2 = 741376 + 32 * m + 2 * cnd /\ MOD (1482752 + 64 * m + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v12 "DIV (47448064 + 2048 * m + 128 * cnd + n) 32 = 1482752 + 64 * m + 4 * cnd /\ MOD (47448064 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 23168 + m /\ MOD (w) 65536 = 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (23168 + m) 32 = 724 /\ MOD (23168 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 370688 + 16 * m + cnd /\ MOD (w) 4096 = 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (370688 + 16 * m + cnd) 16 = 23168 + m /\ MOD (370688 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem deca_csel_0_1_1: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> decode (1518339072 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (1) (1) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 1518339072 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "1518339072 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 1518339072 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "1518339072 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1518339072 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 724 /\ MOD (w) 2097152 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47448096 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1482753 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 362 /\ MOD (w) 4194304 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 8389632 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 41944064 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 181 /\ MOD (w) 8388608 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 741376 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (741376 + 32 * m + 2 * cnd) 2 = 370688 + 16 * m + cnd /\ MOD (741376 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1518339072 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (1482753 + 64 * m + 4 * cnd) 2 = 741376 + 32 * m + 2 * cnd /\ MOD (1482753 + 64 * m + 4 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (47448096 + 2048 * m + 128 * cnd + n) 32 = 1482753 + 64 * m + 4 * cnd /\ MOD (47448096 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 23168 + m /\ MOD (w) 65536 = 1024 + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (23168 + m) 32 = 724 /\ MOD (23168 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 370688 + 16 * m + cnd /\ MOD (w) 4096 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (370688 + 16 * m + cnd) 16 = 23168 + m /\ MOD (370688 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem deca_csel_1_0_0: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> decode (2592079872 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (0) (0) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 2592079872 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "2592079872 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 2592079872 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "2592079872 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2592079872 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1236 /\ MOD (w) 2097152 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81002496 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2531328 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 618 /\ MOD (w) 4194304 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 309 /\ MOD (w) 8388608 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 1265664 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1265664 + 32 * m + 2 * cnd) 2 = 632832 + 16 * m + cnd /\ MOD (1265664 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (2531328 + 64 * m + 4 * cnd) 2 = 1265664 + 32 * m + 2 * cnd /\ MOD (2531328 + 64 * m + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v12 "DIV (81002496 + 2048 * m + 128 * cnd + n) 32 = 2531328 + 64 * m + 4 * cnd /\ MOD (81002496 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 39552 + m /\ MOD (w) 65536 = 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (39552 + m) 32 = 1236 /\ MOD (39552 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 632832 + 16 * m + cnd /\ MOD (w) 4096 = 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (632832 + 16 * m + cnd) 16 = 39552 + m /\ MOD (632832 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem deca_csel_1_0_1: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> (~(((n + (128 * cnd)) + (2048 * m)) = 63647)) ==> (~(((n + (128 * cnd)) + (2048 * m)) = 63775)) ==> decode (2592080896 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (0) (1) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 2592080896 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "2592080896 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 2592080896 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "2592080896 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2592080896 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1236 /\ MOD (w) 2097152 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81002528 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2531329 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 618 /\ MOD (w) 4194304 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 8389632 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 41944064 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 309 /\ MOD (w) 8388608 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 1265664 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1265664 + 32 * m + 2 * cnd) 2 = 632832 + 16 * m + cnd /\ MOD (1265664 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (2531329 + 64 * m + 4 * cnd) 2 = 1265664 + 32 * m + 2 * cnd /\ MOD (2531329 + 64 * m + 4 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (81002528 + 2048 * m + 128 * cnd + n) 32 = 2531329 + 64 * m + 4 * cnd /\ MOD (81002528 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 39552 + m /\ MOD (w) 65536 = 1024 + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (39552 + m) 32 = 1236 /\ MOD (39552 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 632832 + 16 * m + cnd /\ MOD (w) 4096 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (632832 + 16 * m + cnd) 16 = 39552 + m /\ MOD (632832 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h7 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem deca_csel_1_1_0: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> decode (3665821696 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (1) (0) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 3665821696 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "3665821696 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 3665821696 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "3665821696 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3665821696 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1748 /\ MOD (w) 2097152 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114556928 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3579904 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 874 /\ MOD (w) 4194304 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 1789952 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1789952 + 32 * m + 2 * cnd) 2 = 894976 + 16 * m + cnd /\ MOD (1789952 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1518338048 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (3579904 + 64 * m + 4 * cnd) 2 = 1789952 + 32 * m + 2 * cnd /\ MOD (3579904 + 64 * m + 4 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v12 "DIV (114556928 + 2048 * m + 128 * cnd + n) 32 = 3579904 + 64 * m + 4 * cnd /\ MOD (114556928 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 55936 + m /\ MOD (w) 65536 = 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (55936 + m) 32 = 1748 /\ MOD (55936 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 894976 + 16 * m + cnd /\ MOD (w) 4096 = 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (894976 + 16 * m + cnd) 16 = 55936 + m /\ MOD (894976 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem deca_csel_1_1_1: !m cnd n d. m < 32 ==> cnd < 16 ==> n < 32 ==> d < 32 ==> decode (3665822720 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (1) (1) (d) (n) (m) (cnd))
proof
  intro
  obtain "?w. w = 3665822720 + 65536 * m + 4096 * cnd + 32 * n + d" { exists "3665822720 + 65536 * m + 4096 * cnd + 32 * n + d"; simp }
  have we0 "w = 3665822720 + 65536 * m + 4096 * cnd + 32 * n + d" { assumption }
  have back "3665822720 + 65536 * m + 4096 * cnd + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3665822720 + 65536 * m + 4096 * cnd + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1748 /\ MOD (w) 2097152 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114556960 + 2048 * m + 128 * cnd + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3579905 + 64 * m + 4 * cnd /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 874 /\ MOD (w) 4194304 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 8389632 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 41944064 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 1024 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2048 = 1789952 + 32 * m + 2 * cnd /\ MOD (w) 2048 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1789952 + 32 * m + 2 * cnd) 2 = 894976 + 16 * m + cnd /\ MOD (1789952 + 32 * m + 2 * cnd) 2 = 0" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1518339072 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (3579905 + 64 * m + 4 * cnd) 2 = 1789952 + 32 * m + 2 * cnd /\ MOD (3579905 + 64 * m + 4 * cnd) 2 = 1" { apply div_is { arith } { arith } }
  have v12 "DIV (114556960 + 2048 * m + 128 * cnd + n) 32 = 3579905 + 64 * m + 4 * cnd /\ MOD (114556960 + 2048 * m + 128 * cnd + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 65536 = 55936 + m /\ MOD (w) 65536 = 1024 + 4096 * cnd + 32 * n + d" { apply div_is { arith } { arith } }
  have v14 "DIV (55936 + m) 32 = 1748 /\ MOD (55936 + m) 32 = m" { apply div_is { arith } { arith } }
  have v15 "DIV (w) 4096 = 894976 + 16 * m + cnd /\ MOD (w) 4096 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v16 "DIV (894976 + 16 * m + cnd) 16 = 55936 + m /\ MOD (894976 + 16 * m + cnd) 16 = cnd" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]
qed

theorem encw_csel: !sf op m cnd o2 n d. sf < 2 ==> op < 2 ==> m < 32 ==> cnd < 16 ==> o2 < 2 ==> n < 32 ==> d < 32 ==> (~(sf = 1 /\ op = 0 /\ o2 = 1 /\ n + 128 * cnd + 2048 * m = 63647)) ==> (~(sf = 1 /\ op = 0 /\ o2 = 1 /\ n + 128 * cnd + 2048 * m = 63775)) ==> decode (444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d) = Ext (Csel (sf) (op) (o2) (d) (n) (m) (cnd))
proof
  intro_as sf op m cnd o2 n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take q0; take q1
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_op "op = 0 \/ op = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_o2 "o2 = 0 \/ o2 = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  cases c_sf
  {
    cases c_op
    {
      cases c_o2
      {
        simp_hyp q0; simp_hyp q1; have t "decode (444596224 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (0) (0) (d) (n) (m) (cnd))" { apply deca_csel_0_0_0 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 444596224 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (444597248 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (0) (1) (d) (n) (m) (cnd))" { apply deca_csel_0_0_1 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 444597248 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_o2
      {
        simp_hyp q0; simp_hyp q1; have t "decode (1518338048 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (1) (0) (d) (n) (m) (cnd))" { apply deca_csel_0_1_0 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 1518338048 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (1518339072 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (0) (1) (1) (d) (n) (m) (cnd))" { apply deca_csel_0_1_1 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 1518339072 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
  {
    cases c_op
    {
      cases c_o2
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2592079872 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (0) (0) (d) (n) (m) (cnd))" { apply deca_csel_1_0_0 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 2592079872 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2592080896 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (0) (1) (d) (n) (m) (cnd))" { apply deca_csel_1_0_1 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 2592080896 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_o2
      {
        simp_hyp q0; simp_hyp q1; have t "decode (3665821696 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (1) (0) (d) (n) (m) (cnd))" { apply deca_csel_1_1_0 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 3665821696 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (3665822720 + 65536 * m + 4096 * cnd + 32 * n + d) = Ext (Csel (1) (1) (1) (d) (n) (m) (cnd))" { apply deca_csel_1_1_1 >> assumption | arith | simp }; have e "444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d = 3665822720 + 65536 * m + 4096 * cnd + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
qed

theorem deca_dp1_0_0: !n d. n < 32 ==> d < 32 ==> decode (1522532352 + 32 * n + d) = Ext (Dp1 (0) (0) (d) (n))
proof
  intro
  obtain "?w. w = 1522532352 + 32 * n + d" { exists "1522532352 + 32 * n + d"; simp }
  have we0 "w = 1522532352 + 32 * n + d" { assumption }
  have back "1522532352 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1522532352 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 726 /\ MOD (w) 2097152 = 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47579136 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1486848 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 363 /\ MOD (w) 4194304 = 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 12582912 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 46137344 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 181 /\ MOD (w) 8388608 = 4194304 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 23232 /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1522532352 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (47579136 + n) 32 = 1486848 /\ MOD (47579136 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_0_1: !n d. n < 32 ==> d < 32 ==> decode (1522533376 + 32 * n + d) = Ext (Dp1 (0) (1) (d) (n))
proof
  intro
  obtain "?w. w = 1522533376 + 32 * n + d" { exists "1522533376 + 32 * n + d"; simp }
  have we0 "w = 1522533376 + 32 * n + d" { assumption }
  have back "1522533376 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1522533376 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 726 /\ MOD (w) 2097152 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47579168 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1486849 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 363 /\ MOD (w) 4194304 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 12583936 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 46138368 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 181 /\ MOD (w) 8388608 = 4195328 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 23232 /\ MOD (w) 65536 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1522533376 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (47579168 + n) 32 = 1486849 /\ MOD (47579168 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_0_2: !n d. n < 32 ==> d < 32 ==> decode (1522534400 + 32 * n + d) = Ext (Dp1 (0) (2) (d) (n))
proof
  intro
  obtain "?w. w = 1522534400 + 32 * n + d" { exists "1522534400 + 32 * n + d"; simp }
  have we0 "w = 1522534400 + 32 * n + d" { assumption }
  have back "1522534400 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1522534400 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 726 /\ MOD (w) 2097152 = 2048 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47579200 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1486850 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 363 /\ MOD (w) 4194304 = 2048 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 12584960 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 46139392 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 181 /\ MOD (w) 8388608 = 4196352 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 23232 /\ MOD (w) 65536 = 2048 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1522534400 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (47579200 + n) 32 = 1486850 /\ MOD (47579200 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_0_4: !n d. n < 32 ==> d < 32 ==> decode (1522536448 + 32 * n + d) = Ext (Dp1 (0) (4) (d) (n))
proof
  intro
  obtain "?w. w = 1522536448 + 32 * n + d" { exists "1522536448 + 32 * n + d"; simp }
  have we0 "w = 1522536448 + 32 * n + d" { assumption }
  have back "1522536448 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1522536448 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 726 /\ MOD (w) 2097152 = 4096 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47579264 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1486852 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 363 /\ MOD (w) 4194304 = 4096 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 12587008 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 46141440 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 181 /\ MOD (w) 8388608 = 4198400 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 23232 /\ MOD (w) 65536 = 4096 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1522536448 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (47579264 + n) 32 = 1486852 /\ MOD (47579264 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_0_5: !n d. n < 32 ==> d < 32 ==> decode (1522537472 + 32 * n + d) = Ext (Dp1 (0) (5) (d) (n))
proof
  intro
  obtain "?w. w = 1522537472 + 32 * n + d" { exists "1522537472 + 32 * n + d"; simp }
  have we0 "w = 1522537472 + 32 * n + d" { assumption }
  have back "1522537472 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1522537472 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 726 /\ MOD (w) 2097152 = 5120 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 47579296 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1486853 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 363 /\ MOD (w) 4194304 = 5120 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 90 /\ MOD (w) 16777216 = 12588032 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 46142464 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 181 /\ MOD (w) 8388608 = 4199424 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 23232 /\ MOD (w) 65536 = 5120 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1522537472 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (47579296 + n) 32 = 1486853 /\ MOD (47579296 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_1_0: !n d. n < 32 ==> d < 32 ==> decode (3670016000 + 32 * n + d) = Ext (Dp1 (1) (0) (d) (n))
proof
  intro
  obtain "?w. w = 3670016000 + 32 * n + d" { exists "3670016000 + 32 * n + d"; simp }
  have we0 "w = 3670016000 + 32 * n + d" { assumption }
  have back "3670016000 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3670016000 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1750 /\ MOD (w) 2097152 = 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114688000 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3584000 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 875 /\ MOD (w) 4194304 = 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 12582912 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 46137344 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 4194304 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 56000 /\ MOD (w) 65536 = 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1522532352 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (114688000 + n) 32 = 3584000 /\ MOD (114688000 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_1_1: !n d. n < 32 ==> d < 32 ==> decode (3670017024 + 32 * n + d) = Ext (Dp1 (1) (1) (d) (n))
proof
  intro
  obtain "?w. w = 3670017024 + 32 * n + d" { exists "3670017024 + 32 * n + d"; simp }
  have we0 "w = 3670017024 + 32 * n + d" { assumption }
  have back "3670017024 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3670017024 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1750 /\ MOD (w) 2097152 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114688032 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3584001 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 875 /\ MOD (w) 4194304 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 12583936 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 46138368 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 4195328 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 56000 /\ MOD (w) 65536 = 1024 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1522533376 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (114688032 + n) 32 = 3584001 /\ MOD (114688032 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_1_2: !n d. n < 32 ==> d < 32 ==> decode (3670018048 + 32 * n + d) = Ext (Dp1 (1) (2) (d) (n))
proof
  intro
  obtain "?w. w = 3670018048 + 32 * n + d" { exists "3670018048 + 32 * n + d"; simp }
  have we0 "w = 3670018048 + 32 * n + d" { assumption }
  have back "3670018048 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3670018048 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1750 /\ MOD (w) 2097152 = 2048 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114688064 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3584002 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 875 /\ MOD (w) 4194304 = 2048 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 12584960 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 46139392 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 4196352 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 56000 /\ MOD (w) 65536 = 2048 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1522534400 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (114688064 + n) 32 = 3584002 /\ MOD (114688064 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_1_3: !n d. n < 32 ==> d < 32 ==> decode (3670019072 + 32 * n + d) = Ext (Dp1 (1) (3) (d) (n))
proof
  intro
  obtain "?w. w = 3670019072 + 32 * n + d" { exists "3670019072 + 32 * n + d"; simp }
  have we0 "w = 3670019072 + 32 * n + d" { assumption }
  have back "3670019072 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3670019072 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1750 /\ MOD (w) 2097152 = 3072 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114688096 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3584003 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 875 /\ MOD (w) 4194304 = 3072 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 12585984 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 46140416 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 4197376 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 56000 /\ MOD (w) 65536 = 3072 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1522535424 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (114688096 + n) 32 = 3584003 /\ MOD (114688096 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_1_4: !n d. n < 32 ==> d < 32 ==> decode (3670020096 + 32 * n + d) = Ext (Dp1 (1) (4) (d) (n))
proof
  intro
  obtain "?w. w = 3670020096 + 32 * n + d" { exists "3670020096 + 32 * n + d"; simp }
  have we0 "w = 3670020096 + 32 * n + d" { assumption }
  have back "3670020096 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3670020096 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1750 /\ MOD (w) 2097152 = 4096 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114688128 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3584004 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 875 /\ MOD (w) 4194304 = 4096 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 12587008 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 46141440 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 4198400 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 56000 /\ MOD (w) 65536 = 4096 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1522536448 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (114688128 + n) 32 = 3584004 /\ MOD (114688128 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem deca_dp1_1_5: !n d. n < 32 ==> d < 32 ==> decode (3670021120 + 32 * n + d) = Ext (Dp1 (1) (5) (d) (n))
proof
  intro
  obtain "?w. w = 3670021120 + 32 * n + d" { exists "3670021120 + 32 * n + d"; simp }
  have we0 "w = 3670021120 + 32 * n + d" { assumption }
  have back "3670021120 + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3670021120 + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1750 /\ MOD (w) 2097152 = 5120 + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 114688160 + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3584005 /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 875 /\ MOD (w) 4194304 = 5120 + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 218 /\ MOD (w) 16777216 = 12588032 + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 54 /\ MOD (w) 67108864 = 46142464 + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 437 /\ MOD (w) 8388608 = 4199424 + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 56000 /\ MOD (w) 65536 = 5120 + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1522537472 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (114688160 + n) 32 = 3584005 /\ MOD (114688160 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
qed

theorem encw_dp1: !sf opc n d. sf < 2 ==> opc < 64 ==> n < 32 ==> d < 32 ==> (opc <= 5) ==> (sf = 1 \/ ~(opc = 3)) ==> decode (1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d) = Ext (Dp1 (sf) (opc) (d) (n))
proof
  intro_as sf opc n d; take r0; take r1; take r2; take r3; take q0; take q1
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_opc "opc = 0 \/ opc = 1 \/ opc = 2 \/ opc = 3 \/ opc = 4 \/ opc = 5" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  cases c_sf
  {
    cases c_opc
    {
      simp_hyp q0; simp_hyp q1; have t "decode (1522532352 + 32 * n + d) = Ext (Dp1 (0) (0) (d) (n))" { apply deca_dp1_0_0 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 1522532352 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (1522533376 + 32 * n + d) = Ext (Dp1 (0) (1) (d) (n))" { apply deca_dp1_0_1 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 1522533376 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (1522534400 + 32 * n + d) = Ext (Dp1 (0) (2) (d) (n))" { apply deca_dp1_0_2 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 1522534400 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (1522536448 + 32 * n + d) = Ext (Dp1 (0) (4) (d) (n))" { apply deca_dp1_0_4 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 1522536448 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (1522537472 + 32 * n + d) = Ext (Dp1 (0) (5) (d) (n))" { apply deca_dp1_0_5 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 1522537472 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
  }
  {
    cases c_opc
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3670016000 + 32 * n + d) = Ext (Dp1 (1) (0) (d) (n))" { apply deca_dp1_1_0 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 3670016000 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3670017024 + 32 * n + d) = Ext (Dp1 (1) (1) (d) (n))" { apply deca_dp1_1_1 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 3670017024 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3670018048 + 32 * n + d) = Ext (Dp1 (1) (2) (d) (n))" { apply deca_dp1_1_2 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 3670018048 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3670019072 + 32 * n + d) = Ext (Dp1 (1) (3) (d) (n))" { apply deca_dp1_1_3 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 3670019072 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3670020096 + 32 * n + d) = Ext (Dp1 (1) (4) (d) (n))" { apply deca_dp1_1_4 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 3670020096 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (3670021120 + 32 * n + d) = Ext (Dp1 (1) (5) (d) (n))" { apply deca_dp1_1_5 >> assumption | arith | simp }; have e "1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d = 3670021120 + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
  }
qed

theorem deca_dp2_0_2: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (448792576 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (2) (d) (n) (m))
proof
  intro
  obtain "?w. w = 448792576 + 65536 * m + 32 * n + d" { exists "448792576 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 448792576 + 65536 * m + 32 * n + d" { assumption }
  have back "448792576 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 448792576 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 214 /\ MOD (w) 2097152 = 2048 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14024768 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 438274 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 107 /\ MOD (w) 4194304 = 2048 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 12584960 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 46139392 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 4196352 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (438274 + 64 * m) 64 = 6848 + m /\ MOD (438274 + 64 * m) 64 = 2" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 448792576 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (14024768 + 2048 * m + n) 32 = 438274 + 64 * m /\ MOD (14024768 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 6848 + m /\ MOD (w) 65536 = 2048 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (6848 + m) 32 = 214 /\ MOD (6848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_0_3: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (448793600 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (3) (d) (n) (m))
proof
  intro
  obtain "?w. w = 448793600 + 65536 * m + 32 * n + d" { exists "448793600 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 448793600 + 65536 * m + 32 * n + d" { assumption }
  have back "448793600 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 448793600 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 214 /\ MOD (w) 2097152 = 3072 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14024800 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 438275 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 107 /\ MOD (w) 4194304 = 3072 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 12585984 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 46140416 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 4197376 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (438275 + 64 * m) 64 = 6848 + m /\ MOD (438275 + 64 * m) 64 = 3" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 448793600 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (14024800 + 2048 * m + n) 32 = 438275 + 64 * m /\ MOD (14024800 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 6848 + m /\ MOD (w) 65536 = 3072 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (6848 + m) 32 = 214 /\ MOD (6848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_0_8: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (448798720 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (8) (d) (n) (m))
proof
  intro
  obtain "?w. w = 448798720 + 65536 * m + 32 * n + d" { exists "448798720 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 448798720 + 65536 * m + 32 * n + d" { assumption }
  have back "448798720 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 448798720 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 214 /\ MOD (w) 2097152 = 8192 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14024960 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 438280 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 107 /\ MOD (w) 4194304 = 8192 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 12591104 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 46145536 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 4202496 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (438280 + 64 * m) 64 = 6848 + m /\ MOD (438280 + 64 * m) 64 = 8" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 448798720 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (14024960 + 2048 * m + n) 32 = 438280 + 64 * m /\ MOD (14024960 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 6848 + m /\ MOD (w) 65536 = 8192 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (6848 + m) 32 = 214 /\ MOD (6848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_0_9: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (448799744 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (9) (d) (n) (m))
proof
  intro
  obtain "?w. w = 448799744 + 65536 * m + 32 * n + d" { exists "448799744 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 448799744 + 65536 * m + 32 * n + d" { assumption }
  have back "448799744 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 448799744 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 214 /\ MOD (w) 2097152 = 9216 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14024992 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 438281 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 107 /\ MOD (w) 4194304 = 9216 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 12592128 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 46146560 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 4203520 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (438281 + 64 * m) 64 = 6848 + m /\ MOD (438281 + 64 * m) 64 = 9" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 448799744 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (14024992 + 2048 * m + n) 32 = 438281 + 64 * m /\ MOD (14024992 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 6848 + m /\ MOD (w) 65536 = 9216 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (6848 + m) 32 = 214 /\ MOD (6848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_0_10: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (448800768 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (10) (d) (n) (m))
proof
  intro
  obtain "?w. w = 448800768 + 65536 * m + 32 * n + d" { exists "448800768 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 448800768 + 65536 * m + 32 * n + d" { assumption }
  have back "448800768 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 448800768 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 214 /\ MOD (w) 2097152 = 10240 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14025024 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 438282 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 107 /\ MOD (w) 4194304 = 10240 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 12593152 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 46147584 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 4204544 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (438282 + 64 * m) 64 = 6848 + m /\ MOD (438282 + 64 * m) 64 = 10" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 448800768 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (14025024 + 2048 * m + n) 32 = 438282 + 64 * m /\ MOD (14025024 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 6848 + m /\ MOD (w) 65536 = 10240 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (6848 + m) 32 = 214 /\ MOD (6848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_0_11: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (448801792 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (11) (d) (n) (m))
proof
  intro
  obtain "?w. w = 448801792 + 65536 * m + 32 * n + d" { exists "448801792 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 448801792 + 65536 * m + 32 * n + d" { assumption }
  have back "448801792 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 448801792 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 214 /\ MOD (w) 2097152 = 11264 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14025056 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 438283 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 107 /\ MOD (w) 4194304 = 11264 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 26 /\ MOD (w) 16777216 = 12594176 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 46148608 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 53 /\ MOD (w) 8388608 = 4205568 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (438283 + 64 * m) 64 = 6848 + m /\ MOD (438283 + 64 * m) 64 = 11" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 448801792 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (14025056 + 2048 * m + n) 32 = 438283 + 64 * m /\ MOD (14025056 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 6848 + m /\ MOD (w) 65536 = 11264 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (6848 + m) 32 = 214 /\ MOD (6848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_1_3: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2596277248 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (3) (d) (n) (m))
proof
  intro
  obtain "?w. w = 2596277248 + 65536 * m + 32 * n + d" { exists "2596277248 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2596277248 + 65536 * m + 32 * n + d" { assumption }
  have back "2596277248 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2596277248 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1238 /\ MOD (w) 2097152 = 3072 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2535427 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2535427 + 64 * m) 64 = 39616 + m /\ MOD (2535427 + 64 * m) 64 = 3" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81133664 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 619 /\ MOD (w) 4194304 = 3072 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 12585984 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 46140416 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 309 /\ MOD (w) 8388608 = 4197376 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 448793600 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (81133664 + 2048 * m + n) 32 = 2535427 + 64 * m /\ MOD (81133664 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 39616 + m /\ MOD (w) 65536 = 3072 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39616 + m) 32 = 1238 /\ MOD (39616 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_1_8: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2596282368 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (8) (d) (n) (m))
proof
  intro
  obtain "?w. w = 2596282368 + 65536 * m + 32 * n + d" { exists "2596282368 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2596282368 + 65536 * m + 32 * n + d" { assumption }
  have back "2596282368 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2596282368 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1238 /\ MOD (w) 2097152 = 8192 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2535432 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2535432 + 64 * m) 64 = 39616 + m /\ MOD (2535432 + 64 * m) 64 = 8" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81133824 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 619 /\ MOD (w) 4194304 = 8192 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 12591104 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 46145536 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 309 /\ MOD (w) 8388608 = 4202496 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 448798720 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (81133824 + 2048 * m + n) 32 = 2535432 + 64 * m /\ MOD (81133824 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 39616 + m /\ MOD (w) 65536 = 8192 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39616 + m) 32 = 1238 /\ MOD (39616 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_1_9: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2596283392 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (9) (d) (n) (m))
proof
  intro
  obtain "?w. w = 2596283392 + 65536 * m + 32 * n + d" { exists "2596283392 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2596283392 + 65536 * m + 32 * n + d" { assumption }
  have back "2596283392 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2596283392 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1238 /\ MOD (w) 2097152 = 9216 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2535433 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2535433 + 64 * m) 64 = 39616 + m /\ MOD (2535433 + 64 * m) 64 = 9" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81133856 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 619 /\ MOD (w) 4194304 = 9216 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 12592128 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 46146560 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 309 /\ MOD (w) 8388608 = 4203520 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 448799744 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (81133856 + 2048 * m + n) 32 = 2535433 + 64 * m /\ MOD (81133856 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 39616 + m /\ MOD (w) 65536 = 9216 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39616 + m) 32 = 1238 /\ MOD (39616 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_1_10: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2596284416 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (10) (d) (n) (m))
proof
  intro
  obtain "?w. w = 2596284416 + 65536 * m + 32 * n + d" { exists "2596284416 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2596284416 + 65536 * m + 32 * n + d" { assumption }
  have back "2596284416 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2596284416 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1238 /\ MOD (w) 2097152 = 10240 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2535434 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2535434 + 64 * m) 64 = 39616 + m /\ MOD (2535434 + 64 * m) 64 = 10" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81133888 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 619 /\ MOD (w) 4194304 = 10240 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 12593152 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 46147584 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 309 /\ MOD (w) 8388608 = 4204544 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 448800768 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (81133888 + 2048 * m + n) 32 = 2535434 + 64 * m /\ MOD (81133888 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 39616 + m /\ MOD (w) 65536 = 10240 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39616 + m) 32 = 1238 /\ MOD (39616 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem deca_dp2_1_11: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2596285440 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (11) (d) (n) (m))
proof
  intro
  obtain "?w. w = 2596285440 + 65536 * m + 32 * n + d" { exists "2596285440 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2596285440 + 65536 * m + 32 * n + d" { assumption }
  have back "2596285440 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2596285440 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1238 /\ MOD (w) 2097152 = 11264 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2535435 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2535435 + 64 * m) 64 = 39616 + m /\ MOD (2535435 + 64 * m) 64 = 11" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81133920 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 619 /\ MOD (w) 4194304 = 11264 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 154 /\ MOD (w) 16777216 = 12594176 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 46148608 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 309 /\ MOD (w) 8388608 = 4205568 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 448801792 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (81133920 + 2048 * m + n) 32 = 2535435 + 64 * m /\ MOD (81133920 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 39616 + m /\ MOD (w) 65536 = 11264 + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39616 + m) 32 = 1238 /\ MOD (39616 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
qed

theorem encw_dp2: !sf m opc n d. sf < 2 ==> m < 32 ==> opc < 64 ==> n < 32 ==> d < 32 ==> (opc = 2 \/ opc = 3 \/ 8 <= opc /\ opc <= 11) ==> (~(sf = 1 /\ opc = 2)) ==> decode (448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d) = Ext (Dp2 (sf) (opc) (d) (n) (m))
proof
  intro_as sf m opc n d; take r0; take r1; take r2; take r3; take r4; take q0; take q1
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_opc "opc = 2 \/ opc = 3 \/ opc = 8 \/ opc = 9 \/ opc = 10 \/ opc = 11" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  cases c_sf
  {
    cases c_opc
    {
      simp_hyp q0; simp_hyp q1; have t "decode (448792576 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (2) (d) (n) (m))" { apply deca_dp2_0_2 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 448792576 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (448793600 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (3) (d) (n) (m))" { apply deca_dp2_0_3 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 448793600 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (448798720 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (8) (d) (n) (m))" { apply deca_dp2_0_8 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 448798720 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (448799744 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (9) (d) (n) (m))" { apply deca_dp2_0_9 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 448799744 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (448800768 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (10) (d) (n) (m))" { apply deca_dp2_0_10 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 448800768 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (448801792 + 65536 * m + 32 * n + d) = Ext (Dp2 (0) (11) (d) (n) (m))" { apply deca_dp2_0_11 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 448801792 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
  }
  {
    cases c_opc
    {
      simp_hyp q0; simp_hyp q1
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2596277248 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (3) (d) (n) (m))" { apply deca_dp2_1_3 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 2596277248 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2596282368 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (8) (d) (n) (m))" { apply deca_dp2_1_8 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 2596282368 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2596283392 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (9) (d) (n) (m))" { apply deca_dp2_1_9 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 2596283392 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2596284416 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (10) (d) (n) (m))" { apply deca_dp2_1_10 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 2596284416 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2596285440 + 65536 * m + 32 * n + d) = Ext (Dp2 (1) (11) (d) (n) (m))" { apply deca_dp2_1_11 >> assumption | arith | simp }; have e "448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d = 2596285440 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
  }
qed

theorem deca_dp3_0_0_0: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> decode (452984832 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (0) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 452984832 + 65536 * m + 1024 * a + 32 * n + d" { exists "452984832 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 452984832 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "452984832 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 452984832 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 216 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14155776 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 442368 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 108 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 27 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 54 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 452984832 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 13824 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (13824 + 2 * m) 2 = 6912 + m /\ MOD (13824 + 2 * m) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (14155776 + 2048 * m + 32 * a + n) 32 = 442368 + 64 * m + a /\ MOD (14155776 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 6912 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (6912 + m) 32 = 216 /\ MOD (6912 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (442368 + 64 * m + a) 32 = 13824 + 2 * m /\ MOD (442368 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_dp3_0_0_1: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> decode (453017600 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (0) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 453017600 + 65536 * m + 1024 * a + 32 * n + d" { exists "453017600 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 453017600 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "453017600 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 453017600 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 216 /\ MOD (w) 2097152 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 14156800 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 442400 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 108 /\ MOD (w) 4194304 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 27 /\ MOD (w) 16777216 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 50364416 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 54 /\ MOD (w) 8388608 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 453017600 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 13825 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (13825 + 2 * m) 2 = 6912 + m /\ MOD (13825 + 2 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v10 "DIV (14156800 + 2048 * m + 32 * a + n) 32 = 442400 + 64 * m + a /\ MOD (14156800 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 6912 + m /\ MOD (w) 65536 = 32768 + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (6912 + m) 32 = 216 /\ MOD (6912 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (442400 + 64 * m + a) 32 = 13825 + 2 * m /\ MOD (442400 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_dp3_1_0_0: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> (~(a = 31)) ==> decode (2600468480 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2600468480 + 65536 * m + 1024 * a + 32 * n + d" { exists "2600468480 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2600468480 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2600468480 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2600468480 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1240 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2539520 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2539520 + 64 * m + a) 64 = 39680 + m /\ MOD (2539520 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81264640 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 620 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 310 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 452984832 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 32768 = 79360 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (79360 + 2 * m) 2 = 39680 + m /\ MOD (79360 + 2 * m) 2 = 0" { apply div_is { arith } { arith } }
  have v11 "DIV (81264640 + 2048 * m + 32 * a + n) 32 = 2539520 + 64 * m + a /\ MOD (81264640 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 39680 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (39680 + m) 32 = 1240 /\ MOD (39680 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (2539520 + 64 * m + a) 32 = 79360 + 2 * m /\ MOD (2539520 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h6 we0 we back
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  rewrite [decode_def]
  rewrite [n8, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]
qed

theorem deca_dp3_1_0_1: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> decode (2600501248 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2600501248 + 65536 * m + 1024 * a + 32 * n + d" { exists "2600501248 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2600501248 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2600501248 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2600501248 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1240 /\ MOD (w) 2097152 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2539552 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2539552 + 64 * m + a) 64 = 39680 + m /\ MOD (2539552 + 64 * m + a) 64 = 32 + a" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81265664 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 620 /\ MOD (w) 4194304 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 50364416 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 310 /\ MOD (w) 8388608 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 453017600 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 32768 = 79361 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (79361 + 2 * m) 2 = 39680 + m /\ MOD (79361 + 2 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v11 "DIV (81265664 + 2048 * m + 32 * a + n) 32 = 2539552 + 64 * m + a /\ MOD (81265664 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 39680 + m /\ MOD (w) 65536 = 32768 + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (39680 + m) 32 = 1240 /\ MOD (39680 + m) 32 = m" { apply div_is { arith } { arith } }
  have v14 "DIV (2539552 + 64 * m + a) 32 = 79361 + 2 * m /\ MOD (2539552 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]; arith }
  rewrite [decode_def]
  rewrite [n8, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]
qed

theorem deca_dp3_1_1_0: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> decode (2602565632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2602565632 + 65536 * m + 1024 * a + 32 * n + d" { exists "2602565632 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2602565632 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2602565632 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2602565632 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1241 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81330176 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2541568 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 620 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 52428800 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 310 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 455081984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 79424 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (79424 + 2 * m) 2 = 39712 + m /\ MOD (79424 + 2 * m) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (81330176 + 2048 * m + 32 * a + n) 32 = 2541568 + 64 * m + a /\ MOD (81330176 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 39712 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (39712 + m) 32 = 1241 /\ MOD (39712 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2541568 + 64 * m + a) 32 = 79424 + 2 * m /\ MOD (2541568 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_dp3_1_1_1: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> decode (2602598400 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2602598400 + 65536 * m + 1024 * a + 32 * n + d" { exists "2602598400 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2602598400 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2602598400 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2602598400 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1241 /\ MOD (w) 2097152 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81331200 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2541600 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 620 /\ MOD (w) 4194304 = 2129920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 2129920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 52461568 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 310 /\ MOD (w) 8388608 = 2129920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 455114752 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 79425 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (79425 + 2 * m) 2 = 39712 + m /\ MOD (79425 + 2 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v10 "DIV (81331200 + 2048 * m + 32 * a + n) 32 = 2541600 + 64 * m + a /\ MOD (81331200 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 39712 + m /\ MOD (w) 65536 = 32768 + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (39712 + m) 32 = 1241 /\ MOD (39712 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2541600 + 64 * m + a) 32 = 79425 + 2 * m /\ MOD (2541600 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_dp3_1_2_0: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2604694528 + 65536 * m + 32 * n + d) = Ext (Dp3 (1) (2) (0) (d) (n) (m) (31))
proof
  intro
  obtain "?w. w = 2604694528 + 65536 * m + 32 * n + d" { exists "2604694528 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2604694528 + 65536 * m + 32 * n + d" { assumption }
  have back "2604694528 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2604694528 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1242 /\ MOD (w) 2097152 = 31744 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81396704 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2543647 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 621 /\ MOD (w) 4194304 = 31744 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 4226048 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 54557696 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 310 /\ MOD (w) 8388608 = 4226048 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 457210880 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 79488 + 2 * m /\ MOD (w) 32768 = 31744 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (79488 + 2 * m) 2 = 39744 + m /\ MOD (79488 + 2 * m) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (2543647 + 64 * m) 32 = 79488 + 2 * m /\ MOD (2543647 + 64 * m) 32 = 31" { apply div_is { arith } { arith } }
  have v11 "DIV (81396704 + 2048 * m + n) 32 = 2543647 + 64 * m /\ MOD (81396704 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 39744 + m /\ MOD (w) 65536 = 31744 + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (39744 + m) 32 = 1242 /\ MOD (39744 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_dp3_1_5_0: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> decode (2610954240 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (5) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2610954240 + 65536 * m + 1024 * a + 32 * n + d" { exists "2610954240 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2610954240 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2610954240 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2610954240 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1245 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81592320 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2549760 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 622 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 60817408 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 311 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 463470592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 79680 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (79680 + 2 * m) 2 = 39840 + m /\ MOD (79680 + 2 * m) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (81592320 + 2048 * m + 32 * a + n) 32 = 2549760 + 64 * m + a /\ MOD (81592320 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 39840 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (39840 + m) 32 = 1245 /\ MOD (39840 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2549760 + 64 * m + a) 32 = 79680 + 2 * m /\ MOD (2549760 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_dp3_1_5_1: !m a n d. m < 32 ==> a < 32 ==> n < 32 ==> d < 32 ==> decode (2610987008 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (5) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2610987008 + 65536 * m + 1024 * a + 32 * n + d" { exists "2610987008 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2610987008 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2610987008 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2610987008 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1245 /\ MOD (w) 2097152 = 32768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81593344 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2549792 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 622 /\ MOD (w) 4194304 = 2129920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 10518528 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 60850176 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 311 /\ MOD (w) 8388608 = 2129920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 463503360 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 79681 + 2 * m /\ MOD (w) 32768 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (79681 + 2 * m) 2 = 39840 + m /\ MOD (79681 + 2 * m) 2 = 1" { apply div_is { arith } { arith } }
  have v10 "DIV (81593344 + 2048 * m + 32 * a + n) 32 = 2549792 + 64 * m + a /\ MOD (81593344 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 39840 + m /\ MOD (w) 65536 = 32768 + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (39840 + m) 32 = 1245 /\ MOD (39840 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2549792 + 64 * m + a) 32 = 79681 + 2 * m /\ MOD (2549792 + 64 * m + a) 32 = a" { apply div_is { arith } { arith } }
  clear h5 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_dp3_1_6_0: !m n d. m < 32 ==> n < 32 ==> d < 32 ==> decode (2613083136 + 65536 * m + 32 * n + d) = Ext (Dp3 (1) (6) (0) (d) (n) (m) (31))
proof
  intro
  obtain "?w. w = 2613083136 + 65536 * m + 32 * n + d" { exists "2613083136 + 65536 * m + 32 * n + d"; simp }
  have we0 "w = 2613083136 + 65536 * m + 32 * n + d" { assumption }
  have back "2613083136 + 65536 * m + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2613083136 + 65536 * m + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1246 /\ MOD (w) 2097152 = 31744 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81658848 + 2048 * m + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2551839 + 64 * m /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 623 /\ MOD (w) 4194304 = 31744 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 155 /\ MOD (w) 16777216 = 12614656 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 62946304 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 311 /\ MOD (w) 8388608 = 4226048 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 465599488 + 65536 * m + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 32768 = 79744 + 2 * m /\ MOD (w) 32768 = 31744 + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (79744 + 2 * m) 2 = 39872 + m /\ MOD (79744 + 2 * m) 2 = 0" { apply div_is { arith } { arith } }
  have v10 "DIV (2551839 + 64 * m) 32 = 79744 + 2 * m /\ MOD (2551839 + 64 * m) 32 = 31" { apply div_is { arith } { arith } }
  have v11 "DIV (81658848 + 2048 * m + n) 32 = 2551839 + 64 * m /\ MOD (81658848 + 2048 * m + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 39872 + m /\ MOD (w) 65536 = 31744 + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (39872 + m) 32 = 1246 /\ MOD (39872 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h4 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem encw_dp3: !sf op m o0 a n d. sf < 2 ==> op < 8 ==> m < 32 ==> o0 < 2 ==> a < 32 ==> n < 32 ==> d < 32 ==> (op = 0 \/ sf = 1 /\ (op = 1 \/ op = 5 \/ (op = 2 \/ op = 6) /\ o0 = 0 /\ a = 31)) ==> (~(sf = 1 /\ op = 0 /\ o0 = 0 /\ a = 31)) ==> decode (452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d) = Ext (Dp3 (sf) (op) (o0) (d) (n) (m) (a))
proof
  intro_as sf op m o0 a n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take q0; take q1
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_op "op = 0 \/ op = 1 \/ op = 2 \/ op = 3 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_o0 "o0 = 0 \/ o0 = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  cases c_sf
  {
    cases c_op
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1; have t "decode (452984832 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (0) (0) (0) (d) (n) (m) (a))" { apply deca_dp3_0_0_0 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 452984832 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (453017600 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (0) (0) (1) (d) (n) (m) (a))" { apply deca_dp3_0_0_1 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 453017600 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
  }
  {
    cases c_op
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2600468480 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (0) (0) (d) (n) (m) (a))" { apply deca_dp3_1_0_0 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2600468480 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2600501248 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (0) (1) (d) (n) (m) (a))" { apply deca_dp3_1_0_1 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2600501248 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2602565632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (1) (0) (d) (n) (m) (a))" { apply deca_dp3_1_1_0 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2602565632 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2602598400 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (1) (1) (d) (n) (m) (a))" { apply deca_dp3_1_1_1 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2602598400 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2604694528 + 65536 * m + 32 * n + d) = Ext (Dp3 (1) (2) (0) (d) (n) (m) (31))" { apply deca_dp3_1_2_0 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2604694528 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2610954240 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (5) (0) (d) (n) (m) (a))" { apply deca_dp3_1_5_0 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2610954240 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2610987008 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Dp3 (1) (5) (1) (d) (n) (m) (a))" { apply deca_dp3_1_5_1 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2610987008 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1; have t "decode (2613083136 + 65536 * m + 32 * n + d) = Ext (Dp3 (1) (6) (0) (d) (n) (m) (31))" { apply deca_dp3_1_6_0 >> assumption | arith | simp }; have e "452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d = 2613083136 + 65536 * m + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
    {
      cases c_o0
      {
        simp_hyp q0; simp_hyp q1
      }
      {
        simp_hyp q0; simp_hyp q1
      }
    }
  }
qed

theorem deca_bcond_0: !imm. imm < 524288 ==> decode (1409286144 + 32 * imm) = Ext (Bcond (0) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286144 + 32 * imm" { exists "1409286144 + 32 * imm"; simp }
  have we0 "w = 1409286144 + 32 * imm" { assumption }
  have back "1409286144 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286144 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 0" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 0" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_4: !imm. imm < 524288 ==> decode (1409286148 + 32 * imm) = Ext (Bcond (4) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286148 + 32 * imm" { exists "1409286148 + 32 * imm"; simp }
  have we0 "w = 1409286148 + 32 * imm" { assumption }
  have back "1409286148 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286148 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 4 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 4" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 4 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 4 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 4 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 4 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 4 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 4" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_5: !imm. imm < 524288 ==> decode (1409286149 + 32 * imm) = Ext (Bcond (5) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286149 + 32 * imm" { exists "1409286149 + 32 * imm"; simp }
  have we0 "w = 1409286149 + 32 * imm" { assumption }
  have back "1409286149 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286149 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 5 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 5" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 5 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 5 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 5 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 5 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 5 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 5" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_6: !imm. imm < 524288 ==> decode (1409286150 + 32 * imm) = Ext (Bcond (6) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286150 + 32 * imm" { exists "1409286150 + 32 * imm"; simp }
  have we0 "w = 1409286150 + 32 * imm" { assumption }
  have back "1409286150 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286150 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 6 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 6" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 6 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 6 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 6 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 6 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 6 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 6" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_7: !imm. imm < 524288 ==> decode (1409286151 + 32 * imm) = Ext (Bcond (7) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286151 + 32 * imm" { exists "1409286151 + 32 * imm"; simp }
  have we0 "w = 1409286151 + 32 * imm" { assumption }
  have back "1409286151 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286151 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 7 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 7" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 7 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 7 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 7 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 7 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 7 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 7" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_8: !imm. imm < 524288 ==> decode (1409286152 + 32 * imm) = Ext (Bcond (8) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286152 + 32 * imm" { exists "1409286152 + 32 * imm"; simp }
  have we0 "w = 1409286152 + 32 * imm" { assumption }
  have back "1409286152 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286152 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 8 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 8" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 8 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 8 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 8 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 8 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 8 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 8" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_9: !imm. imm < 524288 ==> decode (1409286153 + 32 * imm) = Ext (Bcond (9) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286153 + 32 * imm" { exists "1409286153 + 32 * imm"; simp }
  have we0 "w = 1409286153 + 32 * imm" { assumption }
  have back "1409286153 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286153 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 9 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 9" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 9 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 9 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 9 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 9 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 9 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 9" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_10: !imm. imm < 524288 ==> decode (1409286154 + 32 * imm) = Ext (Bcond (10) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286154 + 32 * imm" { exists "1409286154 + 32 * imm"; simp }
  have we0 "w = 1409286154 + 32 * imm" { assumption }
  have back "1409286154 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286154 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 10 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 10" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 10 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 10 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 10 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 10 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 10 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 10" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_11: !imm. imm < 524288 ==> decode (1409286155 + 32 * imm) = Ext (Bcond (11) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286155 + 32 * imm" { exists "1409286155 + 32 * imm"; simp }
  have we0 "w = 1409286155 + 32 * imm" { assumption }
  have back "1409286155 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286155 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 11 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 11" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 11 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 11 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 11 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 11 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 11 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 11" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_12: !imm. imm < 524288 ==> decode (1409286156 + 32 * imm) = Ext (Bcond (12) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286156 + 32 * imm" { exists "1409286156 + 32 * imm"; simp }
  have we0 "w = 1409286156 + 32 * imm" { assumption }
  have back "1409286156 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286156 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 12 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 12" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 12 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 12 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 12 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 12 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 12 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 12" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_13: !imm. imm < 524288 ==> decode (1409286157 + 32 * imm) = Ext (Bcond (13) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286157 + 32 * imm" { exists "1409286157 + 32 * imm"; simp }
  have we0 "w = 1409286157 + 32 * imm" { assumption }
  have back "1409286157 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286157 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 13 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 13" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 13 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 13 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 13 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 13 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 13 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 13" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_14: !imm. imm < 524288 ==> decode (1409286158 + 32 * imm) = Ext (Bcond (14) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286158 + 32 * imm" { exists "1409286158 + 32 * imm"; simp }
  have we0 "w = 1409286158 + 32 * imm" { assumption }
  have back "1409286158 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286158 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 14 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 14" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 14 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 14 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 14 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 14 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 14 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 14" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_bcond_15: !imm. imm < 524288 ==> decode (1409286159 + 32 * imm) = Ext (Bcond (15) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1409286159 + 32 * imm" { exists "1409286159 + 32 * imm"; simp }
  have we0 "w = 1409286159 + 32 * imm" { assumption }
  have back "1409286159 + 32 * imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1409286159 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 672 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 15 + 32 * immll + 1024 * immlh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = 15" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1376256 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 15 + 32 * immll" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 336 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 15 + 32 * immll + 1024 * immlh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 15 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 21 /\ MOD (w) 67108864 = 15 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 168 + immhhh /\ MOD (w) 8388608 = 15 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl" { apply div_is { arith } { arith } }
  have v7 "DIV (168 + immhhh) 64 = 2 /\ MOD (168 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 512 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (672 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 672 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 16 = 88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh /\ MOD (w) 16 = 15" { apply div_is { arith } { arith } }
  have v12 "DIV (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (88080384 + 2 * immll + 64 * immlh + 131072 * immhl + 262144 * immhhl + 524288 * immhhh) 2 = 0" { apply div_is { arith } { arith } }
  have v13 "DIV (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 84 /\ MOD (44040192 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem encw_bcond: !imm cnd. imm < 524288 ==> cnd < 16 ==> (cnd = 0 \/ cnd = 4 \/ cnd = 5 \/ cnd = 6 \/ cnd = 7 \/ cnd = 8 \/ cnd = 9 \/ cnd = 10 \/ cnd = 11 \/ cnd = 12 \/ cnd = 13 \/ cnd = 14 \/ cnd = 15) ==> decode (1409286144 + 32 * imm + cnd) = Ext (Bcond (cnd) (sext 262144 18446744073707454464 imm))
proof
  intro_as imm cnd; take r0; take r1; take q0
  have c_cnd "cnd = 0 \/ cnd = 4 \/ cnd = 5 \/ cnd = 6 \/ cnd = 7 \/ cnd = 8 \/ cnd = 9 \/ cnd = 10 \/ cnd = 11 \/ cnd = 12 \/ cnd = 13 \/ cnd = 14 \/ cnd = 15" { assumption | arith | cases q0 >> arith }
  cases c_cnd
  {
    simp_hyp q0; have t "decode (1409286144 + 32 * imm) = Ext (Bcond (0) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_0 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286144 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286148 + 32 * imm) = Ext (Bcond (4) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_4 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286148 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286149 + 32 * imm) = Ext (Bcond (5) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_5 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286149 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286150 + 32 * imm) = Ext (Bcond (6) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_6 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286150 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286151 + 32 * imm) = Ext (Bcond (7) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_7 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286151 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286152 + 32 * imm) = Ext (Bcond (8) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_8 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286152 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286153 + 32 * imm) = Ext (Bcond (9) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_9 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286153 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286154 + 32 * imm) = Ext (Bcond (10) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_10 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286154 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286155 + 32 * imm) = Ext (Bcond (11) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_11 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286155 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286156 + 32 * imm) = Ext (Bcond (12) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_12 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286156 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286157 + 32 * imm) = Ext (Bcond (13) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_13 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286157 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286158 + 32 * imm) = Ext (Bcond (14) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_14 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286158 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1409286159 + 32 * imm) = Ext (Bcond (15) (sext 262144 18446744073707454464 imm))" { apply deca_bcond_15 >> assumption | arith | simp }; have e "1409286144 + 32 * imm + cnd = 1409286159 + 32 * imm" { arith }; rewrite [e, t]; simp
  }
qed

theorem deca_bl: !imm. imm < 67108864 ==> decode (2483027968 + imm) = Ext (Bl (sext 33554432 18446744073441116160 imm))
proof
  intro
  obtain "?w. w = 2483027968 + imm" { exists "2483027968 + imm"; simp }
  have we0 "w = 2483027968 + imm" { assumption }
  have back "2483027968 + imm = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2097152 * immh /\ imml < 2097152 /\ immh < 32" { exists "MOD imm 2097152" "DIV imm 2097152"; have pk "0 < 2097152" { arith }; note dm div_mod "imm" "2097152"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2097152 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 65536" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immlhl immlhh. immlh = immlhl + 32 * immlhh /\ immlhl < 32 /\ immlhh < 2048" { exists "MOD immlh 32" "DIV immlh 32"; have pk "0 < 32" { arith }; note dm div_mod "immlh" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmlh "immlh = immlhl + 32 * immlhh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 16" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 4 * immhhh /\ immhhl < 4 /\ immhhh < 4" { exists "MOD immhh 4" "DIV immhh 4"; have pk "0 < 4" { arith }; note dm div_mod "immhh" "4"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 4 * immhhh" { assumption }
  obtain "?immhhll immhhlh. immhhl = immhhll + 2 * immhhlh /\ immhhll < 2 /\ immhhlh < 2" { exists "MOD immhhl 2" "DIV immhhl 2"; have pk "0 < 2" { arith }; note dm div_mod "immhhl" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhhl "immhhl = immhhll + 2 * immhhlh" { assumption }
  have we "w = 2483027968 + immll + 32 * immlhl + 1024 * immlhh + 2097152 * immhl + 4194304 * immhhll + 8388608 * immhhlh + 16777216 * immhhh" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmlh]; rewrite [simmh]; rewrite [simmhh]; rewrite [simmhhl]; arith }
  have rimm "immll + 32 * immlhl + 1024 * immlhh + 2097152 * immhl + 4194304 * immhhll + 8388608 * immhhlh + 16777216 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmlh]; rewrite [simmh]; rewrite [simmhh]; rewrite [simmhhl]; arith }
  have v0 "DIV (w) 2097152 = 1184 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh /\ MOD (w) 2097152 = immll + 32 * immlhl + 1024 * immlhh" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 77594624 + immlhl + 32 * immlhh + 65536 * immhl + 131072 * immhhll + 262144 * immhhlh + 524288 * immhhh /\ MOD (w) 32 = immll" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2424832 + immlhh + 2048 * immhl + 4096 * immhhll + 8192 * immhhlh + 16384 * immhhh /\ MOD (w) 1024 = immll + 32 * immlhl" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 592 + immhhll + 2 * immhhlh + 4 * immhhh /\ MOD (w) 4194304 = immll + 32 * immlhl + 1024 * immlhh + 2097152 * immhl" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 148 + immhhh /\ MOD (w) 16777216 = immll + 32 * immlhl + 1024 * immlhh + 2097152 * immhl + 4194304 * immhhll + 8388608 * immhhlh" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 37 /\ MOD (w) 67108864 = immll + 32 * immlhl + 1024 * immlhh + 2097152 * immhl + 4194304 * immhhll + 8388608 * immhhlh + 16777216 * immhhh" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 296 + immhhlh + 2 * immhhh /\ MOD (w) 8388608 = immll + 32 * immlhl + 1024 * immlhh + 2097152 * immhl + 4194304 * immhhll" { apply div_is { arith } { arith } }
  have v7 "DIV (296 + immhhlh + 2 * immhhh) 64 = 4 /\ MOD (296 + immhhlh + 2 * immhhh) 64 = 40 + immhhlh + 2 * immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (148 + immhhh) 32 = 4 /\ MOD (148 + immhhh) 32 = 20 + immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (1184 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh) 256 = 4 /\ MOD (1184 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh) 256 = 160 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (1184 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh) 512 = 2 /\ MOD (1184 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh) 512 = 160 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (1184 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh) 1024 = 1 /\ MOD (1184 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh) 1024 = 160 + immhl + 2 * immhhll + 4 * immhhlh + 8 * immhhh" { apply div_is { arith } { arith } }
  have v12 "DIV (148 + immhhh) 128 = 1 /\ MOD (148 + immhhh) 128 = 20 + immhhh" { apply div_is { arith } { arith } }
  clear h2 we0 we back h3 h6 h9 h12 h15 h18 simm simml simmlh simmh simmhh simmhhl
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n51 "DIV w 16777216 = 180 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n59 "MOD (DIV w 16777216) 32 = 16 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n62 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n68 "MOD (DIV w 16777216) 128 = 27 /\ (MOD (DIV w 2097152) 8 = 0 \/ (DIV w 2147483648 = 1 /\ (MOD (DIV w 2097152) 8 = 1 \/ MOD (DIV w 2097152) 8 = 5 \/ ((MOD (DIV w 2097152) 8 = 2 \/ MOD (DIV w 2097152) 8 = 6) /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 32 = 31)))) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n69 "DIV w 16777216 = 84 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n53, n54, n55, n56, n57, n58, n59, n60, n61, n62, n63, n64, n65, n66, n67, n68, n69]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rimm]
qed

theorem encw_bl: !imm. imm < 67108864 ==> decode (2483027968 + imm) = Ext (Bl (sext 33554432 18446744073441116160 imm))
proof
  intro_as imm; take r0
  have t "decode (2483027968 + imm) = Ext (Bl (sext 33554432 18446744073441116160 imm))" { apply deca_bl >> assumption | arith | simp }; have e "2483027968 + imm = 2483027968 + imm" { arith }; rewrite [e, t]; simp
qed

theorem deca_breg_0: !n. n < 32 ==> decode (3592355840 + 32 * n) = Ext (Breg (0) (n))
proof
  intro
  obtain "?w. w = 3592355840 + 32 * n" { exists "3592355840 + 32 * n"; simp }
  have we0 "w = 3592355840 + 32 * n" { assumption }
  have back "3592355840 + 32 * n = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3592355840 + 32 * n" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1712 /\ MOD (w) 2097152 = 2031616 + 32 * n" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 112261120 + n /\ MOD (w) 32 = 0" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3508160 /\ MOD (w) 1024 = 32 * n" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 856 /\ MOD (w) 4194304 = 2031616 + 32 * n" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 214 /\ MOD (w) 16777216 = 2031616 + 32 * n" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 53 /\ MOD (w) 67108864 = 35586048 + 32 * n" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 428 /\ MOD (w) 8388608 = 2031616 + 32 * n" { apply div_is { arith } { arith } }
  have v7 "DIV (112261120 + n) 32 = 3508160 /\ MOD (112261120 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h2 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7]
qed

theorem deca_breg_2: !n. n < 32 ==> (~(n = 30)) ==> decode (3596550144 + 32 * n) = Ext (Breg (2) (n))
proof
  intro
  obtain "?w. w = 3596550144 + 32 * n" { exists "3596550144 + 32 * n"; simp }
  have we0 "w = 3596550144 + 32 * n" { assumption }
  have back "3596550144 + 32 * n = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3596550144 + 32 * n" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1714 /\ MOD (w) 2097152 = 2031616 + 32 * n" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 112392192 + n /\ MOD (w) 32 = 0" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3512256 /\ MOD (w) 1024 = 32 * n" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 857 /\ MOD (w) 4194304 = 2031616 + 32 * n" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 214 /\ MOD (w) 16777216 = 6225920 + 32 * n" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 53 /\ MOD (w) 67108864 = 39780352 + 32 * n" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 428 /\ MOD (w) 8388608 = 6225920 + 32 * n" { apply div_is { arith } { arith } }
  have v7 "DIV (112392192 + n) 32 = 3512256 /\ MOD (112392192 + n) 32 = n" { apply div_is { arith } { arith } }
  clear h3 we0 we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7]
qed

theorem encw_breg: !op n. op < 4 ==> n < 32 ==> (op = 0 \/ op = 2 /\ ~(n = 30)) ==> decode (3592355840 + 2097152 * op + 32 * n) = Ext (Breg (op) (n))
proof
  intro_as op n; take r0; take r1; take q0
  have c_op "op = 0 \/ op = 1 \/ op = 2 \/ op = 3" { assumption | arith | cases q0 >> arith }
  cases c_op
  {
    simp_hyp q0; have t "decode (3592355840 + 32 * n) = Ext (Breg (0) (n))" { apply deca_breg_0 >> assumption | arith | simp }; have e "3592355840 + 2097152 * op + 32 * n = 3592355840 + 32 * n" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0
  }
  {
    simp_hyp q0; have t "decode (3596550144 + 32 * n) = Ext (Breg (2) (n))" { apply deca_breg_2 >> assumption | arith | simp }; have e "3592355840 + 2097152 * op + 32 * n = 3596550144 + 32 * n" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0
  }
qed

theorem deca_cbr_0_0: !imm t. imm < 524288 ==> t < 32 ==> decode (872415232 + 32 * imm + t) = Ext (Cbr (0) (0) (t) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 872415232 + 32 * imm + t" { exists "872415232 + 32 * imm + t"; simp }
  have we0 "w = 872415232 + 32 * imm + t" { assumption }
  have back "872415232 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 872415232 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 416 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 32 * immll + 1024 * immlh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 27262976 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 851968 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 32 * immll + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 208 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 32 * immll + 1024 * immlh + 2097152 * immhl + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 52 /\ MOD (w) 16777216 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 13 /\ MOD (w) 67108864 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 104 + immhhh /\ MOD (w) 8388608 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + t" { apply div_is { arith } { arith } }
  have v7 "DIV (104 + immhhh) 64 = 1 /\ MOD (104 + immhhh) 64 = 40 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (416 + immhl + 2 * immhhl + 4 * immhhh) 256 = 1 /\ MOD (416 + immhl + 2 * immhhl + 4 * immhhh) 256 = 160 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (416 + immhl + 2 * immhhl + 4 * immhhh) 512 = 0 /\ MOD (416 + immhl + 2 * immhhl + 4 * immhhh) 512 = 416 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (416 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (416 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 416 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 26 /\ MOD (w) 33554432 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 872415232 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (27262976 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 52 /\ MOD (27262976 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 h7 h10 h13 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_cbr_0_1: !imm t. imm < 524288 ==> t < 32 ==> decode (889192448 + 32 * imm + t) = Ext (Cbr (0) (1) (t) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 889192448 + 32 * imm + t" { exists "889192448 + 32 * imm + t"; simp }
  have we0 "w = 889192448 + 32 * imm + t" { assumption }
  have back "889192448 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 889192448 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 424 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 32 * immll + 1024 * immlh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 27787264 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 868352 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 32 * immll + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 212 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 32 * immll + 1024 * immlh + 2097152 * immhl + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 53 /\ MOD (w) 16777216 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 13 /\ MOD (w) 67108864 = 16777216 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 106 + immhhh /\ MOD (w) 8388608 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + t" { apply div_is { arith } { arith } }
  have v7 "DIV (106 + immhhh) 64 = 1 /\ MOD (106 + immhhh) 64 = 42 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (424 + immhl + 2 * immhhl + 4 * immhhh) 256 = 1 /\ MOD (424 + immhl + 2 * immhhl + 4 * immhhh) 256 = 168 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (424 + immhl + 2 * immhhl + 4 * immhhh) 512 = 0 /\ MOD (424 + immhl + 2 * immhhl + 4 * immhhh) 512 = 424 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (424 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (424 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 424 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 26 /\ MOD (w) 33554432 = 16777216 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 889192448 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (27787264 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 53 /\ MOD (27787264 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 h7 h10 h13 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_cbr_1_1: !imm t. imm < 524288 ==> t < 32 ==> decode (3036676096 + 32 * imm + t) = Ext (Cbr (1) (1) (t) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 3036676096 + 32 * imm + t" { exists "3036676096 + 32 * imm + t"; simp }
  have we0 "w = 3036676096 + 32 * imm + t" { assumption }
  have back "3036676096 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 3036676096 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 1448 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 32 * immll + 1024 * immlh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 94896128 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2965504 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 32 * immll + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 724 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 32 * immll + 1024 * immlh + 2097152 * immhl + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 181 /\ MOD (w) 16777216 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 45 /\ MOD (w) 67108864 = 16777216 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 362 + immhhh /\ MOD (w) 8388608 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + t" { apply div_is { arith } { arith } }
  have v7 "DIV (362 + immhhh) 64 = 5 /\ MOD (362 + immhhh) 64 = 42 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (1448 + immhl + 2 * immhhl + 4 * immhhh) 256 = 5 /\ MOD (1448 + immhl + 2 * immhhl + 4 * immhhh) 256 = 168 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (1448 + immhl + 2 * immhhl + 4 * immhhh) 512 = 2 /\ MOD (1448 + immhl + 2 * immhhl + 4 * immhhh) 512 = 424 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (1448 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 1 /\ MOD (1448 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 424 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 90 /\ MOD (w) 33554432 = 16777216 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 889192448 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (94896128 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 181 /\ MOD (94896128 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 h7 h10 h13 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem encw_cbr: !sf op imm t. sf < 2 ==> op < 2 ==> imm < 524288 ==> t < 32 ==> (~(sf = 1 /\ op = 0)) ==> decode (872415232 + 2147483648 * sf + 16777216 * op + 32 * imm + t) = Ext (Cbr (sf) (op) (t) (sext 262144 18446744073707454464 imm))
proof
  intro_as sf op imm t; take r0; take r1; take r2; take r3; take q0
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith }
  have c_op "op = 0 \/ op = 1" { assumption | arith | cases q0 >> arith }
  cases c_sf
  {
    cases c_op
    {
      simp_hyp q0; have t "decode (872415232 + 32 * imm + t) = Ext (Cbr (0) (0) (t) (sext 262144 18446744073707454464 imm))" { apply deca_cbr_0_0 >> assumption | arith | simp }; have e "872415232 + 2147483648 * sf + 16777216 * op + 32 * imm + t = 872415232 + 32 * imm + t" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; have t "decode (889192448 + 32 * imm + t) = Ext (Cbr (0) (1) (t) (sext 262144 18446744073707454464 imm))" { apply deca_cbr_0_1 >> assumption | arith | simp }; have e "872415232 + 2147483648 * sf + 16777216 * op + 32 * imm + t = 889192448 + 32 * imm + t" { arith }; rewrite [e, t]; simp
    }
  }
  {
    cases c_op
    {
      simp_hyp q0
    }
    {
      simp_hyp q0; have t "decode (3036676096 + 32 * imm + t) = Ext (Cbr (1) (1) (t) (sext 262144 18446744073707454464 imm))" { apply deca_cbr_1_1 >> assumption | arith | simp }; have e "872415232 + 2147483648 * sf + 16777216 * op + 32 * imm + t = 3036676096 + 32 * imm + t" { arith }; rewrite [e, t]; simp
    }
  }
qed

theorem deca_tbr_0_0: !b40 imm t. b40 < 32 ==> imm < 16384 ==> t < 32 ==> decode (905969664 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (0) (t) (32 * 0 + b40) (sext 8192 18446744073709486080 imm))
proof
  intro
  obtain "?w. w = 905969664 + 524288 * b40 + 32 * imm + t" { exists "905969664 + 524288 * b40 + 32 * imm + t"; simp }
  have we0 "w = 905969664 + 524288 * b40 + 32 * imm + t" { assumption }
  have back "905969664 + 524288 * b40 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?b40l b40h. b40 = b40l + 4 * b40h /\ b40l < 4 /\ b40h < 8" { exists "MOD b40 4" "DIV b40 4"; have pk "0 < 4" { arith }; note dm div_mod "b40" "4"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40 "b40 = b40l + 4 * b40h" { assumption }
  obtain "?b40hl b40hh. b40h = b40hl + 2 * b40hh /\ b40hl < 2 /\ b40hh < 4" { exists "MOD b40h 2" "DIV b40h 2"; have pk "0 < 2" { arith }; note dm div_mod "b40h" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40h "b40h = b40hl + 2 * b40hh" { assumption }
  obtain "?b40hhl b40hhh. b40hh = b40hhl + 2 * b40hhh /\ b40hhl < 2 /\ b40hhh < 2" { exists "MOD b40hh 2" "DIV b40hh 2"; have pk "0 < 2" { arith }; note dm div_mod "b40hh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40hh "b40hh = b40hhl + 2 * b40hhh" { assumption }
  obtain "?imml immh. imm = imml + 32 * immh /\ imml < 32 /\ immh < 512" { exists "MOD imm 32" "DIV imm 32"; have pk "0 < 32" { arith }; note dm div_mod "imm" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 32 * immh" { assumption }
  have we "w = 905969664 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { rewrite [we0]; rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; rewrite [simm]; arith }
  have rb40 "b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh = b40" { rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; arith }
  have rimm "imml + 32 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 432 + b40hl + 2 * b40hhl + 4 * b40hhh /\ MOD (w) 2097152 = 524288 * b40l + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 28311552 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 884736 + 512 * b40l + 2048 * b40hl + 4096 * b40hhl + 8192 * b40hhh + immh /\ MOD (w) 1024 = 32 * imml + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 216 + b40hhl + 2 * b40hhh /\ MOD (w) 4194304 = 524288 * b40l + 2097152 * b40hl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 54 /\ MOD (w) 16777216 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 13 /\ MOD (w) 67108864 = 33554432 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 108 + b40hhh /\ MOD (w) 8388608 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v7 "DIV (108 + b40hhh) 64 = 1 /\ MOD (108 + b40hhh) 64 = 44 + b40hhh" { apply div_is { arith } { arith } }
  have v8 "DIV (432 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 1 /\ MOD (432 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 176 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v9 "DIV (432 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 0 /\ MOD (432 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 432 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v10 "DIV (432 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 0 /\ MOD (432 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 432 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 27 /\ MOD (w) 33554432 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 905969664 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 524288 = 1728 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (w) 524288 = 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v14 "DIV (1728 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = 54 /\ MOD (1728 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh" { apply div_is { arith } { arith } }
  have v15 "DIV (28311552 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = 1728 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (28311552 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = imml + 32 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 h8 h11 h14 sb40 sb40h sb40hh simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rb40, rimm]
qed

theorem deca_tbr_0_1: !b40 imm t. b40 < 32 ==> imm < 16384 ==> t < 32 ==> decode (922746880 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (1) (t) (32 * 0 + b40) (sext 8192 18446744073709486080 imm))
proof
  intro
  obtain "?w. w = 922746880 + 524288 * b40 + 32 * imm + t" { exists "922746880 + 524288 * b40 + 32 * imm + t"; simp }
  have we0 "w = 922746880 + 524288 * b40 + 32 * imm + t" { assumption }
  have back "922746880 + 524288 * b40 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?b40l b40h. b40 = b40l + 4 * b40h /\ b40l < 4 /\ b40h < 8" { exists "MOD b40 4" "DIV b40 4"; have pk "0 < 4" { arith }; note dm div_mod "b40" "4"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40 "b40 = b40l + 4 * b40h" { assumption }
  obtain "?b40hl b40hh. b40h = b40hl + 2 * b40hh /\ b40hl < 2 /\ b40hh < 4" { exists "MOD b40h 2" "DIV b40h 2"; have pk "0 < 2" { arith }; note dm div_mod "b40h" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40h "b40h = b40hl + 2 * b40hh" { assumption }
  obtain "?b40hhl b40hhh. b40hh = b40hhl + 2 * b40hhh /\ b40hhl < 2 /\ b40hhh < 2" { exists "MOD b40hh 2" "DIV b40hh 2"; have pk "0 < 2" { arith }; note dm div_mod "b40hh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40hh "b40hh = b40hhl + 2 * b40hhh" { assumption }
  obtain "?imml immh. imm = imml + 32 * immh /\ imml < 32 /\ immh < 512" { exists "MOD imm 32" "DIV imm 32"; have pk "0 < 32" { arith }; note dm div_mod "imm" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 32 * immh" { assumption }
  have we "w = 922746880 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { rewrite [we0]; rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; rewrite [simm]; arith }
  have rb40 "b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh = b40" { rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; arith }
  have rimm "imml + 32 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 440 + b40hl + 2 * b40hhl + 4 * b40hhh /\ MOD (w) 2097152 = 524288 * b40l + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 28835840 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 901120 + 512 * b40l + 2048 * b40hl + 4096 * b40hhl + 8192 * b40hhh + immh /\ MOD (w) 1024 = 32 * imml + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 220 + b40hhl + 2 * b40hhh /\ MOD (w) 4194304 = 524288 * b40l + 2097152 * b40hl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 55 /\ MOD (w) 16777216 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 13 /\ MOD (w) 67108864 = 50331648 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 110 + b40hhh /\ MOD (w) 8388608 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v7 "DIV (110 + b40hhh) 64 = 1 /\ MOD (110 + b40hhh) 64 = 46 + b40hhh" { apply div_is { arith } { arith } }
  have v8 "DIV (440 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 1 /\ MOD (440 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 184 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v9 "DIV (440 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 0 /\ MOD (440 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 440 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v10 "DIV (440 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 0 /\ MOD (440 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 440 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 27 /\ MOD (w) 33554432 = 16777216 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 922746880 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 524288 = 1760 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (w) 524288 = 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v14 "DIV (1760 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = 55 /\ MOD (1760 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh" { apply div_is { arith } { arith } }
  have v15 "DIV (28835840 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = 1760 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (28835840 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = imml + 32 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 h8 h11 h14 sb40 sb40h sb40hh simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rb40, rimm]
qed

theorem deca_tbr_1_0: !b40 imm t. b40 < 32 ==> imm < 16384 ==> t < 32 ==> decode (3053453312 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (0) (t) (32 * 1 + b40) (sext 8192 18446744073709486080 imm))
proof
  intro
  obtain "?w. w = 3053453312 + 524288 * b40 + 32 * imm + t" { exists "3053453312 + 524288 * b40 + 32 * imm + t"; simp }
  have we0 "w = 3053453312 + 524288 * b40 + 32 * imm + t" { assumption }
  have back "3053453312 + 524288 * b40 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?b40l b40h. b40 = b40l + 4 * b40h /\ b40l < 4 /\ b40h < 8" { exists "MOD b40 4" "DIV b40 4"; have pk "0 < 4" { arith }; note dm div_mod "b40" "4"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40 "b40 = b40l + 4 * b40h" { assumption }
  obtain "?b40hl b40hh. b40h = b40hl + 2 * b40hh /\ b40hl < 2 /\ b40hh < 4" { exists "MOD b40h 2" "DIV b40h 2"; have pk "0 < 2" { arith }; note dm div_mod "b40h" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40h "b40h = b40hl + 2 * b40hh" { assumption }
  obtain "?b40hhl b40hhh. b40hh = b40hhl + 2 * b40hhh /\ b40hhl < 2 /\ b40hhh < 2" { exists "MOD b40hh 2" "DIV b40hh 2"; have pk "0 < 2" { arith }; note dm div_mod "b40hh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40hh "b40hh = b40hhl + 2 * b40hhh" { assumption }
  obtain "?imml immh. imm = imml + 32 * immh /\ imml < 32 /\ immh < 512" { exists "MOD imm 32" "DIV imm 32"; have pk "0 < 32" { arith }; note dm div_mod "imm" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 32 * immh" { assumption }
  have we "w = 3053453312 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { rewrite [we0]; rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; rewrite [simm]; arith }
  have rb40 "b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh = b40" { rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; arith }
  have rimm "imml + 32 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1456 + b40hl + 2 * b40hhl + 4 * b40hhh /\ MOD (w) 2097152 = 524288 * b40l + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 95420416 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2981888 + 512 * b40l + 2048 * b40hl + 4096 * b40hhl + 8192 * b40hhh + immh /\ MOD (w) 1024 = 32 * imml + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 728 + b40hhl + 2 * b40hhh /\ MOD (w) 4194304 = 524288 * b40l + 2097152 * b40hl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 182 /\ MOD (w) 16777216 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 45 /\ MOD (w) 67108864 = 33554432 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 364 + b40hhh /\ MOD (w) 8388608 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v7 "DIV (364 + b40hhh) 64 = 5 /\ MOD (364 + b40hhh) 64 = 44 + b40hhh" { apply div_is { arith } { arith } }
  have v8 "DIV (1456 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 5 /\ MOD (1456 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 176 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v9 "DIV (1456 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 2 /\ MOD (1456 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 432 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v10 "DIV (1456 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 1 /\ MOD (1456 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 432 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 91 /\ MOD (w) 33554432 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 905969664 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 524288 = 5824 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (w) 524288 = 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v14 "DIV (5824 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = 182 /\ MOD (5824 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh" { apply div_is { arith } { arith } }
  have v15 "DIV (95420416 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = 5824 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (95420416 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = imml + 32 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 h8 h11 h14 sb40 sb40h sb40hh simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rb40, rimm]
qed

theorem deca_tbr_1_1: !b40 imm t. b40 < 32 ==> imm < 16384 ==> t < 32 ==> decode (3070230528 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (1) (t) (32 * 1 + b40) (sext 8192 18446744073709486080 imm))
proof
  intro
  obtain "?w. w = 3070230528 + 524288 * b40 + 32 * imm + t" { exists "3070230528 + 524288 * b40 + 32 * imm + t"; simp }
  have we0 "w = 3070230528 + 524288 * b40 + 32 * imm + t" { assumption }
  have back "3070230528 + 524288 * b40 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?b40l b40h. b40 = b40l + 4 * b40h /\ b40l < 4 /\ b40h < 8" { exists "MOD b40 4" "DIV b40 4"; have pk "0 < 4" { arith }; note dm div_mod "b40" "4"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40 "b40 = b40l + 4 * b40h" { assumption }
  obtain "?b40hl b40hh. b40h = b40hl + 2 * b40hh /\ b40hl < 2 /\ b40hh < 4" { exists "MOD b40h 2" "DIV b40h 2"; have pk "0 < 2" { arith }; note dm div_mod "b40h" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40h "b40h = b40hl + 2 * b40hh" { assumption }
  obtain "?b40hhl b40hhh. b40hh = b40hhl + 2 * b40hhh /\ b40hhl < 2 /\ b40hhh < 2" { exists "MOD b40hh 2" "DIV b40hh 2"; have pk "0 < 2" { arith }; note dm div_mod "b40hh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have sb40hh "b40hh = b40hhl + 2 * b40hhh" { assumption }
  obtain "?imml immh. imm = imml + 32 * immh /\ imml < 32 /\ immh < 512" { exists "MOD imm 32" "DIV imm 32"; have pk "0 < 32" { arith }; note dm div_mod "imm" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 32 * immh" { assumption }
  have we "w = 3070230528 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { rewrite [we0]; rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; rewrite [simm]; arith }
  have rb40 "b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh = b40" { rewrite [sb40]; rewrite [sb40h]; rewrite [sb40hh]; arith }
  have rimm "imml + 32 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1464 + b40hl + 2 * b40hhl + 4 * b40hhh /\ MOD (w) 2097152 = 524288 * b40l + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 95944704 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2998272 + 512 * b40l + 2048 * b40hl + 4096 * b40hhl + 8192 * b40hhh + immh /\ MOD (w) 1024 = 32 * imml + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 732 + b40hhl + 2 * b40hhh /\ MOD (w) 4194304 = 524288 * b40l + 2097152 * b40hl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 183 /\ MOD (w) 16777216 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 45 /\ MOD (w) 67108864 = 50331648 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 366 + b40hhh /\ MOD (w) 8388608 = 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v7 "DIV (366 + b40hhh) 64 = 5 /\ MOD (366 + b40hhh) 64 = 46 + b40hhh" { apply div_is { arith } { arith } }
  have v8 "DIV (1464 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 5 /\ MOD (1464 + b40hl + 2 * b40hhl + 4 * b40hhh) 256 = 184 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v9 "DIV (1464 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 2 /\ MOD (1464 + b40hl + 2 * b40hhl + 4 * b40hhh) 512 = 440 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v10 "DIV (1464 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 1 /\ MOD (1464 + b40hl + 2 * b40hhl + 4 * b40hhh) 1024 = 440 + b40hl + 2 * b40hhl + 4 * b40hhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 91 /\ MOD (w) 33554432 = 16777216 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 922746880 + 524288 * b40l + 2097152 * b40hl + 4194304 * b40hhl + 8388608 * b40hhh + 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (w) 524288 = 5856 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (w) 524288 = 32 * imml + 1024 * immh + t" { apply div_is { arith } { arith } }
  have v14 "DIV (5856 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = 183 /\ MOD (5856 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh) 32 = b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh" { apply div_is { arith } { arith } }
  have v15 "DIV (95944704 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = 5856 + b40l + 4 * b40hl + 8 * b40hhl + 16 * b40hhh /\ MOD (95944704 + 16384 * b40l + 65536 * b40hl + 131072 * b40hhl + 262144 * b40hhh + imml + 32 * immh) 16384 = imml + 32 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 h8 h11 h14 sb40 sb40h sb40hh simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rb40, rimm]
qed

theorem encw_tbr: !b5 op b40 imm t. b5 < 2 ==> op < 2 ==> b40 < 32 ==> imm < 16384 ==> t < 32 ==> decode (905969664 + 2147483648 * b5 + 16777216 * op + 524288 * b40 + 32 * imm + t) = Ext (Tbr (op) (t) (32 * b5 + b40) (sext 8192 18446744073709486080 imm))
proof
  intro_as b5 op b40 imm t; take r0; take r1; take r2; take r3; take r4
  have c_b5 "b5 = 0 \/ b5 = 1" { arith }
  have c_op "op = 0 \/ op = 1" { arith }
  cases c_b5
  {
    cases c_op
    {
      have t "decode (905969664 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (0) (t) (32 * 0 + b40) (sext 8192 18446744073709486080 imm))" { apply deca_tbr_0_0 >> assumption | arith | simp }; have e "905969664 + 2147483648 * b5 + 16777216 * op + 524288 * b40 + 32 * imm + t = 905969664 + 524288 * b40 + 32 * imm + t" { arith }; rewrite [e, t]; simp
    }
    {
      have t "decode (922746880 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (1) (t) (32 * 0 + b40) (sext 8192 18446744073709486080 imm))" { apply deca_tbr_0_1 >> assumption | arith | simp }; have e "905969664 + 2147483648 * b5 + 16777216 * op + 524288 * b40 + 32 * imm + t = 922746880 + 524288 * b40 + 32 * imm + t" { arith }; rewrite [e, t]; simp
    }
  }
  {
    cases c_op
    {
      have t "decode (3053453312 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (0) (t) (32 * 1 + b40) (sext 8192 18446744073709486080 imm))" { apply deca_tbr_1_0 >> assumption | arith | simp }; have e "905969664 + 2147483648 * b5 + 16777216 * op + 524288 * b40 + 32 * imm + t = 3053453312 + 524288 * b40 + 32 * imm + t" { arith }; rewrite [e, t]; simp
    }
    {
      have t "decode (3070230528 + 524288 * b40 + 32 * imm + t) = Ext (Tbr (1) (t) (32 * 1 + b40) (sext 8192 18446744073709486080 imm))" { apply deca_tbr_1_1 >> assumption | arith | simp }; have e "905969664 + 2147483648 * b5 + 16777216 * op + 524288 * b40 + 32 * imm + t = 3070230528 + 524288 * b40 + 32 * imm + t" { arith }; rewrite [e, t]; simp
    }
  }
qed

theorem deca_ldlit_0: !imm t. imm < 524288 ==> t < 32 ==> decode (402653184 + 32 * imm + t) = Ext (Ldlit ((if 0 = 1 then 3 else 2)) ((if 0 = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 402653184 + 32 * imm + t" { exists "402653184 + 32 * imm + t"; simp }
  have we0 "w = 402653184 + 32 * imm + t" { assumption }
  have back "402653184 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 402653184 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 192 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 32 * immll + 1024 * immlh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 12582912 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 393216 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 32 * immll + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 96 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 32 * immll + 1024 * immlh + 2097152 * immhl + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 24 /\ MOD (w) 16777216 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 6 /\ MOD (w) 67108864 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 48 + immhhh /\ MOD (w) 8388608 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + t" { apply div_is { arith } { arith } }
  have v7 "DIV (48 + immhhh) 64 = 0 /\ MOD (48 + immhhh) 64 = 48 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (192 + immhl + 2 * immhhl + 4 * immhhh) 256 = 0 /\ MOD (192 + immhl + 2 * immhhl + 4 * immhhh) 256 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (192 + immhl + 2 * immhhl + 4 * immhhh) 512 = 0 /\ MOD (192 + immhl + 2 * immhhl + 4 * immhhh) 512 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (192 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (192 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 12 /\ MOD (w) 33554432 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 402653184 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (12582912 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 24 /\ MOD (12582912 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 h7 h10 h13 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldlit_1: !imm t. imm < 524288 ==> t < 32 ==> decode (1476395008 + 32 * imm + t) = Ext (Ldlit ((if 1 = 1 then 3 else 2)) ((if 1 = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 1476395008 + 32 * imm + t" { exists "1476395008 + 32 * imm + t"; simp }
  have we0 "w = 1476395008 + 32 * imm + t" { assumption }
  have back "1476395008 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 1476395008 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 704 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 32 * immll + 1024 * immlh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 46137344 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1441792 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 32 * immll + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 352 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 32 * immll + 1024 * immlh + 2097152 * immhl + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 88 /\ MOD (w) 16777216 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 22 /\ MOD (w) 67108864 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 176 + immhhh /\ MOD (w) 8388608 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + t" { apply div_is { arith } { arith } }
  have v7 "DIV (176 + immhhh) 64 = 2 /\ MOD (176 + immhhh) 64 = 48 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (704 + immhl + 2 * immhhl + 4 * immhhh) 256 = 2 /\ MOD (704 + immhl + 2 * immhhl + 4 * immhhh) 256 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (704 + immhl + 2 * immhhl + 4 * immhhh) 512 = 1 /\ MOD (704 + immhl + 2 * immhhl + 4 * immhhh) 512 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (704 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 0 /\ MOD (704 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 704 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 44 /\ MOD (w) 33554432 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 402653184 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (46137344 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 88 /\ MOD (46137344 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 h7 h10 h13 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem deca_ldlit_2: !imm t. imm < 524288 ==> t < 32 ==> decode (2550136832 + 32 * imm + t) = Ext (Ldlit ((if 2 = 1 then 3 else 2)) ((if 2 = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 imm))
proof
  intro
  obtain "?w. w = 2550136832 + 32 * imm + t" { exists "2550136832 + 32 * imm + t"; simp }
  have we0 "w = 2550136832 + 32 * imm + t" { assumption }
  have back "2550136832 + 32 * imm + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 65536 * immh /\ imml < 65536 /\ immh < 8" { exists "MOD imm 65536" "DIV imm 65536"; have pk "0 < 65536" { arith }; note dm div_mod "imm" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 65536 * immh" { assumption }
  obtain "?immll immlh. imml = immll + 32 * immlh /\ immll < 32 /\ immlh < 2048" { exists "MOD imml 32" "DIV imml 32"; have pk "0 < 32" { arith }; note dm div_mod "imml" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have simml "imml = immll + 32 * immlh" { assumption }
  obtain "?immhl immhh. immh = immhl + 2 * immhh /\ immhl < 2 /\ immhh < 4" { exists "MOD immh 2" "DIV immh 2"; have pk "0 < 2" { arith }; note dm div_mod "immh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmh "immh = immhl + 2 * immhh" { assumption }
  obtain "?immhhl immhhh. immhh = immhhl + 2 * immhhh /\ immhhl < 2 /\ immhhh < 2" { exists "MOD immhh 2" "DIV immhh 2"; have pk "0 < 2" { arith }; note dm div_mod "immhh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have simmhh "immhh = immhhl + 2 * immhhh" { assumption }
  have we "w = 2550136832 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { rewrite [we0]; rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have rimm "immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh = imm" { rewrite [simm]; rewrite [simml]; rewrite [simmh]; rewrite [simmhh]; arith }
  have v0 "DIV (w) 2097152 = 1216 + immhl + 2 * immhhl + 4 * immhhh /\ MOD (w) 2097152 = 32 * immll + 1024 * immlh + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 79691776 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2490368 + immlh + 2048 * immhl + 4096 * immhhl + 8192 * immhhh /\ MOD (w) 1024 = 32 * immll + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 608 + immhhl + 2 * immhhh /\ MOD (w) 4194304 = 32 * immll + 1024 * immlh + 2097152 * immhl + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 152 /\ MOD (w) 16777216 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 38 /\ MOD (w) 67108864 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 304 + immhhh /\ MOD (w) 8388608 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + t" { apply div_is { arith } { arith } }
  have v7 "DIV (304 + immhhh) 64 = 4 /\ MOD (304 + immhhh) 64 = 48 + immhhh" { apply div_is { arith } { arith } }
  have v8 "DIV (1216 + immhl + 2 * immhhl + 4 * immhhh) 256 = 4 /\ MOD (1216 + immhl + 2 * immhhl + 4 * immhhh) 256 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v9 "DIV (1216 + immhl + 2 * immhhl + 4 * immhhh) 512 = 2 /\ MOD (1216 + immhl + 2 * immhhl + 4 * immhhh) 512 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v10 "DIV (1216 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 1 /\ MOD (1216 + immhl + 2 * immhhl + 4 * immhhh) 1024 = 192 + immhl + 2 * immhhl + 4 * immhhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 33554432 = 76 /\ MOD (w) 33554432 = 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 402653184 + 32 * immll + 1024 * immlh + 2097152 * immhl + 4194304 * immhhl + 8388608 * immhhh + t" { apply div_is { arith } { arith } }
  have v13 "DIV (79691776 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = 152 /\ MOD (79691776 + immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh) 524288 = immll + 32 * immlh + 65536 * immhl + 131072 * immhhl + 262144 * immhhh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 h7 h10 h13 simm simml simmh simmhh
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
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n23, n24, n25, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n54, n55, n56, n57, n58, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, rimm]
qed

theorem encw_ldlit: !opc imm t. opc < 4 ==> imm < 524288 ==> t < 32 ==> (opc <= 2) ==> decode (402653184 + 1073741824 * opc + 32 * imm + t) = Ext (Ldlit ((if opc = 1 then 3 else 2)) ((if opc = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 imm))
proof
  intro_as opc imm t; take r0; take r1; take r2; take q0
  have c_opc "opc = 0 \/ opc = 1 \/ opc = 2 \/ opc = 3" { assumption | arith | cases q0 >> arith }
  cases c_opc
  {
    simp_hyp q0; have t "decode (402653184 + 32 * imm + t) = Ext (Ldlit ((if 0 = 1 then 3 else 2)) ((if 0 = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 imm))" { apply deca_ldlit_0 >> assumption | arith | simp }; have e "402653184 + 1073741824 * opc + 32 * imm + t = 402653184 + 32 * imm + t" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (1476395008 + 32 * imm + t) = Ext (Ldlit ((if 1 = 1 then 3 else 2)) ((if 1 = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 imm))" { apply deca_ldlit_1 >> assumption | arith | simp }; have e "402653184 + 1073741824 * opc + 32 * imm + t = 1476395008 + 32 * imm + t" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (2550136832 + 32 * imm + t) = Ext (Ldlit ((if 2 = 1 then 3 else 2)) ((if 2 = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 imm))" { apply deca_ldlit_2 >> assumption | arith | simp }; have e "402653184 + 1073741824 * opc + 32 * imm + t = 2550136832 + 32 * imm + t" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0
  }
qed

theorem deca_ldp_0_1_0: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (679477248 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (0) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 679477248 + 32768 * imm + 1024 * u + 32 * n + t" { exists "679477248 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 679477248 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "679477248 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 679477248 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 324 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 21233664 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 663552 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 162 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 40 /\ MOD (w) 16777216 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 81 /\ MOD (w) 8388608 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (324 + immh) 256 = 1 /\ MOD (324 + immh) 256 = 68 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (324 + immh) 512 = 0 /\ MOD (324 + immh) 512 = 324 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (324 + immh) 1024 = 0 /\ MOD (324 + immh) 1024 = 324 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 20 /\ MOD (w) 33554432 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 679477248 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (21233664 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 663552 + 32 * imml + 2048 * immh + u /\ MOD (21233664 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (663552 + 32 * imml + 2048 * immh + u) 32 = 20736 + imml + 64 * immh /\ MOD (663552 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 20736 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (20736 + imml + 64 * immh) 128 = 162 /\ MOD (20736 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_0_1_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (683671552 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (1) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 683671552 + 32768 * imm + 1024 * u + 32 * n + t" { exists "683671552 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 683671552 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "683671552 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 683671552 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 326 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 21364736 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 667648 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 163 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 40 /\ MOD (w) 16777216 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 81 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (326 + immh) 256 = 1 /\ MOD (326 + immh) 256 = 70 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (326 + immh) 512 = 0 /\ MOD (326 + immh) 512 = 326 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (326 + immh) 1024 = 0 /\ MOD (326 + immh) 1024 = 326 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 20 /\ MOD (w) 33554432 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 683671552 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (667648 + 32 * imml + 2048 * immh + u) 32 = 20864 + imml + 64 * immh /\ MOD (667648 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (21364736 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 667648 + 32 * imml + 2048 * immh + u /\ MOD (21364736 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 20864 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (20864 + imml + 64 * immh) 128 = 163 /\ MOD (20864 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_0_2_0: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> decode (687865856 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (0) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 687865856 + 32768 * imm + 1024 * u + 32 * n + t" { exists "687865856 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 687865856 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "687865856 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 687865856 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 328 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 21495808 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 671744 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 164 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 41 /\ MOD (w) 16777216 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 16777216 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 82 /\ MOD (w) 8388608 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (328 + immh) 256 = 1 /\ MOD (328 + immh) 256 = 72 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (328 + immh) 512 = 0 /\ MOD (328 + immh) 512 = 328 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (328 + immh) 1024 = 0 /\ MOD (328 + immh) 1024 = 328 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 20 /\ MOD (w) 33554432 = 16777216 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 687865856 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (671744 + 32 * imml + 2048 * immh + u) 32 = 20992 + imml + 64 * immh /\ MOD (671744 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (21495808 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 671744 + 32 * imml + 2048 * immh + u /\ MOD (21495808 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 20992 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (20992 + imml + 64 * immh) 128 = 164 /\ MOD (20992 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h5 we0 we back h6 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_0_2_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> decode (692060160 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (1) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 692060160 + 32768 * imm + 1024 * u + 32 * n + t" { exists "692060160 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 692060160 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "692060160 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 692060160 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 330 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 21626880 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 675840 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 165 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 41 /\ MOD (w) 16777216 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 20971520 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 82 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (330 + immh) 256 = 1 /\ MOD (330 + immh) 256 = 74 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (330 + immh) 512 = 0 /\ MOD (330 + immh) 512 = 330 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (330 + immh) 1024 = 0 /\ MOD (330 + immh) 1024 = 330 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 20 /\ MOD (w) 33554432 = 20971520 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 692060160 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (675840 + 32 * imml + 2048 * immh + u) 32 = 21120 + imml + 64 * immh /\ MOD (675840 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (21626880 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 675840 + 32 * imml + 2048 * immh + u /\ MOD (21626880 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 21120 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (21120 + imml + 64 * immh) 128 = 165 /\ MOD (21120 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_0_3_0: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (696254464 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (0) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 696254464 + 32768 * imm + 1024 * u + 32 * n + t" { exists "696254464 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 696254464 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "696254464 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 696254464 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 332 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 21757952 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 679936 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 166 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 41 /\ MOD (w) 16777216 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 25165824 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 83 /\ MOD (w) 8388608 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (332 + immh) 256 = 1 /\ MOD (332 + immh) 256 = 76 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (332 + immh) 512 = 0 /\ MOD (332 + immh) 512 = 332 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (332 + immh) 1024 = 0 /\ MOD (332 + immh) 1024 = 332 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 20 /\ MOD (w) 33554432 = 25165824 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 696254464 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (21757952 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 679936 + 32 * imml + 2048 * immh + u /\ MOD (21757952 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (679936 + 32 * imml + 2048 * immh + u) 32 = 21248 + imml + 64 * immh /\ MOD (679936 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 21248 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (21248 + imml + 64 * immh) 128 = 166 /\ MOD (21248 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_0_3_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (700448768 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (1) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 700448768 + 32768 * imm + 1024 * u + 32 * n + t" { exists "700448768 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 700448768 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "700448768 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 700448768 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 334 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 21889024 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 684032 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 167 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 41 /\ MOD (w) 16777216 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 29360128 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 83 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (334 + immh) 256 = 1 /\ MOD (334 + immh) 256 = 78 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (334 + immh) 512 = 0 /\ MOD (334 + immh) 512 = 334 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (334 + immh) 1024 = 0 /\ MOD (334 + immh) 1024 = 334 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 20 /\ MOD (w) 33554432 = 29360128 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 700448768 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (684032 + 32 * imml + 2048 * immh + u) 32 = 21376 + imml + 64 * immh /\ MOD (684032 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (21889024 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 684032 + 32 * imml + 2048 * immh + u /\ MOD (21889024 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 21376 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (21376 + imml + 64 * immh) 128 = 167 /\ MOD (21376 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_1_1_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (1757413376 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (1) (1) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 1 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 1757413376 + 32768 * imm + 1024 * u + 32 * n + t" { exists "1757413376 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 1757413376 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "1757413376 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 1757413376 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 838 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 54919168 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1716224 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 419 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 104 /\ MOD (w) 16777216 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 209 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (838 + immh) 256 = 3 /\ MOD (838 + immh) 256 = 70 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (838 + immh) 512 = 1 /\ MOD (838 + immh) 512 = 326 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (838 + immh) 1024 = 0 /\ MOD (838 + immh) 1024 = 838 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 52 /\ MOD (w) 33554432 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 683671552 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1716224 + 32 * imml + 2048 * immh + u) 32 = 53632 + imml + 64 * immh /\ MOD (1716224 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (54919168 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 1716224 + 32 * imml + 2048 * immh + u /\ MOD (54919168 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 53632 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (53632 + imml + 64 * immh) 128 = 419 /\ MOD (53632 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_1_2_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> decode (1765801984 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (1) (1) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 1 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 1765801984 + 32768 * imm + 1024 * u + 32 * n + t" { exists "1765801984 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 1765801984 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "1765801984 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 1765801984 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 842 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55181312 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1724416 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 421 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 105 /\ MOD (w) 16777216 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 20971520 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 210 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (842 + immh) 256 = 3 /\ MOD (842 + immh) 256 = 74 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (842 + immh) 512 = 1 /\ MOD (842 + immh) 512 = 330 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (842 + immh) 1024 = 0 /\ MOD (842 + immh) 1024 = 842 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 52 /\ MOD (w) 33554432 = 20971520 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 692060160 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1724416 + 32 * imml + 2048 * immh + u) 32 = 53888 + imml + 64 * immh /\ MOD (1724416 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (55181312 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 1724416 + 32 * imml + 2048 * immh + u /\ MOD (55181312 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 53888 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (53888 + imml + 64 * immh) 128 = 421 /\ MOD (53888 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_1_3_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (1774190592 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (1) (1) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 1 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 1774190592 + 32768 * imm + 1024 * u + 32 * n + t" { exists "1774190592 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 1774190592 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "1774190592 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 1774190592 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 846 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55443456 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1732608 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 423 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 105 /\ MOD (w) 16777216 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 29360128 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 211 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (846 + immh) 256 = 3 /\ MOD (846 + immh) 256 = 78 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (846 + immh) 512 = 1 /\ MOD (846 + immh) 512 = 334 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (846 + immh) 1024 = 0 /\ MOD (846 + immh) 1024 = 846 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 52 /\ MOD (w) 33554432 = 29360128 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 700448768 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (1732608 + 32 * imml + 2048 * immh + u) 32 = 54144 + imml + 64 * immh /\ MOD (1732608 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (55443456 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 1732608 + 32 * imml + 2048 * immh + u /\ MOD (55443456 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 54144 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (54144 + imml + 64 * immh) 128 = 423 /\ MOD (54144 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_2_1_0: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (2826960896 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (0) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2826960896 + 32768 * imm + 1024 * u + 32 * n + t" { exists "2826960896 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 2826960896 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "2826960896 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 2826960896 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1348 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 88342528 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2760704 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 674 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 168 /\ MOD (w) 16777216 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 337 /\ MOD (w) 8388608 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1348 + immh) 256 = 5 /\ MOD (1348 + immh) 256 = 68 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1348 + immh) 512 = 2 /\ MOD (1348 + immh) 512 = 324 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1348 + immh) 1024 = 1 /\ MOD (1348 + immh) 1024 = 324 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 84 /\ MOD (w) 33554432 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 679477248 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (88342528 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 2760704 + 32 * imml + 2048 * immh + u /\ MOD (88342528 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (2760704 + 32 * imml + 2048 * immh + u) 32 = 86272 + imml + 64 * immh /\ MOD (2760704 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 86272 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (86272 + imml + 64 * immh) 128 = 674 /\ MOD (86272 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_2_1_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (2831155200 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (1) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2831155200 + 32768 * imm + 1024 * u + 32 * n + t" { exists "2831155200 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 2831155200 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "2831155200 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 2831155200 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1350 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 88473600 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2764800 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 675 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 168 /\ MOD (w) 16777216 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 337 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1350 + immh) 256 = 5 /\ MOD (1350 + immh) 256 = 70 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1350 + immh) 512 = 2 /\ MOD (1350 + immh) 512 = 326 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1350 + immh) 1024 = 1 /\ MOD (1350 + immh) 1024 = 326 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 84 /\ MOD (w) 33554432 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 683671552 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (2764800 + 32 * imml + 2048 * immh + u) 32 = 86400 + imml + 64 * immh /\ MOD (2764800 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (88473600 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 2764800 + 32 * imml + 2048 * immh + u /\ MOD (88473600 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 86400 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (86400 + imml + 64 * immh) 128 = 675 /\ MOD (86400 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_2_2_0: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> decode (2835349504 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (0) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2835349504 + 32768 * imm + 1024 * u + 32 * n + t" { exists "2835349504 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 2835349504 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "2835349504 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 2835349504 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1352 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 88604672 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2768896 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 676 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 169 /\ MOD (w) 16777216 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 16777216 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 338 /\ MOD (w) 8388608 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1352 + immh) 256 = 5 /\ MOD (1352 + immh) 256 = 72 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1352 + immh) 512 = 2 /\ MOD (1352 + immh) 512 = 328 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1352 + immh) 1024 = 1 /\ MOD (1352 + immh) 1024 = 328 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 84 /\ MOD (w) 33554432 = 16777216 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 687865856 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (2768896 + 32 * imml + 2048 * immh + u) 32 = 86528 + imml + 64 * immh /\ MOD (2768896 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (88604672 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 2768896 + 32 * imml + 2048 * immh + u /\ MOD (88604672 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 86528 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (86528 + imml + 64 * immh) 128 = 676 /\ MOD (86528 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h5 we0 we back h6 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_2_2_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> decode (2839543808 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (1) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2839543808 + 32768 * imm + 1024 * u + 32 * n + t" { exists "2839543808 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 2839543808 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "2839543808 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 2839543808 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1354 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 88735744 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2772992 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 677 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 169 /\ MOD (w) 16777216 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 20971520 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 338 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1354 + immh) 256 = 5 /\ MOD (1354 + immh) 256 = 74 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1354 + immh) 512 = 2 /\ MOD (1354 + immh) 512 = 330 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1354 + immh) 1024 = 1 /\ MOD (1354 + immh) 1024 = 330 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 84 /\ MOD (w) 33554432 = 20971520 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 692060160 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (2772992 + 32 * imml + 2048 * immh + u) 32 = 86656 + imml + 64 * immh /\ MOD (2772992 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (88735744 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 2772992 + 32 * imml + 2048 * immh + u /\ MOD (88735744 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 86656 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (86656 + imml + 64 * immh) 128 = 677 /\ MOD (86656 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_2_3_0: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (2843738112 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (0) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2843738112 + 32768 * imm + 1024 * u + 32 * n + t" { exists "2843738112 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 2843738112 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "2843738112 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 2843738112 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1356 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 88866816 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2777088 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 678 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 169 /\ MOD (w) 16777216 = 8388608 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 25165824 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 339 /\ MOD (w) 8388608 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1356 + immh) 256 = 5 /\ MOD (1356 + immh) 256 = 76 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1356 + immh) 512 = 2 /\ MOD (1356 + immh) 512 = 332 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1356 + immh) 1024 = 1 /\ MOD (1356 + immh) 1024 = 332 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 84 /\ MOD (w) 33554432 = 25165824 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 696254464 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (88866816 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 2777088 + 32 * imml + 2048 * immh + u /\ MOD (88866816 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v13 "DIV (2777088 + 32 * imml + 2048 * immh + u) 32 = 86784 + imml + 64 * immh /\ MOD (2777088 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 86784 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (86784 + imml + 64 * immh) 128 = 678 /\ MOD (86784 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem deca_ldp_2_3_1: !imm u n t. imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (~(t = u)) ==> ((~(t = n) /\ ~(u = n) \/ n = 31)) ==> decode (2847932416 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (1) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro
  obtain "?w. w = 2847932416 + 32768 * imm + 1024 * u + 32 * n + t" { exists "2847932416 + 32768 * imm + 1024 * u + 32 * n + t"; simp }
  have we0 "w = 2847932416 + 32768 * imm + 1024 * u + 32 * n + t" { assumption }
  have back "2847932416 + 32768 * imm + 1024 * u + 32 * n + t = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 64 * immh /\ imml < 64 /\ immh < 2" { exists "MOD imm 64" "DIV imm 64"; have pk "0 < 64" { arith }; note dm div_mod "imm" "64"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 64 * immh" { assumption }
  have we "w = 2847932416 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 64 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1358 + immh /\ MOD (w) 2097152 = 32768 * imml + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 88997888 + 1024 * imml + 65536 * immh + 32 * u + n /\ MOD (w) 32 = t" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2781184 + 32 * imml + 2048 * immh + u /\ MOD (w) 1024 = 32 * n + t" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 679 /\ MOD (w) 4194304 = 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 169 /\ MOD (w) 16777216 = 12582912 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 29360128 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 339 /\ MOD (w) 8388608 = 4194304 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v7 "DIV (1358 + immh) 256 = 5 /\ MOD (1358 + immh) 256 = 78 + immh" { apply div_is { arith } { arith } }
  have v8 "DIV (1358 + immh) 512 = 2 /\ MOD (1358 + immh) 512 = 334 + immh" { apply div_is { arith } { arith } }
  have v9 "DIV (1358 + immh) 1024 = 1 /\ MOD (1358 + immh) 1024 = 334 + immh" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 33554432 = 84 /\ MOD (w) 33554432 = 29360128 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 700448768 + 32768 * imml + 2097152 * immh + 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v12 "DIV (2781184 + 32 * imml + 2048 * immh + u) 32 = 86912 + imml + 64 * immh /\ MOD (2781184 + 32 * imml + 2048 * immh + u) 32 = u" { apply div_is { arith } { arith } }
  have v13 "DIV (88997888 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = 2781184 + 32 * imml + 2048 * immh + u /\ MOD (88997888 + 1024 * imml + 65536 * immh + 32 * u + n) 32 = n" { apply div_is { arith } { arith } }
  have v14 "DIV (w) 32768 = 86912 + imml + 64 * immh /\ MOD (w) 32768 = 1024 * u + 32 * n + t" { apply div_is { arith } { arith } }
  have v15 "DIV (86912 + imml + 64 * immh) 128 = 679 /\ MOD (86912 + imml + 64 * immh) 128 = imml + 64 * immh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n63 "MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n64 "MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n65 "MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n66 "MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n67 "MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n71 "(DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]; arith }
  have n78 "MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n63, n64, n65, n66, n67, n71, n78]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rimm]
qed

theorem encw_ldp: !opc sel l imm u n t. opc < 4 ==> sel < 8 ==> l < 2 ==> imm < 128 ==> u < 32 ==> n < 32 ==> t < 32 ==> (1 <= sel /\ sel <= 3) ==> (opc = 0 \/ opc = 2 \/ opc = 1 /\ l = 1) ==> (~(l = 1 /\ t = u)) ==> (sel = 2 \/ ~(t = n) /\ ~(u = n) \/ n = 31) ==> decode (671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (opc) (l) (t) (u) (n) ((if sel = 2 then 0 else if sel = 3 then 1 else 2)) ((if opc = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))
proof
  intro_as opc sel l imm u n t; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take q0; take q1; take q2; take q3
  have c_opc "opc = 0 \/ opc = 1 \/ opc = 2 \/ opc = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_sel "sel = 0 \/ sel = 1 \/ sel = 2 \/ sel = 3 \/ sel = 4 \/ sel = 5 \/ sel = 6 \/ sel = 7" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_l "l = 0 \/ l = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  cases c_opc
  {
    cases c_sel
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (679477248 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (0) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_0_1_0 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 679477248 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (683671552 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (1) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_0_1_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 683671552 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (687865856 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (0) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_0_2_0 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 687865856 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (692060160 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (1) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_0_2_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 692060160 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (696254464 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (0) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_0_3_0 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 696254464 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (700448768 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (0) (1) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 0 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_0_3_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 700448768 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
  }
  {
    cases c_sel
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1757413376 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (1) (1) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 1 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_1_1_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 1757413376 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1765801984 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (1) (1) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 1 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_1_2_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 1765801984 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1774190592 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (1) (1) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 1 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_1_3_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 1774190592 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
  }
  {
    cases c_sel
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2826960896 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (0) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_2_1_0 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 2826960896 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2831155200 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (1) (t) (u) (n) ((if 1 = 2 then 0 else if 1 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_2_1_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 2831155200 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2835349504 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (0) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_2_2_0 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 2835349504 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2839543808 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (1) (t) (u) (n) ((if 2 = 2 then 0 else if 2 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_2_2_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 2839543808 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2843738112 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (0) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_2_3_0 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 2843738112 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2847932416 + 32768 * imm + 1024 * u + 32 * n + t) = Ext (Ldp (2) (1) (t) (u) (n) ((if 3 = 2 then 0 else if 3 = 3 then 1 else 2)) ((if 2 = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)))" { apply deca_ldp_2_3_1 >> assumption | arith | simp }; have e "671088640 + 1073741824 * opc + 8388608 * sel + 4194304 * l + 32768 * imm + 1024 * u + 32 * n + t = 2847932416 + 32768 * imm + 1024 * u + 32 * n + t" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
  }
  {
    cases c_sel
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_l
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
  }
qed

theorem trip_AddX: !sf op s d n m opt a. awf (AddX sf op s d n m opt a) ==> decode (encode (Ext (AddX sf op s d n m opt a))) = Ext (AddX sf op s d n m opt a)
proof
  intro_as sf op s d n m opt a; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) = Ext (AddX (sf) (op) (s) (d) (n) (m) (opt) (a))" { apply encw_addx >> assumption | simp }
  rewrite [t]
qed

theorem trip_Adc: !sf op s d n m. awf (Adc sf op s d n m) ==> decode (encode (Ext (Adc sf op s d n m))) = Ext (Adc sf op s d n m)
proof
  intro_as sf op s d n m; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d) = Ext (Adc (sf) (op) (s) (d) (n) (m))" { apply encw_adc >> assumption | simp }
  rewrite [t]
qed

theorem trip_Ccmp: !sf op im n v cnd f. awf (Ccmp sf op im n v cnd f) ==> decode (encode (Ext (Ccmp sf op im n v cnd f))) = Ext (Ccmp sf op im n v cnd f)
proof
  intro_as sf op im n v cnd f; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f) = Ext (Ccmp (sf) (op) (im) (n) (v) (cnd) (f))" { apply encw_ccmp >> assumption | simp }
  rewrite [t]
qed

theorem trip_Csel: !sf op o2 d n m cnd. awf (Csel sf op o2 d n m cnd) ==> decode (encode (Ext (Csel sf op o2 d n m cnd))) = Ext (Csel sf op o2 d n m cnd)
proof
  intro_as sf op o2 d n m cnd; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d) = Ext (Csel (sf) (op) (o2) (d) (n) (m) (cnd))" { apply encw_csel >> assumption | simp }
  rewrite [t]
qed

theorem trip_Dp1: !sf opc d n. awf (Dp1 sf opc d n) ==> decode (encode (Ext (Dp1 sf opc d n))) = Ext (Dp1 sf opc d n)
proof
  intro_as sf opc d n; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d) = Ext (Dp1 (sf) (opc) (d) (n))" { apply encw_dp1 >> assumption | simp }
  rewrite [t]
qed

theorem trip_Dp2: !sf opc d n m. awf (Dp2 sf opc d n m) ==> decode (encode (Ext (Dp2 sf opc d n m))) = Ext (Dp2 sf opc d n m)
proof
  intro_as sf opc d n m; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d) = Ext (Dp2 (sf) (opc) (d) (n) (m))" { apply encw_dp2 >> assumption | simp }
  rewrite [t]
qed

theorem trip_Dp3: !sf op o0 d n m a. awf (Dp3 sf op o0 d n m a) ==> decode (encode (Ext (Dp3 sf op o0 d n m a))) = Ext (Dp3 sf op o0 d n m a)
proof
  intro_as sf op o0 d n m a; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d) = Ext (Dp3 (sf) (op) (o0) (d) (n) (m) (a))" { apply encw_dp3 >> assumption | simp }
  rewrite [t]
qed

theorem trip_Bcond: !cnd off. awf (Bcond cnd off) ==> decode (encode (Ext (Bcond cnd off))) = Ext (Bcond cnd off)
proof
  intro_as cnd off; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (1409286144 + 32 * (MOD (DIV off 4) 524288) + cnd) = Ext (Bcond (cnd) (sext 262144 18446744073707454464 (MOD (DIV off 4) 524288)))" { apply encw_bcond >> assumption | simp }
  rewrite [t]
  have a0 "sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off" { assumption }
  rewrite [a0]
qed

theorem trip_Bl: !off. awf (Bl off) ==> decode (encode (Ext (Bl off))) = Ext (Bl off)
proof
  intro_as off; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (2483027968 + (MOD (DIV off 4) 67108864)) = Ext (Bl (sext 33554432 18446744073441116160 (MOD (DIV off 4) 67108864)))" { apply encw_bl >> assumption | simp }
  rewrite [t]
  have a0 "sext 33554432 18446744073441116160 (MOD (DIV off 4) 67108864) = off" { assumption }
  rewrite [a0]
qed

theorem trip_Breg: !op n. awf (Breg op n) ==> decode (encode (Ext (Breg op n))) = Ext (Breg op n)
proof
  intro_as op n; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (3592355840 + 2097152 * op + 32 * n) = Ext (Breg (op) (n))" { apply encw_breg >> assumption | simp }
  rewrite [t]
qed

theorem trip_Cbr: !sf op t off. awf (Cbr sf op t off) ==> decode (encode (Ext (Cbr sf op t off))) = Ext (Cbr sf op t off)
proof
  intro_as sf op t off; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (872415232 + 2147483648 * sf + 16777216 * op + 32 * (MOD (DIV off 4) 524288) + t) = Ext (Cbr (sf) (op) (t) (sext 262144 18446744073707454464 (MOD (DIV off 4) 524288)))" { apply encw_cbr >> assumption | simp }
  rewrite [t]
  have a0 "sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off" { assumption }
  rewrite [a0]
qed

theorem trip_Tbr: !op t b off. awf (Tbr op t b off) ==> decode (encode (Ext (Tbr op t b off))) = Ext (Tbr op t b off)
proof
  intro_as op t b off; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (905969664 + 2147483648 * (DIV b 32) + 16777216 * op + 524288 * (MOD b 32) + 32 * (MOD (DIV off 4) 16384) + t) = Ext (Tbr (op) (t) (32 * (DIV b 32) + (MOD b 32)) (sext 8192 18446744073709486080 (MOD (DIV off 4) 16384)))" { apply encw_tbr >> assumption | simp }
  rewrite [t]
  have a0 "32 * (DIV b 32) + (MOD b 32) = b" { assumption }
  have a1 "sext 8192 18446744073709486080 (MOD (DIV off 4) 16384) = off" { assumption }
  rewrite [a0, a1]
qed

theorem trip_Ldlit: !sz kd t off. awf (Ldlit sz kd t off) ==> decode (encode (Ext (Ldlit sz kd t off))) = Ext (Ldlit sz kd t off)
proof
  intro_as sz kd t off; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (402653184 + 1073741824 * ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) + 32 * (MOD (DIV off 4) 524288) + t) = Ext (Ldlit ((if ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) = 1 then 3 else 2)) ((if ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) = 2 then 2 else 1)) (t) (sext 262144 18446744073707454464 (MOD (DIV off 4) 524288)))" { apply encw_ldlit >> assumption | simp }
  rewrite [t]
  have a0 "(if ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) = 1 then 3 else 2) = sz" { assumption }
  have a1 "(if ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) = 2 then 2 else 1) = kd" { assumption }
  have a2 "sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off" { assumption }
  rewrite [a0, a1, a2]
qed

theorem trip_Ldp: !opc l t u n am off. awf (Ldp opc l t u n am off) ==> decode (encode (Ext (Ldp opc l t u n am off))) = Ext (Ldp opc l t u n am off)
proof
  intro_as opc l t u n am off; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (671088640 + 1073741824 * opc + 8388608 * ((if am = 0 then 2 else if am = 1 then 3 else 1)) + 4194304 * l + 32768 * (MOD (DIV off (if opc = 2 then 8 else 4)) 128) + 1024 * u + 32 * n + t) = Ext (Ldp (opc) (l) (t) (u) (n) ((if ((if am = 0 then 2 else if am = 1 then 3 else 1)) = 2 then 0 else if ((if am = 0 then 2 else if am = 1 then 3 else 1)) = 3 then 1 else 2)) ((if opc = 2 then (if (MOD (DIV off (if opc = 2 then 8 else 4)) 128) < 64 then (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 8 else (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 8 + 18446744073709550592) else if (MOD (DIV off (if opc = 2 then 8 else 4)) 128) < 64 then (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 4 else (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 4 + 18446744073709551104)))" { apply encw_ldp >> assumption | simp }
  rewrite [t]
  have a0 "(if ((if am = 0 then 2 else if am = 1 then 3 else 1)) = 2 then 0 else if ((if am = 0 then 2 else if am = 1 then 3 else 1)) = 3 then 1 else 2) = am" { assumption }
  have a1 "(if opc = 2 then (if (MOD (DIV off (if opc = 2 then 8 else 4)) 128) < 64 then (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 8 else (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 8 + 18446744073709550592) else if (MOD (DIV off (if opc = 2 then 8 else 4)) 128) < 64 then (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 4 else (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 4 + 18446744073709551104) = off" { assumption }
  rewrite [a0, a1]
qed
