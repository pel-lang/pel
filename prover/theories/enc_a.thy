theorem shorter: !a b c d e. (a /\ b /\ c <=> F) ==> (a /\ b /\ c /\ d /\ e <=> F)
proof intro; have no "~(a /\ b /\ c)" { rewrite [h1]; simp }; split { intro; have yes "a /\ b /\ c" { conjs >> assumption }; absurd } { intro; absurd } qed

theorem deca_movw_0_0_0: !v d. v < 65536 ==> d < 32 ==> decode (310378496 + 32 * v + d) = Ext (Movw (0) (0) (d) (0) (v))
proof
  intro
  obtain "?w. w = 310378496 + 32 * v + d" { exists "310378496 + 32 * v + d"; simp }
  have we0 "w = 310378496 + 32 * v + d" { assumption }
  have back "310378496 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 310378496 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 148 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 9699328 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 303104 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 74 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 18 /\ MOD (w) 16777216 = 8388608 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 /\ MOD (w) 67108864 = 41943040 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 37 /\ MOD (w) 8388608 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 310378496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 310378496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (9699328 + vl + 32 * vh) 65536 = 148 /\ MOD (9699328 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_0_0_1: !v d. v < 65536 ==> d < 32 ==> decode (312475648 + 32 * v + d) = Ext (Movw (0) (0) (d) (1) (v))
proof
  intro
  obtain "?w. w = 312475648 + 32 * v + d" { exists "312475648 + 32 * v + d"; simp }
  have we0 "w = 312475648 + 32 * v + d" { assumption }
  have back "312475648 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 312475648 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 149 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 9764864 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 305152 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 74 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 18 /\ MOD (w) 16777216 = 10485760 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 /\ MOD (w) 67108864 = 44040192 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 37 /\ MOD (w) 8388608 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (9764864 + vl + 32 * vh) 65536 = 149 /\ MOD (9764864 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_0_2_0: !v d. v < 65536 ==> d < 32 ==> decode (1384120320 + 32 * v + d) = Ext (Movw (0) (2) (d) (0) (v))
proof
  intro
  obtain "?w. w = 1384120320 + 32 * v + d" { exists "1384120320 + 32 * v + d"; simp }
  have we0 "w = 1384120320 + 32 * v + d" { assumption }
  have back "1384120320 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 1384120320 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 660 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 43253760 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1351680 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 330 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 82 /\ MOD (w) 16777216 = 8388608 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 20 /\ MOD (w) 67108864 = 41943040 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 165 /\ MOD (w) 8388608 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 310378496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1384120320 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (43253760 + vl + 32 * vh) 65536 = 660 /\ MOD (43253760 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_0_2_1: !v d. v < 65536 ==> d < 32 ==> decode (1386217472 + 32 * v + d) = Ext (Movw (0) (2) (d) (1) (v))
proof
  intro
  obtain "?w. w = 1386217472 + 32 * v + d" { exists "1386217472 + 32 * v + d"; simp }
  have we0 "w = 1386217472 + 32 * v + d" { assumption }
  have back "1386217472 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 1386217472 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 661 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 43319296 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1353728 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 330 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 82 /\ MOD (w) 16777216 = 10485760 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 20 /\ MOD (w) 67108864 = 44040192 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 165 /\ MOD (w) 8388608 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1386217472 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (43319296 + vl + 32 * vh) 65536 = 661 /\ MOD (43319296 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_0_3_0: !v d. v < 65536 ==> d < 32 ==> decode (1920991232 + 32 * v + d) = Ext (Movw (0) (3) (d) (0) (v))
proof
  intro
  obtain "?w. w = 1920991232 + 32 * v + d" { exists "1920991232 + 32 * v + d"; simp }
  have we0 "w = 1920991232 + 32 * v + d" { assumption }
  have back "1920991232 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 1920991232 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 916 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 60030976 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1875968 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 458 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 114 /\ MOD (w) 16777216 = 8388608 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 28 /\ MOD (w) 67108864 = 41943040 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 229 /\ MOD (w) 8388608 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 310378496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1920991232 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (60030976 + vl + 32 * vh) 65536 = 916 /\ MOD (60030976 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_0_3_1: !v d. v < 65536 ==> d < 32 ==> decode (1923088384 + 32 * v + d) = Ext (Movw (0) (3) (d) (1) (v))
proof
  intro
  obtain "?w. w = 1923088384 + 32 * v + d" { exists "1923088384 + 32 * v + d"; simp }
  have we0 "w = 1923088384 + 32 * v + d" { assumption }
  have back "1923088384 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 1923088384 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 917 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 60096512 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1878016 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 458 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 114 /\ MOD (w) 16777216 = 10485760 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 28 /\ MOD (w) 67108864 = 44040192 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 229 /\ MOD (w) 8388608 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1923088384 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (60096512 + vl + 32 * vh) 65536 = 917 /\ MOD (60096512 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_0_0: !v d. v < 65536 ==> d < 32 ==> decode (2457862144 + 32 * v + d) = Ext (Movw (1) (0) (d) (0) (v))
proof
  intro
  obtain "?w. w = 2457862144 + 32 * v + d" { exists "2457862144 + 32 * v + d"; simp }
  have we0 "w = 2457862144 + 32 * v + d" { assumption }
  have back "2457862144 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 2457862144 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1172 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 76808192 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2400256 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 586 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 146 /\ MOD (w) 16777216 = 8388608 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 41943040 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 293 /\ MOD (w) 8388608 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 310378496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 310378496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (76808192 + vl + 32 * vh) 65536 = 1172 /\ MOD (76808192 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_0_1: !v d. v < 65536 ==> d < 32 ==> decode (2459959296 + 32 * v + d) = Ext (Movw (1) (0) (d) (1) (v))
proof
  intro
  obtain "?w. w = 2459959296 + 32 * v + d" { exists "2459959296 + 32 * v + d"; simp }
  have we0 "w = 2459959296 + 32 * v + d" { assumption }
  have back "2459959296 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 2459959296 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1173 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 76873728 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2402304 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 586 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 146 /\ MOD (w) 16777216 = 10485760 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 44040192 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 293 /\ MOD (w) 8388608 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (76873728 + vl + 32 * vh) 65536 = 1173 /\ MOD (76873728 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_0_2: !v d. v < 65536 ==> d < 32 ==> decode (2462056448 + 32 * v + d) = Ext (Movw (1) (0) (d) (2) (v))
proof
  intro
  obtain "?w. w = 2462056448 + 32 * v + d" { exists "2462056448 + 32 * v + d"; simp }
  have we0 "w = 2462056448 + 32 * v + d" { assumption }
  have back "2462056448 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 2462056448 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1174 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 76939264 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2404352 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 587 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 146 /\ MOD (w) 16777216 = 12582912 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 46137344 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 293 /\ MOD (w) 8388608 = 4194304 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 314572800 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 314572800 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (76939264 + vl + 32 * vh) 65536 = 1174 /\ MOD (76939264 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_0_3: !v d. v < 65536 ==> d < 32 ==> decode (2464153600 + 32 * v + d) = Ext (Movw (1) (0) (d) (3) (v))
proof
  intro
  obtain "?w. w = 2464153600 + 32 * v + d" { exists "2464153600 + 32 * v + d"; simp }
  have we0 "w = 2464153600 + 32 * v + d" { assumption }
  have back "2464153600 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 2464153600 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1175 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 77004800 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2406400 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 587 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 146 /\ MOD (w) 16777216 = 14680064 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 48234496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 293 /\ MOD (w) 8388608 = 6291456 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 316669952 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 316669952 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (77004800 + vl + 32 * vh) 65536 = 1175 /\ MOD (77004800 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_2_1: !v d. v < 65536 ==> d < 32 ==> decode (3533701120 + 32 * v + d) = Ext (Movw (1) (2) (d) (1) (v))
proof
  intro
  obtain "?w. w = 3533701120 + 32 * v + d" { exists "3533701120 + 32 * v + d"; simp }
  have we0 "w = 3533701120 + 32 * v + d" { assumption }
  have back "3533701120 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 3533701120 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1685 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110428160 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3450880 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 842 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 210 /\ MOD (w) 16777216 = 10485760 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 52 /\ MOD (w) 67108864 = 44040192 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 421 /\ MOD (w) 8388608 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1386217472 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (110428160 + vl + 32 * vh) 65536 = 1685 /\ MOD (110428160 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_2_2: !v d. v < 65536 ==> d < 32 ==> decode (3535798272 + 32 * v + d) = Ext (Movw (1) (2) (d) (2) (v))
proof
  intro
  obtain "?w. w = 3535798272 + 32 * v + d" { exists "3535798272 + 32 * v + d"; simp }
  have we0 "w = 3535798272 + 32 * v + d" { assumption }
  have back "3535798272 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 3535798272 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1686 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110493696 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3452928 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 843 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 210 /\ MOD (w) 16777216 = 12582912 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 52 /\ MOD (w) 67108864 = 46137344 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 421 /\ MOD (w) 8388608 = 4194304 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 314572800 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1388314624 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (110493696 + vl + 32 * vh) 65536 = 1686 /\ MOD (110493696 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_2_3: !v d. v < 65536 ==> d < 32 ==> decode (3537895424 + 32 * v + d) = Ext (Movw (1) (2) (d) (3) (v))
proof
  intro
  obtain "?w. w = 3537895424 + 32 * v + d" { exists "3537895424 + 32 * v + d"; simp }
  have we0 "w = 3537895424 + 32 * v + d" { assumption }
  have back "3537895424 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 3537895424 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1687 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110559232 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3454976 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 843 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 210 /\ MOD (w) 16777216 = 14680064 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 52 /\ MOD (w) 67108864 = 48234496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 421 /\ MOD (w) 8388608 = 6291456 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 316669952 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1390411776 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (110559232 + vl + 32 * vh) 65536 = 1687 /\ MOD (110559232 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_3_0: !v d. v < 65536 ==> d < 32 ==> decode (4068474880 + 32 * v + d) = Ext (Movw (1) (3) (d) (0) (v))
proof
  intro
  obtain "?w. w = 4068474880 + 32 * v + d" { exists "4068474880 + 32 * v + d"; simp }
  have we0 "w = 4068474880 + 32 * v + d" { assumption }
  have back "4068474880 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 4068474880 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1940 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 127139840 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3973120 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 970 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 242 /\ MOD (w) 16777216 = 8388608 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 41943040 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 485 /\ MOD (w) 8388608 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 310378496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1920991232 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (127139840 + vl + 32 * vh) 65536 = 1940 /\ MOD (127139840 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_3_1: !v d. v < 65536 ==> d < 32 ==> decode (4070572032 + 32 * v + d) = Ext (Movw (1) (3) (d) (1) (v))
proof
  intro
  obtain "?w. w = 4070572032 + 32 * v + d" { exists "4070572032 + 32 * v + d"; simp }
  have we0 "w = 4070572032 + 32 * v + d" { assumption }
  have back "4070572032 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 4070572032 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1941 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 127205376 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3975168 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 970 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 242 /\ MOD (w) 16777216 = 10485760 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 44040192 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 485 /\ MOD (w) 8388608 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 312475648 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1923088384 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (127205376 + vl + 32 * vh) 65536 = 1941 /\ MOD (127205376 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_3_2: !v d. v < 65536 ==> d < 32 ==> decode (4072669184 + 32 * v + d) = Ext (Movw (1) (3) (d) (2) (v))
proof
  intro
  obtain "?w. w = 4072669184 + 32 * v + d" { exists "4072669184 + 32 * v + d"; simp }
  have we0 "w = 4072669184 + 32 * v + d" { assumption }
  have back "4072669184 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 4072669184 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1942 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 127270912 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3977216 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 971 /\ MOD (w) 4194304 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 242 /\ MOD (w) 16777216 = 12582912 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 46137344 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 485 /\ MOD (w) 8388608 = 4194304 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 314572800 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1925185536 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (127270912 + vl + 32 * vh) 65536 = 1942 /\ MOD (127270912 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem deca_movw_1_3_3: !v d. v < 65536 ==> d < 32 ==> decode (4074766336 + 32 * v + d) = Ext (Movw (1) (3) (d) (3) (v))
proof
  intro
  obtain "?w. w = 4074766336 + 32 * v + d" { exists "4074766336 + 32 * v + d"; simp }
  have we0 "w = 4074766336 + 32 * v + d" { assumption }
  have back "4074766336 + 32 * v + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?vl vh. v = vl + 32 * vh /\ vl < 32 /\ vh < 2048" { exists "MOD v 32" "DIV v 32"; have pk "0 < 32" { arith }; note dm div_mod "v" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sv "v = vl + 32 * vh" { assumption }
  have we "w = 4074766336 + 32 * vl + 1024 * vh + d" { rewrite [we0]; rewrite [sv]; arith }
  have rv "vl + 32 * vh = v" { rewrite [sv]; arith }
  have v0 "DIV (w) 2097152 = 1943 /\ MOD (w) 2097152 = 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 127336448 + vl + 32 * vh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3979264 + vh /\ MOD (w) 1024 = 32 * vl + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 971 /\ MOD (w) 4194304 = 2097152 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 242 /\ MOD (w) 16777216 = 14680064 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 48234496 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 485 /\ MOD (w) 8388608 = 6291456 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 316669952 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1927282688 + 32 * vl + 1024 * vh + d" { apply div_is { arith } { arith } }
  have v9 "DIV (127336448 + vl + 32 * vh) 65536 = 1943 /\ MOD (127336448 + vl + 32 * vh) 65536 = vl + 32 * vh" { apply div_is { arith } { arith } }
  clear h3 we0 we back h4 sv
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; arith }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, rv]
qed

theorem encw_movw: !sf opc hw v d. sf < 2 ==> opc < 4 ==> hw < 4 ==> v < 65536 ==> d < 32 ==> (~(opc = 1)) ==> (sf = 1 \/ hw < 2) ==> (~(sf = 1 /\ opc = 2 /\ hw = 0)) ==> decode (310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d) = Ext (Movw (sf) (opc) (d) (hw) (v))
proof
  intro_as sf opc hw v d; take r0; take r1; take r2; take r3; take r4; take q0; take q1; take q2
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  have c_opc "opc = 0 \/ opc = 1 \/ opc = 2 \/ opc = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  have c_hw "hw = 0 \/ hw = 1 \/ hw = 2 \/ hw = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  cases c_sf
  {
    cases c_opc
    {
      cases c_hw
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (310378496 + 32 * v + d) = Ext (Movw (0) (0) (d) (0) (v))" { apply deca_movw_0_0_0 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 310378496 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (312475648 + 32 * v + d) = Ext (Movw (0) (0) (d) (1) (v))" { apply deca_movw_0_0_1 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 312475648 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
    {
      cases c_hw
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
      cases c_hw
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (1384120320 + 32 * v + d) = Ext (Movw (0) (2) (d) (0) (v))" { apply deca_movw_0_2_0 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 1384120320 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (1386217472 + 32 * v + d) = Ext (Movw (0) (2) (d) (1) (v))" { apply deca_movw_0_2_1 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 1386217472 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
    {
      cases c_hw
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (1920991232 + 32 * v + d) = Ext (Movw (0) (3) (d) (0) (v))" { apply deca_movw_0_3_0 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 1920991232 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (1923088384 + 32 * v + d) = Ext (Movw (0) (3) (d) (1) (v))" { apply deca_movw_0_3_1 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 1923088384 + 32 * v + d" { arith }; rewrite [e, t]; simp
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
    cases c_opc
    {
      cases c_hw
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2457862144 + 32 * v + d) = Ext (Movw (1) (0) (d) (0) (v))" { apply deca_movw_1_0_0 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 2457862144 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2459959296 + 32 * v + d) = Ext (Movw (1) (0) (d) (1) (v))" { apply deca_movw_1_0_1 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 2459959296 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2462056448 + 32 * v + d) = Ext (Movw (1) (0) (d) (2) (v))" { apply deca_movw_1_0_2 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 2462056448 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2464153600 + 32 * v + d) = Ext (Movw (1) (0) (d) (3) (v))" { apply deca_movw_1_0_3 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 2464153600 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_hw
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
      cases c_hw
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3533701120 + 32 * v + d) = Ext (Movw (1) (2) (d) (1) (v))" { apply deca_movw_1_2_1 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 3533701120 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3535798272 + 32 * v + d) = Ext (Movw (1) (2) (d) (2) (v))" { apply deca_movw_1_2_2 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 3535798272 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3537895424 + 32 * v + d) = Ext (Movw (1) (2) (d) (3) (v))" { apply deca_movw_1_2_3 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 3537895424 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_hw
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4068474880 + 32 * v + d) = Ext (Movw (1) (3) (d) (0) (v))" { apply deca_movw_1_3_0 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 4068474880 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4070572032 + 32 * v + d) = Ext (Movw (1) (3) (d) (1) (v))" { apply deca_movw_1_3_1 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 4070572032 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4072669184 + 32 * v + d) = Ext (Movw (1) (3) (d) (2) (v))" { apply deca_movw_1_3_2 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 4072669184 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4074766336 + 32 * v + d) = Ext (Movw (1) (3) (d) (3) (v))" { apply deca_movw_1_3_3 >> assumption | arith | simp }; have e "310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d = 4074766336 + 32 * v + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
qed

theorem deca_addi_0_0_0_0: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (285212672 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (0) (d) (n) (imm * (1 + 4095 * 0)))
proof
  intro
  obtain "?w. w = 285212672 + 1024 * imm + 32 * n + d" { exists "285212672 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 285212672 + 1024 * imm + 32 * n + d" { assumption }
  have back "285212672 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 136 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 8912896 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 278528 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 68 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 17 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 34 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (8912896 + 32 * imml + 65536 * immh + n) 32 = 278528 + imml + 2048 * immh /\ MOD (8912896 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (278528 + imml + 2048 * immh) 4096 = 68 /\ MOD (278528 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_0_0_0_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (289406976 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (0) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 289406976 + 1024 * imm + 32 * n + d" { exists "289406976 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 289406976 + 1024 * imm + 32 * n + d" { assumption }
  have back "289406976 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 138 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 9043968 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 282624 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 69 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 17 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 34 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (9043968 + 32 * imml + 65536 * immh + n) 32 = 282624 + imml + 2048 * immh /\ MOD (9043968 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (282624 + imml + 2048 * immh) 4096 = 69 /\ MOD (282624 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_0_0_1_0: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (822083584 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (1) (d) (n) (imm * (1 + 4095 * 0)))
proof
  intro
  obtain "?w. w = 822083584 + 1024 * imm + 32 * n + d" { exists "822083584 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 822083584 + 1024 * imm + 32 * n + d" { assumption }
  have back "822083584 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 822083584 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 392 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 25690112 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 802816 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 196 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 49 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 12 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 98 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 822083584 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 822083584 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (25690112 + 32 * imml + 65536 * immh + n) 32 = 802816 + imml + 2048 * immh /\ MOD (25690112 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (802816 + imml + 2048 * immh) 4096 = 196 /\ MOD (802816 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_0_0_1_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (826277888 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (1) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 826277888 + 1024 * imm + 32 * n + d" { exists "826277888 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 826277888 + 1024 * imm + 32 * n + d" { assumption }
  have back "826277888 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 826277888 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 394 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 25821184 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 806912 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 197 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 49 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 12 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 98 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 826277888 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 826277888 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (25821184 + 32 * imml + 65536 * immh + n) 32 = 806912 + imml + 2048 * immh /\ MOD (25821184 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (806912 + imml + 2048 * immh) 4096 = 197 /\ MOD (806912 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_0_1_0_0: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (1358954496 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (0) (d) (n) (imm * (1 + 4095 * 0)))
proof
  intro
  obtain "?w. w = 1358954496 + 1024 * imm + 32 * n + d" { exists "1358954496 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 1358954496 + 1024 * imm + 32 * n + d" { assumption }
  have back "1358954496 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 1358954496 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 648 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 42467328 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1327104 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 324 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 81 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 20 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 162 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1358954496 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (42467328 + 32 * imml + 65536 * immh + n) 32 = 1327104 + imml + 2048 * immh /\ MOD (42467328 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (1327104 + imml + 2048 * immh) 4096 = 324 /\ MOD (1327104 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_0_1_0_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (1363148800 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (0) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 1363148800 + 1024 * imm + 32 * n + d" { exists "1363148800 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 1363148800 + 1024 * imm + 32 * n + d" { assumption }
  have back "1363148800 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 1363148800 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 650 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 42598400 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1331200 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 325 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 81 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 20 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 162 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1363148800 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (42598400 + 32 * imml + 65536 * immh + n) 32 = 1331200 + imml + 2048 * immh /\ MOD (42598400 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (1331200 + imml + 2048 * immh) 4096 = 325 /\ MOD (1331200 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_0_1_1_0: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (1895825408 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (1) (d) (n) (imm * (1 + 4095 * 0)))
proof
  intro
  obtain "?w. w = 1895825408 + 1024 * imm + 32 * n + d" { exists "1895825408 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 1895825408 + 1024 * imm + 32 * n + d" { assumption }
  have back "1895825408 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 1895825408 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 904 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 59244544 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1851392 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 452 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 113 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 28 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 226 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1895825408 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 822083584 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (59244544 + 32 * imml + 65536 * immh + n) 32 = 1851392 + imml + 2048 * immh /\ MOD (59244544 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (1851392 + imml + 2048 * immh) 4096 = 452 /\ MOD (1851392 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_0_1_1_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (1900019712 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (1) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 1900019712 + 1024 * imm + 32 * n + d" { exists "1900019712 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 1900019712 + 1024 * imm + 32 * n + d" { assumption }
  have back "1900019712 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 1900019712 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 906 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 59375616 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1855488 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 453 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 113 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 28 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 226 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1900019712 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 826277888 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (59375616 + 32 * imml + 65536 * immh + n) 32 = 1855488 + imml + 2048 * immh /\ MOD (59375616 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (1855488 + imml + 2048 * immh) 4096 = 453 /\ MOD (1855488 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_1_0_0_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (2436890624 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (0) (0) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 2436890624 + 1024 * imm + 32 * n + d" { exists "2436890624 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 2436890624 + 1024 * imm + 32 * n + d" { assumption }
  have back "2436890624 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 2436890624 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1162 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 76152832 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2379776 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 581 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 145 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 290 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (76152832 + 32 * imml + 65536 * immh + n) 32 = 2379776 + imml + 2048 * immh /\ MOD (76152832 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (2379776 + imml + 2048 * immh) 4096 = 581 /\ MOD (2379776 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_1_0_1_0: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (2969567232 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (0) (1) (d) (n) (imm * (1 + 4095 * 0)))
proof
  intro
  obtain "?w. w = 2969567232 + 1024 * imm + 32 * n + d" { exists "2969567232 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 2969567232 + 1024 * imm + 32 * n + d" { assumption }
  have back "2969567232 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 2969567232 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1416 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 92798976 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2899968 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 708 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 177 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 44 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 354 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 822083584 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 822083584 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (92798976 + 32 * imml + 65536 * immh + n) 32 = 2899968 + imml + 2048 * immh /\ MOD (92798976 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (2899968 + imml + 2048 * immh) 4096 = 708 /\ MOD (2899968 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_1_0_1_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (2973761536 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (0) (1) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 2973761536 + 1024 * imm + 32 * n + d" { exists "2973761536 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 2973761536 + 1024 * imm + 32 * n + d" { assumption }
  have back "2973761536 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 2973761536 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1418 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 92930048 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2904064 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 709 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 177 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 44 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 354 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 826277888 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 826277888 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (92930048 + 32 * imml + 65536 * immh + n) 32 = 2904064 + imml + 2048 * immh /\ MOD (92930048 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (2904064 + imml + 2048 * immh) 4096 = 709 /\ MOD (2904064 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_1_1_0_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (3510632448 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (1) (0) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 3510632448 + 1024 * imm + 32 * n + d" { exists "3510632448 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 3510632448 + 1024 * imm + 32 * n + d" { assumption }
  have back "3510632448 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 3510632448 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1674 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 109707264 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3428352 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 837 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 209 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 52 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 418 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1363148800 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (109707264 + 32 * imml + 65536 * immh + n) 32 = 3428352 + imml + 2048 * immh /\ MOD (109707264 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (3428352 + imml + 2048 * immh) 4096 = 837 /\ MOD (3428352 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_1_1_1_0: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (4043309056 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (1) (1) (d) (n) (imm * (1 + 4095 * 0)))
proof
  intro
  obtain "?w. w = 4043309056 + 1024 * imm + 32 * n + d" { exists "4043309056 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 4043309056 + 1024 * imm + 32 * n + d" { assumption }
  have back "4043309056 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 4043309056 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1928 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 126353408 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3948544 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 964 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 241 /\ MOD (w) 16777216 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 16777216 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 482 /\ MOD (w) 8388608 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1895825408 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 822083584 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 285212672 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (126353408 + 32 * imml + 65536 * immh + n) 32 = 3948544 + imml + 2048 * immh /\ MOD (126353408 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (3948544 + imml + 2048 * immh) 4096 = 964 /\ MOD (3948544 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem deca_addi_1_1_1_1: !imm n d. imm < 4096 ==> n < 32 ==> d < 32 ==> decode (4047503360 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (1) (1) (d) (n) (imm * (1 + 4095 * 1)))
proof
  intro
  obtain "?w. w = 4047503360 + 1024 * imm + 32 * n + d" { exists "4047503360 + 1024 * imm + 32 * n + d"; simp }
  have we0 "w = 4047503360 + 1024 * imm + 32 * n + d" { assumption }
  have back "4047503360 + 1024 * imm + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?imml immh. imm = imml + 2048 * immh /\ imml < 2048 /\ immh < 2" { exists "MOD imm 2048" "DIV imm 2048"; have pk "0 < 2048" { arith }; note dm div_mod "imm" "2048"; cases dm; split { arith } { split { assumption } { arith } } }
  have simm "imm = imml + 2048 * immh" { assumption }
  have we "w = 4047503360 + 1024 * imml + 2097152 * immh + 32 * n + d" { rewrite [we0]; rewrite [simm]; arith }
  have rimm "imml + 2048 * immh = imm" { rewrite [simm]; arith }
  have v0 "DIV (w) 2097152 = 1930 + immh /\ MOD (w) 2097152 = 1024 * imml + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 126484480 + 32 * imml + 65536 * immh + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3952640 + imml + 2048 * immh /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 965 /\ MOD (w) 4194304 = 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 241 /\ MOD (w) 16777216 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 20971520 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 482 /\ MOD (w) 8388608 = 4194304 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1900019712 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 826277888 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 289406976 + 1024 * imml + 2097152 * immh + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (126484480 + 32 * imml + 65536 * immh + n) 32 = 3952640 + imml + 2048 * immh /\ MOD (126484480 + 32 * imml + 65536 * immh + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (3952640 + imml + 2048 * immh) 4096 = 965 /\ MOD (3952640 + imml + 2048 * immh) 4096 = imml + 2048 * immh" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 simm
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rimm]
qed

theorem encw_addi: !sf op s sh imm n d. sf < 2 ==> op < 2 ==> s < 2 ==> sh < 2 ==> imm < 4096 ==> n < 32 ==> d < 32 ==> (~(sf = 1 /\ s = 0 /\ sh = 0)) ==> decode (285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d) = Ext (AddI (sf) (op) (s) (d) (n) (imm * (1 + 4095 * sh)))
proof
  intro_as sf op s sh imm n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take q0
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith }
  have c_op "op = 0 \/ op = 1" { assumption | arith | cases q0 >> arith }
  have c_s "s = 0 \/ s = 1" { assumption | arith | cases q0 >> arith }
  have c_sh "sh = 0 \/ sh = 1" { assumption | arith | cases q0 >> arith }
  cases c_sf
  {
    cases c_op
    {
      cases c_s
      {
        cases c_sh
        {
          simp_hyp q0; have t "decode (285212672 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (0) (d) (n) (imm * (1 + 4095 * 0)))" { apply deca_addi_0_0_0_0 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 285212672 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; have t "decode (289406976 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (0) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_0_0_0_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 289406976 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; have t "decode (822083584 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (1) (d) (n) (imm * (1 + 4095 * 0)))" { apply deca_addi_0_0_1_0 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 822083584 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; have t "decode (826277888 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (0) (1) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_0_0_1_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 826277888 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_s
      {
        cases c_sh
        {
          simp_hyp q0; have t "decode (1358954496 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (0) (d) (n) (imm * (1 + 4095 * 0)))" { apply deca_addi_0_1_0_0 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 1358954496 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; have t "decode (1363148800 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (0) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_0_1_0_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 1363148800 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; have t "decode (1895825408 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (1) (d) (n) (imm * (1 + 4095 * 0)))" { apply deca_addi_0_1_1_0 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 1895825408 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; have t "decode (1900019712 + 1024 * imm + 32 * n + d) = Ext (AddI (0) (1) (1) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_0_1_1_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 1900019712 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
  }
  {
    cases c_op
    {
      cases c_s
      {
        cases c_sh
        {
          simp_hyp q0
        }
        {
          simp_hyp q0; have t "decode (2436890624 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (0) (0) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_1_0_0_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 2436890624 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; have t "decode (2969567232 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (0) (1) (d) (n) (imm * (1 + 4095 * 0)))" { apply deca_addi_1_0_1_0 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 2969567232 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; have t "decode (2973761536 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (0) (1) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_1_0_1_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 2973761536 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_s
      {
        cases c_sh
        {
          simp_hyp q0
        }
        {
          simp_hyp q0; have t "decode (3510632448 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (1) (0) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_1_1_0_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 3510632448 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_sh
        {
          simp_hyp q0; have t "decode (4043309056 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (1) (1) (d) (n) (imm * (1 + 4095 * 0)))" { apply deca_addi_1_1_1_0 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 4043309056 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; have t "decode (4047503360 + 1024 * imm + 32 * n + d) = Ext (AddI (1) (1) (1) (d) (n) (imm * (1 + 4095 * 1)))" { apply deca_addi_1_1_1_1 >> assumption | arith | simp }; have e "285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * sh + 1024 * imm + 32 * n + d = 4047503360 + 1024 * imm + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
  }
qed

theorem deca_logi_0_0_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (301989888 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (0) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 301989888 + 65536 * ir + 1024 * is + 32 * n + d" { exists "301989888 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 301989888 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "301989888 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 144 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 9437184 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 294912 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 72 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 18 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 36 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (294912 + 64 * irl + 2048 * irh + is) 64 = 4608 + irl + 32 * irh /\ MOD (294912 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (9437184 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 294912 + 64 * irl + 2048 * irh + is /\ MOD (9437184 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 4608 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (4608 + irl + 32 * irh) 64 = 72 /\ MOD (4608 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_0_1_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (838860800 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (1) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 838860800 + 65536 * ir + 1024 * is + 32 * n + d" { exists "838860800 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 838860800 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "838860800 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 838860800 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 400 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 26214400 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 819200 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 200 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 50 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 12 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 100 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 838860800 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (819200 + 64 * irl + 2048 * irh + is) 64 = 12800 + irl + 32 * irh /\ MOD (819200 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (26214400 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 819200 + 64 * irl + 2048 * irh + is /\ MOD (26214400 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 12800 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (12800 + irl + 32 * irh) 64 = 200 /\ MOD (12800 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_0_2_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (1375731712 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (2) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 1375731712 + 65536 * ir + 1024 * is + 32 * n + d" { exists "1375731712 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 1375731712 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "1375731712 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 1375731712 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 656 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 42991616 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1343488 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 328 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 82 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 20 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 164 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1375731712 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1343488 + 64 * irl + 2048 * irh + is) 64 = 20992 + irl + 32 * irh /\ MOD (1343488 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (42991616 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 1343488 + 64 * irl + 2048 * irh + is /\ MOD (42991616 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 20992 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (20992 + irl + 32 * irh) 64 = 328 /\ MOD (20992 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_0_3_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (1912602624 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (3) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 1912602624 + 65536 * ir + 1024 * is + 32 * n + d" { exists "1912602624 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 1912602624 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "1912602624 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 1912602624 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 912 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 59768832 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1867776 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 456 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 114 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 28 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 228 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1912602624 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1867776 + 64 * irl + 2048 * irh + is) 64 = 29184 + irl + 32 * irh /\ MOD (1867776 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (59768832 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 1867776 + 64 * irl + 2048 * irh + is /\ MOD (59768832 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 29184 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (29184 + irl + 32 * irh) 64 = 456 /\ MOD (29184 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_0_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (2449473536 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (0) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 2449473536 + 65536 * ir + 1024 * is + 32 * n + d" { exists "2449473536 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 2449473536 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "2449473536 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 2449473536 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1168 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 76546048 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2392064 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 584 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 146 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 292 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (2392064 + 64 * irl + 2048 * irh + is) 64 = 37376 + irl + 32 * irh /\ MOD (2392064 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (76546048 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 2392064 + 64 * irl + 2048 * irh + is /\ MOD (76546048 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 37376 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (37376 + irl + 32 * irh) 64 = 584 /\ MOD (37376 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_0_1: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> decode (2453667840 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (0) (d) (n) (1) (ir) (is))
proof
  intro
  obtain "?w. w = 2453667840 + 65536 * ir + 1024 * is + 32 * n + d" { exists "2453667840 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 2453667840 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "2453667840 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 2453667840 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1170 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 76677120 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2396160 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 585 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 146 /\ MOD (w) 16777216 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 37748736 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 292 /\ MOD (w) 8388608 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 306184192 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (2396160 + 64 * irl + 2048 * irh + is) 64 = 37440 + irl + 32 * irh /\ MOD (2396160 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 306184192 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (76677120 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 2396160 + 64 * irl + 2048 * irh + is /\ MOD (76677120 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 37440 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (37440 + irl + 32 * irh) 64 = 585 /\ MOD (37440 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_1_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (2986344448 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (1) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 2986344448 + 65536 * ir + 1024 * is + 32 * n + d" { exists "2986344448 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 2986344448 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "2986344448 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 2986344448 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1424 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 93323264 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2916352 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 712 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 178 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 44 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 356 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 838860800 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (2916352 + 64 * irl + 2048 * irh + is) 64 = 45568 + irl + 32 * irh /\ MOD (2916352 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (93323264 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 2916352 + 64 * irl + 2048 * irh + is /\ MOD (93323264 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 45568 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (45568 + irl + 32 * irh) 64 = 712 /\ MOD (45568 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_1_1: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> decode (2990538752 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (1) (d) (n) (1) (ir) (is))
proof
  intro
  obtain "?w. w = 2990538752 + 65536 * ir + 1024 * is + 32 * n + d" { exists "2990538752 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 2990538752 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "2990538752 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 2990538752 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1426 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 93454336 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2920448 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 713 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 178 /\ MOD (w) 16777216 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 44 /\ MOD (w) 67108864 = 37748736 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 356 /\ MOD (w) 8388608 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 843055104 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (2920448 + 64 * irl + 2048 * irh + is) 64 = 45632 + irl + 32 * irh /\ MOD (2920448 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 306184192 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (93454336 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 2920448 + 64 * irl + 2048 * irh + is /\ MOD (93454336 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 45632 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (45632 + irl + 32 * irh) 64 = 713 /\ MOD (45632 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_2_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (3523215360 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (2) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 3523215360 + 65536 * ir + 1024 * is + 32 * n + d" { exists "3523215360 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 3523215360 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "3523215360 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 3523215360 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1680 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110100480 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3440640 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 840 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 210 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 52 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 420 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1375731712 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (3440640 + 64 * irl + 2048 * irh + is) 64 = 53760 + irl + 32 * irh /\ MOD (3440640 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (110100480 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 3440640 + 64 * irl + 2048 * irh + is /\ MOD (110100480 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 53760 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (53760 + irl + 32 * irh) 64 = 840 /\ MOD (53760 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_2_1: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> decode (3527409664 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (2) (d) (n) (1) (ir) (is))
proof
  intro
  obtain "?w. w = 3527409664 + 65536 * ir + 1024 * is + 32 * n + d" { exists "3527409664 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 3527409664 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "3527409664 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 3527409664 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1682 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110231552 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3444736 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 841 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 210 /\ MOD (w) 16777216 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 52 /\ MOD (w) 67108864 = 37748736 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 420 /\ MOD (w) 8388608 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1379926016 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (3444736 + 64 * irl + 2048 * irh + is) 64 = 53824 + irl + 32 * irh /\ MOD (3444736 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 306184192 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (110231552 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 3444736 + 64 * irl + 2048 * irh + is /\ MOD (110231552 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 53824 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (53824 + irl + 32 * irh) 64 = 841 /\ MOD (53824 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_3_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> (~((is = 31 \/ (is = 47 \/ (is = 55 \/ (is = 59 \/ (is = 61 \/ is = 62))))))) ==> decode (4060086272 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (3) (d) (n) (0) (ir) (is))
proof
  intro
  obtain "?w. w = 4060086272 + 65536 * ir + 1024 * is + 32 * n + d" { exists "4060086272 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 4060086272 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "4060086272 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 4060086272 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1936 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 126877696 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3964928 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 968 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 242 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 33554432 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 484 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1912602624 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (3964928 + 64 * irl + 2048 * irh + is) 64 = 61952 + irl + 32 * irh /\ MOD (3964928 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 301989888 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (126877696 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 3964928 + 64 * irl + 2048 * irh + is /\ MOD (126877696 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 61952 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (61952 + irl + 32 * irh) 64 = 968 /\ MOD (61952 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_logi_1_3_1: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(is = 63)) ==> decode (4064280576 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (3) (d) (n) (1) (ir) (is))
proof
  intro
  obtain "?w. w = 4064280576 + 65536 * ir + 1024 * is + 32 * n + d" { exists "4064280576 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 4064280576 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "4064280576 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 4064280576 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1938 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 127008768 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3969024 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 969 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 242 /\ MOD (w) 16777216 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 60 /\ MOD (w) 67108864 = 37748736 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 484 /\ MOD (w) 8388608 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1916796928 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (3969024 + 64 * irl + 2048 * irh + is) 64 = 62016 + irl + 32 * irh /\ MOD (3969024 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 306184192 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (127008768 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 3969024 + 64 * irl + 2048 * irh + is /\ MOD (127008768 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 62016 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (62016 + irl + 32 * irh) 64 = 969 /\ MOD (62016 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n56]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem encw_logi: !sf opc nb ir is n d. sf < 2 ==> opc < 4 ==> nb < 2 ==> ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (sf = 1 \/ nb = 0) ==> (~(is = 63)) ==> (nb = 1 \/ ~(is = 31 \/ is = 47 \/ is = 55 \/ is = 59 \/ is = 61 \/ is = 62)) ==> decode (301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (sf) (opc) (d) (n) (nb) (ir) (is))
proof
  intro_as sf opc nb ir is n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take q0; take q1; take q2
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  have c_opc "opc = 0 \/ opc = 1 \/ opc = 2 \/ opc = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  have c_nb "nb = 0 \/ nb = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith }
  cases c_sf
  {
    cases c_opc
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (301989888 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (0) (d) (n) (0) (ir) (is))" { apply deca_logi_0_0_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 301989888 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (838860800 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (1) (d) (n) (0) (ir) (is))" { apply deca_logi_0_1_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 838860800 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (1375731712 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (2) (d) (n) (0) (ir) (is))" { apply deca_logi_0_2_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 1375731712 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (1912602624 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (0) (3) (d) (n) (0) (ir) (is))" { apply deca_logi_0_3_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 1912602624 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2
      }
    }
  }
  {
    cases c_opc
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2449473536 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (0) (d) (n) (0) (ir) (is))" { apply deca_logi_1_0_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 2449473536 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2453667840 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (0) (d) (n) (1) (ir) (is))" { apply deca_logi_1_0_1 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 2453667840 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2986344448 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (1) (d) (n) (0) (ir) (is))" { apply deca_logi_1_1_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 2986344448 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (2990538752 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (1) (d) (n) (1) (ir) (is))" { apply deca_logi_1_1_1 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 2990538752 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3523215360 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (2) (d) (n) (0) (ir) (is))" { apply deca_logi_1_2_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 3523215360 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (3527409664 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (2) (d) (n) (1) (ir) (is))" { apply deca_logi_1_2_1 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 3527409664 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_nb
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4060086272 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (3) (d) (n) (0) (ir) (is))" { apply deca_logi_1_3_0 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 4060086272 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; have t "decode (4064280576 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (1) (3) (d) (n) (1) (ir) (is))" { apply deca_logi_1_3_1 >> assumption | arith | simp }; have e "301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d = 4064280576 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
  }
qed

theorem deca_bfm_0_0_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (ir < 32 /\ is < 32) ==> decode (318767104 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (0) (0) (d) (n) (ir) (is))
proof
  intro
  obtain "?w. w = 318767104 + 65536 * ir + 1024 * is + 32 * n + d" { exists "318767104 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 318767104 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "318767104 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 318767104 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 152 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 9961472 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 311296 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 76 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 19 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 /\ MOD (w) 67108864 = 50331648 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 38 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 318767104 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 318767104 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 65536 = 4864 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (4864 + irl + 32 * irh) 64 = 76 /\ MOD (4864 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  have v11 "DIV (311296 + 64 * irl + 2048 * irh + is) 64 = 4864 + irl + 32 * irh /\ MOD (311296 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v12 "DIV (9961472 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 311296 + 64 * irl + 2048 * irh + is /\ MOD (9961472 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n57]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_bfm_0_1_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (ir < 32 /\ is < 32) ==> decode (855638016 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (0) (1) (d) (n) (ir) (is))
proof
  intro
  obtain "?w. w = 855638016 + 65536 * ir + 1024 * is + 32 * n + d" { exists "855638016 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 855638016 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "855638016 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 855638016 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 408 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 26738688 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 835584 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 204 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 51 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 12 /\ MOD (w) 67108864 = 50331648 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 102 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 318767104 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 855638016 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 65536 = 13056 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (13056 + irl + 32 * irh) 64 = 204 /\ MOD (13056 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  have v11 "DIV (835584 + 64 * irl + 2048 * irh + is) 64 = 13056 + irl + 32 * irh /\ MOD (835584 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v12 "DIV (26738688 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 835584 + 64 * irl + 2048 * irh + is /\ MOD (26738688 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n57]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_bfm_0_2_0: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (ir < 32 /\ is < 32) ==> decode (1392508928 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (0) (2) (d) (n) (ir) (is))
proof
  intro
  obtain "?w. w = 1392508928 + 65536 * ir + 1024 * is + 32 * n + d" { exists "1392508928 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 1392508928 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "1392508928 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 1392508928 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 664 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 43515904 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1359872 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 332 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 83 /\ MOD (w) 16777216 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 20 /\ MOD (w) 67108864 = 50331648 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 166 /\ MOD (w) 8388608 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 318767104 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1392508928 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 65536 = 21248 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (21248 + irl + 32 * irh) 64 = 332 /\ MOD (21248 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  have v11 "DIV (1359872 + 64 * irl + 2048 * irh + is) 64 = 21248 + irl + 32 * irh /\ MOD (1359872 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  have v12 "DIV (43515904 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 1359872 + 64 * irl + 2048 * irh + is /\ MOD (43515904 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  clear h7 we0 we back h8 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53, n57]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_bfm_1_0_1: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> decode (2470445056 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (1) (0) (d) (n) (ir) (is))
proof
  intro
  obtain "?w. w = 2470445056 + 65536 * ir + 1024 * is + 32 * n + d" { exists "2470445056 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 2470445056 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "2470445056 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 2470445056 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1178 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 77201408 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2412544 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 589 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 147 /\ MOD (w) 16777216 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 54525952 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 294 /\ MOD (w) 8388608 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 322961408 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 322961408 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (77201408 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 2412544 + 64 * irl + 2048 * irh + is /\ MOD (77201408 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 37696 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (37696 + irl + 32 * irh) 64 = 589 /\ MOD (37696 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  have v12 "DIV (2412544 + 64 * irl + 2048 * irh + is) 64 = 37696 + irl + 32 * irh /\ MOD (2412544 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  clear h5 we0 we back h6 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_bfm_1_1_1: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> decode (3007315968 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (1) (1) (d) (n) (ir) (is))
proof
  intro
  obtain "?w. w = 3007315968 + 65536 * ir + 1024 * is + 32 * n + d" { exists "3007315968 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 3007315968 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "3007315968 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 3007315968 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1434 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 93978624 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2936832 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 717 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 179 /\ MOD (w) 16777216 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 44 /\ MOD (w) 67108864 = 54525952 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 358 /\ MOD (w) 8388608 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 322961408 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 859832320 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (93978624 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 2936832 + 64 * irl + 2048 * irh + is /\ MOD (93978624 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 45888 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (45888 + irl + 32 * irh) 64 = 717 /\ MOD (45888 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  have v12 "DIV (2936832 + 64 * irl + 2048 * irh + is) 64 = 45888 + irl + 32 * irh /\ MOD (2936832 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  clear h5 we0 we back h6 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem deca_bfm_1_2_1: !ir is n d. ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(((64 * ir) + is) = 575)) ==> decode (3544186880 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (1) (2) (d) (n) (ir) (is))
proof
  intro
  obtain "?w. w = 3544186880 + 65536 * ir + 1024 * is + 32 * n + d" { exists "3544186880 + 65536 * ir + 1024 * is + 32 * n + d"; simp }
  have we0 "w = 3544186880 + 65536 * ir + 1024 * is + 32 * n + d" { assumption }
  have back "3544186880 + 65536 * ir + 1024 * is + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?irl irh. ir = irl + 32 * irh /\ irl < 32 /\ irh < 2" { exists "MOD ir 32" "DIV ir 32"; have pk "0 < 32" { arith }; note dm div_mod "ir" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have sir "ir = irl + 32 * irh" { assumption }
  have we "w = 3544186880 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { rewrite [we0]; rewrite [sir]; arith }
  have rir "irl + 32 * irh = ir" { rewrite [sir]; arith }
  have v0 "DIV (w) 2097152 = 1690 + irh /\ MOD (w) 2097152 = 65536 * irl + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110755840 + 2048 * irl + 65536 * irh + 32 * is + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3461120 + 64 * irl + 2048 * irh + is /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 845 /\ MOD (w) 4194304 = 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 211 /\ MOD (w) 16777216 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 52 /\ MOD (w) 67108864 = 54525952 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 422 /\ MOD (w) 8388608 = 4194304 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 322961408 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1396703232 + 65536 * irl + 2097152 * irh + 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (110755840 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = 3461120 + 64 * irl + 2048 * irh + is /\ MOD (110755840 + 2048 * irl + 65536 * irh + 32 * is + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 54080 + irl + 32 * irh /\ MOD (w) 65536 = 1024 * is + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (54080 + irl + 32 * irh) 64 = 845 /\ MOD (54080 + irl + 32 * irh) 64 = irl + 32 * irh" { apply div_is { arith } { arith } }
  have v12 "DIV (3461120 + 64 * irl + 2048 * irh + is) 64 = 54080 + irl + 32 * irh /\ MOD (3461120 + 64 * irl + 2048 * irh + is) 64 = is" { apply div_is { arith } { arith } }
  clear h6 we0 we back h7 sir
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
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n23, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rir]
qed

theorem encw_bfm: !sf opc nn ir is n d. sf < 2 ==> opc < 4 ==> nn < 2 ==> ir < 64 ==> is < 64 ==> n < 32 ==> d < 32 ==> (~(opc = 3)) ==> (nn = sf) ==> (sf = 1 \/ ir < 32 /\ is < 32) ==> (~(sf = 1 /\ opc = 2 /\ 64 * ir + is = 575)) ==> decode (318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * nn + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (sf) (opc) (d) (n) (ir) (is))
proof
  intro_as sf opc nn ir is n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take q0; take q1; take q2; take q3
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_opc "opc = 0 \/ opc = 1 \/ opc = 2 \/ opc = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_nn "nn = 0 \/ nn = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  cases c_sf
  {
    cases c_opc
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (318767104 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (0) (0) (d) (n) (ir) (is))" { apply deca_bfm_0_0_0 >> assumption | arith | simp }; have e "318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * nn + 65536 * ir + 1024 * is + 32 * n + d = 318767104 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (855638016 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (0) (1) (d) (n) (ir) (is))" { apply deca_bfm_0_1_0 >> assumption | arith | simp }; have e "318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * nn + 65536 * ir + 1024 * is + 32 * n + d = 855638016 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1392508928 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (0) (2) (d) (n) (ir) (is))" { apply deca_bfm_0_2_0 >> assumption | arith | simp }; have e "318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * nn + 65536 * ir + 1024 * is + 32 * n + d = 1392508928 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
  }
  {
    cases c_opc
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2470445056 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (1) (0) (d) (n) (ir) (is))" { apply deca_bfm_1_0_1 >> assumption | arith | simp }; have e "318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * nn + 65536 * ir + 1024 * is + 32 * n + d = 2470445056 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3007315968 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (1) (1) (d) (n) (ir) (is))" { apply deca_bfm_1_1_1 >> assumption | arith | simp }; have e "318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * nn + 65536 * ir + 1024 * is + 32 * n + d = 3007315968 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3544186880 + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (1) (2) (d) (n) (ir) (is))" { apply deca_bfm_1_2_1 >> assumption | arith | simp }; have e "318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * nn + 65536 * ir + 1024 * is + 32 * n + d = 3544186880 + 65536 * ir + 1024 * is + 32 * n + d" { arith }; rewrite [e, t]; simp
      }
    }
    {
      cases c_nn
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
      {
        simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
      }
    }
  }
qed

theorem deca_extr_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (327155712 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Extr (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 327155712 + 65536 * m + 1024 * a + 32 * n + d" { exists "327155712 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 327155712 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "327155712 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 327155712 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 156 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 10223616 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 319488 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 78 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 19 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 39 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 327155712 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 327155712 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (319488 + 64 * m + a) 64 = 4992 + m /\ MOD (319488 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v10 "DIV (10223616 + 2048 * m + 32 * a + n) 32 = 319488 + 64 * m + a /\ MOD (10223616 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 4992 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (4992 + m) 32 = 156 /\ MOD (4992 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n58]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_extr_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2478833664 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Extr (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2478833664 + 65536 * m + 1024 * a + 32 * n + d" { exists "2478833664 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2478833664 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2478833664 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2478833664 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1182 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 77463552 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2420736 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 591 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 147 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 /\ MOD (w) 67108864 = 62914560 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 295 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 331350016 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 331350016 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (77463552 + 2048 * m + 32 * a + n) 32 = 2420736 + 64 * m + a /\ MOD (77463552 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 37824 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (37824 + m) 32 = 1182 /\ MOD (37824 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2420736 + 64 * m + a) 64 = 37824 + m /\ MOD (2420736 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem encw_extr: !sf nn m a n d. sf < 2 ==> nn < 2 ==> m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (nn = sf) ==> (sf = 1 \/ a < 32) ==> decode (327155712 + 2147483648 * sf + 4194304 * nn + 65536 * m + 1024 * a + 32 * n + d) = Ext (Extr (sf) (d) (n) (m) (a))
proof
  intro_as sf nn m a n d; take r0; take r1; take r2; take r3; take r4; take r5; take q0; take q1
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_nn "nn = 0 \/ nn = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  cases c_sf
  {
    cases c_nn
    {
      simp_hyp q0; simp_hyp q1; have t "decode (327155712 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Extr (0) (d) (n) (m) (a))" { apply deca_extr_0_0 >> assumption | arith | simp }; have e "327155712 + 2147483648 * sf + 4194304 * nn + 65536 * m + 1024 * a + 32 * n + d = 327155712 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
    {
      simp_hyp q0; simp_hyp q1
    }
  }
  {
    cases c_nn
    {
      simp_hyp q0; simp_hyp q1
    }
    {
      simp_hyp q0; simp_hyp q1; have t "decode (2478833664 + 65536 * m + 1024 * a + 32 * n + d) = Ext (Extr (1) (d) (n) (m) (a))" { apply deca_extr_1_1 >> assumption | arith | simp }; have e "327155712 + 2147483648 * sf + 4194304 * nn + 65536 * m + 1024 * a + 32 * n + d = 2478833664 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
    }
  }
qed

theorem deca_pcrel_0: !lo hi d. lo < 4 ==> hi < 524288 ==> d < 32 ==> (~(lo = 0)) ==> decode (268435456 + 536870912 * lo + 32 * hi + d) = Ext (Pcrel (0) (d) ((if 0 = 0 then (if (4 * hi + lo) < 1048576 then (4 * hi + lo) else (4 * hi + lo) + 18446744073707454464) else (if 4 * hi + lo < 1048576 then (4 * hi + lo) * 4096 else (4 * hi + lo) * 4096 + 18446744065119617024))))
proof
  intro
  obtain "?w. w = 268435456 + 536870912 * lo + 32 * hi + d" { exists "268435456 + 536870912 * lo + 32 * hi + d"; simp }
  have we0 "w = 268435456 + 536870912 * lo + 32 * hi + d" { assumption }
  have back "268435456 + 536870912 * lo + 32 * hi + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?hil hih. hi = hil + 65536 * hih /\ hil < 65536 /\ hih < 8" { exists "MOD hi 65536" "DIV hi 65536"; have pk "0 < 65536" { arith }; note dm div_mod "hi" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have shi "hi = hil + 65536 * hih" { assumption }
  obtain "?hill hilh. hil = hill + 32 * hilh /\ hill < 32 /\ hilh < 2048" { exists "MOD hil 32" "DIV hil 32"; have pk "0 < 32" { arith }; note dm div_mod "hil" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have shil "hil = hill + 32 * hilh" { assumption }
  obtain "?hihl hihh. hih = hihl + 2 * hihh /\ hihl < 2 /\ hihh < 4" { exists "MOD hih 2" "DIV hih 2"; have pk "0 < 2" { arith }; note dm div_mod "hih" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have shih "hih = hihl + 2 * hihh" { assumption }
  obtain "?hihhl hihhh. hihh = hihhl + 2 * hihhh /\ hihhl < 2 /\ hihhh < 2" { exists "MOD hihh 2" "DIV hihh 2"; have pk "0 < 2" { arith }; note dm div_mod "hihh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have shihh "hihh = hihhl + 2 * hihhh" { assumption }
  have we "w = 268435456 + 536870912 * lo + 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { rewrite [we0]; rewrite [shi]; rewrite [shil]; rewrite [shih]; rewrite [shihh]; arith }
  have rhi "hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh = hi" { rewrite [shi]; rewrite [shil]; rewrite [shih]; rewrite [shihh]; arith }
  have v0 "DIV (w) 2097152 = 128 + 256 * lo + hihl + 2 * hihhl + 4 * hihhh /\ MOD (w) 2097152 = 32 * hill + 1024 * hilh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 8388608 + 16777216 * lo + hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 262144 + 524288 * lo + hilh + 2048 * hihl + 4096 * hihhl + 8192 * hihhh /\ MOD (w) 1024 = 32 * hill + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 64 + 128 * lo + hihhl + 2 * hihhh /\ MOD (w) 4194304 = 32 * hill + 1024 * hilh + 2097152 * hihl + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 16 + 32 * lo /\ MOD (w) 16777216 = 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 4 + 8 * lo /\ MOD (w) 67108864 = 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 32 + 64 * lo + hihhh /\ MOD (w) 8388608 = 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + d" { apply div_is { arith } { arith } }
  have v7 "DIV (32 + 64 * lo + hihhh) 64 = lo /\ MOD (32 + 64 * lo + hihhh) 64 = 32 + hihhh" { apply div_is { arith } { arith } }
  have v8 "DIV (16 + 32 * lo) 32 = lo /\ MOD (16 + 32 * lo) 32 = 16" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 268435456 + 536870912 * lo + 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v10 "DIV (8388608 + 16777216 * lo + hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh) 524288 = 16 + 32 * lo /\ MOD (8388608 + 16777216 * lo + hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh) 524288 = hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 536870912 = lo /\ MOD (w) 536870912 = 268435456 + 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v12 "DIV (lo) 4 = 0 /\ MOD (lo) 4 = lo" { apply div_is { arith } { arith } }
  clear h5 we0 we back h6 h9 h12 h15 shi shil shih shihh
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
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rhi]
qed

theorem deca_pcrel_1: !lo hi d. lo < 4 ==> hi < 524288 ==> d < 32 ==> decode (2415919104 + 536870912 * lo + 32 * hi + d) = Ext (Pcrel (1) (d) ((if 1 = 0 then (if (4 * hi + lo) < 1048576 then (4 * hi + lo) else (4 * hi + lo) + 18446744073707454464) else (if 4 * hi + lo < 1048576 then (4 * hi + lo) * 4096 else (4 * hi + lo) * 4096 + 18446744065119617024))))
proof
  intro
  obtain "?w. w = 2415919104 + 536870912 * lo + 32 * hi + d" { exists "2415919104 + 536870912 * lo + 32 * hi + d"; simp }
  have we0 "w = 2415919104 + 536870912 * lo + 32 * hi + d" { assumption }
  have back "2415919104 + 536870912 * lo + 32 * hi + d = w" { rewrite [we0] }
  rewrite [back]
  obtain "?hil hih. hi = hil + 65536 * hih /\ hil < 65536 /\ hih < 8" { exists "MOD hi 65536" "DIV hi 65536"; have pk "0 < 65536" { arith }; note dm div_mod "hi" "65536"; cases dm; split { arith } { split { assumption } { arith } } }
  have shi "hi = hil + 65536 * hih" { assumption }
  obtain "?hill hilh. hil = hill + 32 * hilh /\ hill < 32 /\ hilh < 2048" { exists "MOD hil 32" "DIV hil 32"; have pk "0 < 32" { arith }; note dm div_mod "hil" "32"; cases dm; split { arith } { split { assumption } { arith } } }
  have shil "hil = hill + 32 * hilh" { assumption }
  obtain "?hihl hihh. hih = hihl + 2 * hihh /\ hihl < 2 /\ hihh < 4" { exists "MOD hih 2" "DIV hih 2"; have pk "0 < 2" { arith }; note dm div_mod "hih" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have shih "hih = hihl + 2 * hihh" { assumption }
  obtain "?hihhl hihhh. hihh = hihhl + 2 * hihhh /\ hihhl < 2 /\ hihhh < 2" { exists "MOD hihh 2" "DIV hihh 2"; have pk "0 < 2" { arith }; note dm div_mod "hihh" "2"; cases dm; split { arith } { split { assumption } { arith } } }
  have shihh "hihh = hihhl + 2 * hihhh" { assumption }
  have we "w = 2415919104 + 536870912 * lo + 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { rewrite [we0]; rewrite [shi]; rewrite [shil]; rewrite [shih]; rewrite [shihh]; arith }
  have rhi "hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh = hi" { rewrite [shi]; rewrite [shil]; rewrite [shih]; rewrite [shihh]; arith }
  have v0 "DIV (w) 2097152 = 1152 + 256 * lo + hihl + 2 * hihhl + 4 * hihhh /\ MOD (w) 2097152 = 32 * hill + 1024 * hilh + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 75497472 + 16777216 * lo + hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2359296 + 524288 * lo + hilh + 2048 * hihl + 4096 * hihhl + 8192 * hihhh /\ MOD (w) 1024 = 32 * hill + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 576 + 128 * lo + hihhl + 2 * hihhh /\ MOD (w) 4194304 = 32 * hill + 1024 * hilh + 2097152 * hihl + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 144 + 32 * lo /\ MOD (w) 16777216 = 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 36 + 8 * lo /\ MOD (w) 67108864 = 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 288 + 64 * lo + hihhh /\ MOD (w) 8388608 = 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + d" { apply div_is { arith } { arith } }
  have v7 "DIV (288 + 64 * lo + hihhh) 64 = 4 + lo /\ MOD (288 + 64 * lo + hihhh) 64 = 32 + hihhh" { apply div_is { arith } { arith } }
  have v8 "DIV (144 + 32 * lo) 32 = 4 + lo /\ MOD (144 + 32 * lo) 32 = 16" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 268435456 + 536870912 * lo + 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v10 "DIV (75497472 + 16777216 * lo + hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh) 524288 = 144 + 32 * lo /\ MOD (75497472 + 16777216 * lo + hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh) 524288 = hill + 32 * hilh + 65536 * hihl + 131072 * hihhl + 262144 * hihhh" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 536870912 = 4 + lo /\ MOD (w) 536870912 = 268435456 + 32 * hill + 1024 * hilh + 2097152 * hihl + 4194304 * hihhl + 8388608 * hihhh + d" { apply div_is { arith } { arith } }
  have v12 "DIV (4 + lo) 4 = 1 /\ MOD (4 + lo) 4 = lo" { apply div_is { arith } { arith } }
  clear h4 we0 we back h5 h8 h11 h14 shi shil shih shihh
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
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n53 "w = 3596551104 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n54 "MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n55 "MOD (DIV w 8388608) 64 = 34 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n56 "MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n57 "MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n58 "MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, rhi]
qed

theorem encw_pcrel: !op lo hi d. op < 2 ==> lo < 4 ==> hi < 524288 ==> d < 32 ==> (~(op = 0 /\ lo = 0)) ==> decode (268435456 + 2147483648 * op + 536870912 * lo + 32 * hi + d) = Ext (Pcrel (op) (d) ((if op = 0 then (if (4 * hi + lo) < 1048576 then (4 * hi + lo) else (4 * hi + lo) + 18446744073707454464) else (if 4 * hi + lo < 1048576 then (4 * hi + lo) * 4096 else (4 * hi + lo) * 4096 + 18446744065119617024))))
proof
  intro_as op lo hi d; take r0; take r1; take r2; take r3; take q0
  have c_op "op = 0 \/ op = 1" { assumption | arith | cases q0 >> arith }
  cases c_op
  {
    simp_hyp q0; have t "decode (268435456 + 536870912 * lo + 32 * hi + d) = Ext (Pcrel (0) (d) ((if 0 = 0 then (if (4 * hi + lo) < 1048576 then (4 * hi + lo) else (4 * hi + lo) + 18446744073707454464) else (if 4 * hi + lo < 1048576 then (4 * hi + lo) * 4096 else (4 * hi + lo) * 4096 + 18446744065119617024))))" { apply deca_pcrel_0 >> assumption | arith | simp }; have e "268435456 + 2147483648 * op + 536870912 * lo + 32 * hi + d = 268435456 + 536870912 * lo + 32 * hi + d" { arith }; rewrite [e, t]; simp
  }
  {
    simp_hyp q0; have t "decode (2415919104 + 536870912 * lo + 32 * hi + d) = Ext (Pcrel (1) (d) ((if 1 = 0 then (if (4 * hi + lo) < 1048576 then (4 * hi + lo) else (4 * hi + lo) + 18446744073707454464) else (if 4 * hi + lo < 1048576 then (4 * hi + lo) * 4096 else (4 * hi + lo) * 4096 + 18446744065119617024))))" { apply deca_pcrel_1 >> assumption | arith | simp }; have e "268435456 + 2147483648 * op + 536870912 * lo + 32 * hi + d = 2415919104 + 536870912 * lo + 32 * hi + d" { arith }; rewrite [e, t]; simp
  }
qed

theorem deca_logr_0_0_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (167772160 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { exists "167772160 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "167772160 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 80 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5242880 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 163840 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 40 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 20 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (163840 + 64 * m + a) 64 = 2560 + m /\ MOD (163840 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5242880 + 2048 * m + 32 * a + n) 32 = 163840 + 64 * m + a /\ MOD (5242880 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2560 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2560 + m) 32 = 80 /\ MOD (2560 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_0_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (169869312 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { exists "169869312 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "169869312 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 81 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5308416 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 165888 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 40 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 20 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (165888 + 64 * m + a) 64 = 2592 + m /\ MOD (165888 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5308416 + 2048 * m + 32 * a + n) 32 = 165888 + 64 * m + a /\ MOD (5308416 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2592 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2592 + m) 32 = 81 /\ MOD (2592 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_0_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (171966464 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { exists "171966464 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "171966464 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 82 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5373952 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 167936 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 41 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 20 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (167936 + 64 * m + a) 64 = 2624 + m /\ MOD (167936 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5373952 + 2048 * m + 32 * a + n) 32 = 167936 + 64 * m + a /\ MOD (5373952 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2624 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2624 + m) 32 = 82 /\ MOD (2624 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_0_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (174063616 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { exists "174063616 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "174063616 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 83 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5439488 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 169984 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 41 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 20 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (169984 + 64 * m + a) 64 = 2656 + m /\ MOD (169984 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5439488 + 2048 * m + 32 * a + n) 32 = 169984 + 64 * m + a /\ MOD (5439488 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2656 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2656 + m) 32 = 83 /\ MOD (2656 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_0_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (176160768 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { exists "176160768 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "176160768 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 84 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5505024 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 172032 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 42 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 21 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (172032 + 64 * m + a) 64 = 2688 + m /\ MOD (172032 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5505024 + 2048 * m + 32 * a + n) 32 = 172032 + 64 * m + a /\ MOD (5505024 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2688 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2688 + m) 32 = 84 /\ MOD (2688 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_0_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (178257920 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { exists "178257920 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "178257920 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 85 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5570560 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 174080 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 42 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 21 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (174080 + 64 * m + a) 64 = 2720 + m /\ MOD (174080 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5570560 + 2048 * m + 32 * a + n) 32 = 174080 + 64 * m + a /\ MOD (5570560 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2720 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2720 + m) 32 = 85 /\ MOD (2720 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_0_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (180355072 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { exists "180355072 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "180355072 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 86 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5636096 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 176128 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 43 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 21 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (176128 + 64 * m + a) 64 = 2752 + m /\ MOD (176128 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5636096 + 2048 * m + 32 * a + n) 32 = 176128 + 64 * m + a /\ MOD (5636096 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2752 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2752 + m) 32 = 86 /\ MOD (2752 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_0_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (182452224 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { exists "182452224 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "182452224 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 87 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5701632 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 178176 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 43 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 10 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 21 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (178176 + 64 * m + a) 64 = 2784 + m /\ MOD (178176 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (5701632 + 2048 * m + 32 * a + n) 32 = 178176 + 64 * m + a /\ MOD (5701632 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 2784 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (2784 + m) 32 = 87 /\ MOD (2784 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (704643072 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 704643072 + 65536 * m + 1024 * a + 32 * n + d" { exists "704643072 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 704643072 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "704643072 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 704643072 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 336 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22020096 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 688128 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 168 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 84 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 704643072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (688128 + 64 * m + a) 64 = 10752 + m /\ MOD (688128 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22020096 + 2048 * m + 32 * a + n) 32 = 688128 + 64 * m + a /\ MOD (22020096 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10752 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10752 + m) 32 = 336 /\ MOD (10752 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (706740224 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 706740224 + 65536 * m + 1024 * a + 32 * n + d" { exists "706740224 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 706740224 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "706740224 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 706740224 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 337 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22085632 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 690176 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 168 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 84 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 706740224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (690176 + 64 * m + a) 64 = 10784 + m /\ MOD (690176 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22085632 + 2048 * m + 32 * a + n) 32 = 690176 + 64 * m + a /\ MOD (22085632 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10784 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10784 + m) 32 = 337 /\ MOD (10784 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (708837376 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 708837376 + 65536 * m + 1024 * a + 32 * n + d" { exists "708837376 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 708837376 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "708837376 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 708837376 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 338 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22151168 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 692224 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 169 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 84 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 708837376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (692224 + 64 * m + a) 64 = 10816 + m /\ MOD (692224 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22151168 + 2048 * m + 32 * a + n) 32 = 692224 + 64 * m + a /\ MOD (22151168 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10816 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10816 + m) 32 = 338 /\ MOD (10816 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (710934528 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 710934528 + 65536 * m + 1024 * a + 32 * n + d" { exists "710934528 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 710934528 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "710934528 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 710934528 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 339 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22216704 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 694272 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 169 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 84 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 710934528 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (694272 + 64 * m + a) 64 = 10848 + m /\ MOD (694272 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22216704 + 2048 * m + 32 * a + n) 32 = 694272 + 64 * m + a /\ MOD (22216704 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10848 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10848 + m) 32 = 339 /\ MOD (10848 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (713031680 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 713031680 + 65536 * m + 1024 * a + 32 * n + d" { exists "713031680 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 713031680 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "713031680 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 713031680 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 340 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22282240 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 696320 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 170 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 85 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 713031680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (696320 + 64 * m + a) 64 = 10880 + m /\ MOD (696320 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22282240 + 2048 * m + 32 * a + n) 32 = 696320 + 64 * m + a /\ MOD (22282240 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10880 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10880 + m) 32 = 340 /\ MOD (10880 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (715128832 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 715128832 + 65536 * m + 1024 * a + 32 * n + d" { exists "715128832 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 715128832 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "715128832 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 715128832 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 341 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22347776 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 698368 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 170 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 85 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 715128832 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (698368 + 64 * m + a) 64 = 10912 + m /\ MOD (698368 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22347776 + 2048 * m + 32 * a + n) 32 = 698368 + 64 * m + a /\ MOD (22347776 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10912 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10912 + m) 32 = 341 /\ MOD (10912 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (717225984 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 717225984 + 65536 * m + 1024 * a + 32 * n + d" { exists "717225984 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 717225984 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "717225984 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 717225984 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 342 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22413312 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 700416 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 171 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 85 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 717225984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (700416 + 64 * m + a) 64 = 10944 + m /\ MOD (700416 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22413312 + 2048 * m + 32 * a + n) 32 = 700416 + 64 * m + a /\ MOD (22413312 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10944 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10944 + m) 32 = 342 /\ MOD (10944 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_1_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (719323136 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 719323136 + 65536 * m + 1024 * a + 32 * n + d" { exists "719323136 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 719323136 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "719323136 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 719323136 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 343 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22478848 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 702464 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 171 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 42 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 85 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 719323136 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (702464 + 64 * m + a) 64 = 10976 + m /\ MOD (702464 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (22478848 + 2048 * m + 32 * a + n) 32 = 702464 + 64 * m + a /\ MOD (22478848 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 10976 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (10976 + m) 32 = 343 /\ MOD (10976 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1241513984 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1241513984 + 65536 * m + 1024 * a + 32 * n + d" { exists "1241513984 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1241513984 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1241513984 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1241513984 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 592 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 38797312 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1212416 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 296 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 148 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1241513984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1212416 + 64 * m + a) 64 = 18944 + m /\ MOD (1212416 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (38797312 + 2048 * m + 32 * a + n) 32 = 1212416 + 64 * m + a /\ MOD (38797312 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 18944 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (18944 + m) 32 = 592 /\ MOD (18944 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1243611136 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1243611136 + 65536 * m + 1024 * a + 32 * n + d" { exists "1243611136 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1243611136 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1243611136 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1243611136 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 593 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 38862848 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1214464 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 296 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 148 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1243611136 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1214464 + 64 * m + a) 64 = 18976 + m /\ MOD (1214464 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (38862848 + 2048 * m + 32 * a + n) 32 = 1214464 + 64 * m + a /\ MOD (38862848 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 18976 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (18976 + m) 32 = 593 /\ MOD (18976 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1245708288 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1245708288 + 65536 * m + 1024 * a + 32 * n + d" { exists "1245708288 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1245708288 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1245708288 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1245708288 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 594 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 38928384 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1216512 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 297 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 148 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1245708288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1216512 + 64 * m + a) 64 = 19008 + m /\ MOD (1216512 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (38928384 + 2048 * m + 32 * a + n) 32 = 1216512 + 64 * m + a /\ MOD (38928384 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 19008 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (19008 + m) 32 = 594 /\ MOD (19008 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1247805440 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1247805440 + 65536 * m + 1024 * a + 32 * n + d" { exists "1247805440 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1247805440 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1247805440 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1247805440 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 595 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 38993920 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1218560 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 297 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 148 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1247805440 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1218560 + 64 * m + a) 64 = 19040 + m /\ MOD (1218560 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (38993920 + 2048 * m + 32 * a + n) 32 = 1218560 + 64 * m + a /\ MOD (38993920 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 19040 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (19040 + m) 32 = 595 /\ MOD (19040 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1249902592 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1249902592 + 65536 * m + 1024 * a + 32 * n + d" { exists "1249902592 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1249902592 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1249902592 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1249902592 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 596 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39059456 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1220608 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 298 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 149 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1249902592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1220608 + 64 * m + a) 64 = 19072 + m /\ MOD (1220608 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (39059456 + 2048 * m + 32 * a + n) 32 = 1220608 + 64 * m + a /\ MOD (39059456 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 19072 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (19072 + m) 32 = 596 /\ MOD (19072 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1251999744 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1251999744 + 65536 * m + 1024 * a + 32 * n + d" { exists "1251999744 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1251999744 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1251999744 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1251999744 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 597 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39124992 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1222656 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 298 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 149 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1251999744 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1222656 + 64 * m + a) 64 = 19104 + m /\ MOD (1222656 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (39124992 + 2048 * m + 32 * a + n) 32 = 1222656 + 64 * m + a /\ MOD (39124992 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 19104 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (19104 + m) 32 = 597 /\ MOD (19104 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1254096896 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1254096896 + 65536 * m + 1024 * a + 32 * n + d" { exists "1254096896 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1254096896 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1254096896 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1254096896 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 598 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39190528 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1224704 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 299 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 149 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1254096896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1224704 + 64 * m + a) 64 = 19136 + m /\ MOD (1224704 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (39190528 + 2048 * m + 32 * a + n) 32 = 1224704 + 64 * m + a /\ MOD (39190528 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 19136 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (19136 + m) 32 = 598 /\ MOD (19136 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_2_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1256194048 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1256194048 + 65536 * m + 1024 * a + 32 * n + d" { exists "1256194048 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1256194048 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1256194048 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1256194048 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 599 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39256064 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1226752 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 299 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 74 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 149 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1256194048 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1226752 + 64 * m + a) 64 = 19168 + m /\ MOD (1226752 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (39256064 + 2048 * m + 32 * a + n) 32 = 1226752 + 64 * m + a /\ MOD (39256064 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 19168 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (19168 + m) 32 = 599 /\ MOD (19168 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1778384896 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1778384896 + 65536 * m + 1024 * a + 32 * n + d" { exists "1778384896 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1778384896 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1778384896 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1778384896 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 848 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55574528 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1736704 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 424 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 212 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1778384896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1736704 + 64 * m + a) 64 = 27136 + m /\ MOD (1736704 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (55574528 + 2048 * m + 32 * a + n) 32 = 1736704 + 64 * m + a /\ MOD (55574528 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27136 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27136 + m) 32 = 848 /\ MOD (27136 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1780482048 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1780482048 + 65536 * m + 1024 * a + 32 * n + d" { exists "1780482048 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1780482048 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1780482048 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1780482048 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 849 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55640064 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1738752 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 424 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 212 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1780482048 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1738752 + 64 * m + a) 64 = 27168 + m /\ MOD (1738752 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (55640064 + 2048 * m + 32 * a + n) 32 = 1738752 + 64 * m + a /\ MOD (55640064 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27168 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27168 + m) 32 = 849 /\ MOD (27168 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1782579200 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1782579200 + 65536 * m + 1024 * a + 32 * n + d" { exists "1782579200 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1782579200 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1782579200 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1782579200 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 850 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55705600 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1740800 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 425 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 212 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1782579200 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1740800 + 64 * m + a) 64 = 27200 + m /\ MOD (1740800 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (55705600 + 2048 * m + 32 * a + n) 32 = 1740800 + 64 * m + a /\ MOD (55705600 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27200 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27200 + m) 32 = 850 /\ MOD (27200 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1784676352 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1784676352 + 65536 * m + 1024 * a + 32 * n + d" { exists "1784676352 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1784676352 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1784676352 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1784676352 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 851 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55771136 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1742848 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 425 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 212 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1784676352 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1742848 + 64 * m + a) 64 = 27232 + m /\ MOD (1742848 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (55771136 + 2048 * m + 32 * a + n) 32 = 1742848 + 64 * m + a /\ MOD (55771136 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27232 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27232 + m) 32 = 851 /\ MOD (27232 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1786773504 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1786773504 + 65536 * m + 1024 * a + 32 * n + d" { exists "1786773504 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1786773504 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1786773504 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1786773504 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 852 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55836672 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1744896 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 426 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 213 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1786773504 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1744896 + 64 * m + a) 64 = 27264 + m /\ MOD (1744896 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (55836672 + 2048 * m + 32 * a + n) 32 = 1744896 + 64 * m + a /\ MOD (55836672 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27264 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27264 + m) 32 = 852 /\ MOD (27264 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1788870656 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1788870656 + 65536 * m + 1024 * a + 32 * n + d" { exists "1788870656 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1788870656 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1788870656 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1788870656 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 853 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55902208 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1746944 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 426 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 213 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1788870656 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1746944 + 64 * m + a) 64 = 27296 + m /\ MOD (1746944 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (55902208 + 2048 * m + 32 * a + n) 32 = 1746944 + 64 * m + a /\ MOD (55902208 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27296 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27296 + m) 32 = 853 /\ MOD (27296 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1790967808 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1790967808 + 65536 * m + 1024 * a + 32 * n + d" { exists "1790967808 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1790967808 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1790967808 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1790967808 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 854 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 55967744 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1748992 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 427 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 213 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1790967808 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1748992 + 64 * m + a) 64 = 27328 + m /\ MOD (1748992 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (55967744 + 2048 * m + 32 * a + n) 32 = 1748992 + 64 * m + a /\ MOD (55967744 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27328 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27328 + m) 32 = 854 /\ MOD (27328 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_0_3_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1793064960 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1793064960 + 65536 * m + 1024 * a + 32 * n + d" { exists "1793064960 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1793064960 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1793064960 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1793064960 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 855 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 56033280 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1751040 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 427 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 106 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 213 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1793064960 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1751040 + 64 * m + a) 64 = 27360 + m /\ MOD (1751040 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (56033280 + 2048 * m + 32 * a + n) 32 = 1751040 + 64 * m + a /\ MOD (56033280 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 27360 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (27360 + m) 32 = 855 /\ MOD (27360 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n60 "MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n60]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (~(a = 0)) ==> decode (2315255808 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2315255808 + 65536 * m + 1024 * a + 32 * n + d" { exists "2315255808 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2315255808 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2315255808 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2315255808 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1104 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2260992 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2260992 + 64 * m + a) 64 = 35328 + m /\ MOD (2260992 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 72351744 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 552 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 276 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (72351744 + 2048 * m + 32 * a + n) 32 = 2260992 + 64 * m + a /\ MOD (72351744 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 35328 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (35328 + m) 32 = 1104 /\ MOD (35328 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  rewrite [decode_def]
  rewrite [n3, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2317352960 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2317352960 + 65536 * m + 1024 * a + 32 * n + d" { exists "2317352960 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2317352960 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2317352960 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2317352960 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1105 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72417280 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2263040 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 552 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 276 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (72417280 + 2048 * m + 32 * a + n) 32 = 2263040 + 64 * m + a /\ MOD (72417280 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 35360 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (35360 + m) 32 = 1105 /\ MOD (35360 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2263040 + 64 * m + a) 64 = 35360 + m /\ MOD (2263040 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2319450112 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2319450112 + 65536 * m + 1024 * a + 32 * n + d" { exists "2319450112 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2319450112 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2319450112 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2319450112 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1106 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72482816 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2265088 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 553 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 276 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (72482816 + 2048 * m + 32 * a + n) 32 = 2265088 + 64 * m + a /\ MOD (72482816 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 35392 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (35392 + m) 32 = 1106 /\ MOD (35392 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2265088 + 64 * m + a) 64 = 35392 + m /\ MOD (2265088 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2321547264 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2321547264 + 65536 * m + 1024 * a + 32 * n + d" { exists "2321547264 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2321547264 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2321547264 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2321547264 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1107 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72548352 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2267136 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 553 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 276 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (72548352 + 2048 * m + 32 * a + n) 32 = 2267136 + 64 * m + a /\ MOD (72548352 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 35424 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (35424 + m) 32 = 1107 /\ MOD (35424 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2267136 + 64 * m + a) 64 = 35424 + m /\ MOD (2267136 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2323644416 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2323644416 + 65536 * m + 1024 * a + 32 * n + d" { exists "2323644416 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2323644416 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2323644416 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2323644416 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1108 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72613888 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2269184 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 554 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 277 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (72613888 + 2048 * m + 32 * a + n) 32 = 2269184 + 64 * m + a /\ MOD (72613888 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 35456 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (35456 + m) 32 = 1108 /\ MOD (35456 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2269184 + 64 * m + a) 64 = 35456 + m /\ MOD (2269184 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2325741568 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2325741568 + 65536 * m + 1024 * a + 32 * n + d" { exists "2325741568 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2325741568 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2325741568 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2325741568 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1109 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72679424 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2271232 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 554 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 277 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (72679424 + 2048 * m + 32 * a + n) 32 = 2271232 + 64 * m + a /\ MOD (72679424 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 35488 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (35488 + m) 32 = 1109 /\ MOD (35488 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2271232 + 64 * m + a) 64 = 35488 + m /\ MOD (2271232 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2327838720 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2327838720 + 65536 * m + 1024 * a + 32 * n + d" { exists "2327838720 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2327838720 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2327838720 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2327838720 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1110 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72744960 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2273280 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 555 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 277 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (72744960 + 2048 * m + 32 * a + n) 32 = 2273280 + 64 * m + a /\ MOD (72744960 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 35520 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (35520 + m) 32 = 1110 /\ MOD (35520 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2273280 + 64 * m + a) 64 = 35520 + m /\ MOD (2273280 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_0_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2329935872 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2329935872 + 65536 * m + 1024 * a + 32 * n + d" { exists "2329935872 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2329935872 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2329935872 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2329935872 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1111 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 72810496 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2275328 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 555 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 138 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 277 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (72810496 + 2048 * m + 32 * a + n) 32 = 2275328 + 64 * m + a /\ MOD (72810496 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 35552 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (35552 + m) 32 = 1111 /\ MOD (35552 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2275328 + 64 * m + a) 64 = 35552 + m /\ MOD (2275328 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_1_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (~(a = 0)) ==> decode (2852126720 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2852126720 + 65536 * m + 1024 * a + 32 * n + d" { exists "2852126720 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2852126720 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2852126720 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2852126720 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1360 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89128960 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (89128960 + 2048 * m + 32 * a + n) 2048 = 43520 + m /\ MOD (89128960 + 2048 * m + 32 * a + n) 2048 = 32 * a + n" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 1024 = 2785280 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (2785280 + 64 * m + a) 64 = 43520 + m /\ MOD (2785280 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 4194304 = 680 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 8388608 = 340 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 704643072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (89128960 + 2048 * m + 32 * a + n) 32 = 2785280 + 64 * m + a /\ MOD (89128960 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 43520 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (43520 + m) 32 = 1360 /\ MOD (43520 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  rewrite [n1, n4, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_logr_1_1_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2854223872 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2854223872 + 65536 * m + 1024 * a + 32 * n + d" { exists "2854223872 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2854223872 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2854223872 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2854223872 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1361 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89194496 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2787328 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 680 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 340 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 706740224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (89194496 + 2048 * m + 32 * a + n) 32 = 2787328 + 64 * m + a /\ MOD (89194496 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 43552 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (43552 + m) 32 = 1361 /\ MOD (43552 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2787328 + 64 * m + a) 64 = 43552 + m /\ MOD (2787328 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_1_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2856321024 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2856321024 + 65536 * m + 1024 * a + 32 * n + d" { exists "2856321024 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2856321024 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2856321024 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2856321024 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1362 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89260032 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2789376 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 681 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 340 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 708837376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (89260032 + 2048 * m + 32 * a + n) 32 = 2789376 + 64 * m + a /\ MOD (89260032 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 43584 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (43584 + m) 32 = 1362 /\ MOD (43584 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2789376 + 64 * m + a) 64 = 43584 + m /\ MOD (2789376 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_1_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2858418176 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2858418176 + 65536 * m + 1024 * a + 32 * n + d" { exists "2858418176 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2858418176 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2858418176 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2858418176 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1363 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89325568 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2791424 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 681 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 340 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 710934528 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (89325568 + 2048 * m + 32 * a + n) 32 = 2791424 + 64 * m + a /\ MOD (89325568 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 43616 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (43616 + m) 32 = 1363 /\ MOD (43616 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2791424 + 64 * m + a) 64 = 43616 + m /\ MOD (2791424 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_1_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2860515328 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2860515328 + 65536 * m + 1024 * a + 32 * n + d" { exists "2860515328 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2860515328 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2860515328 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2860515328 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1364 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89391104 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2793472 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 682 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 341 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 713031680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (89391104 + 2048 * m + 32 * a + n) 32 = 2793472 + 64 * m + a /\ MOD (89391104 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 43648 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (43648 + m) 32 = 1364 /\ MOD (43648 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2793472 + 64 * m + a) 64 = 43648 + m /\ MOD (2793472 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_1_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2862612480 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2862612480 + 65536 * m + 1024 * a + 32 * n + d" { exists "2862612480 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2862612480 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2862612480 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2862612480 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1365 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89456640 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2795520 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 682 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 341 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 715128832 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (89456640 + 2048 * m + 32 * a + n) 32 = 2795520 + 64 * m + a /\ MOD (89456640 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 43680 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (43680 + m) 32 = 1365 /\ MOD (43680 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2795520 + 64 * m + a) 64 = 43680 + m /\ MOD (2795520 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_1_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2864709632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2864709632 + 65536 * m + 1024 * a + 32 * n + d" { exists "2864709632 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2864709632 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2864709632 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2864709632 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1366 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89522176 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2797568 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 683 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 341 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 717225984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (89522176 + 2048 * m + 32 * a + n) 32 = 2797568 + 64 * m + a /\ MOD (89522176 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 43712 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (43712 + m) 32 = 1366 /\ MOD (43712 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2797568 + 64 * m + a) 64 = 43712 + m /\ MOD (2797568 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_1_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2866806784 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2866806784 + 65536 * m + 1024 * a + 32 * n + d" { exists "2866806784 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2866806784 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2866806784 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2866806784 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1367 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89587712 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2799616 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 683 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 170 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 341 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 719323136 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (89587712 + 2048 * m + 32 * a + n) 32 = 2799616 + 64 * m + a /\ MOD (89587712 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 43744 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (43744 + m) 32 = 1367 /\ MOD (43744 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (2799616 + 64 * m + a) 64 = 43744 + m /\ MOD (2799616 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (~(a = 0)) ==> decode (3388997632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3388997632 + 65536 * m + 1024 * a + 32 * n + d" { exists "3388997632 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3388997632 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3388997632 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3388997632 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1616 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3309568 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (3309568 + 64 * m + a) 64 = 51712 + m /\ MOD (3309568 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 105906176 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 808 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 404 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1241513984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (105906176 + 2048 * m + 32 * a + n) 32 = 3309568 + 64 * m + a /\ MOD (105906176 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 51712 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (51712 + m) 32 = 1616 /\ MOD (51712 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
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
  rewrite [decode_def]
  rewrite [n5, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3391094784 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3391094784 + 65536 * m + 1024 * a + 32 * n + d" { exists "3391094784 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3391094784 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3391094784 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3391094784 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1617 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 105971712 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3311616 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 808 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 404 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1243611136 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (105971712 + 2048 * m + 32 * a + n) 32 = 3311616 + 64 * m + a /\ MOD (105971712 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 51744 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (51744 + m) 32 = 1617 /\ MOD (51744 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3311616 + 64 * m + a) 64 = 51744 + m /\ MOD (3311616 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3393191936 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3393191936 + 65536 * m + 1024 * a + 32 * n + d" { exists "3393191936 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3393191936 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3393191936 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3393191936 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1618 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106037248 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3313664 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 809 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 404 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1245708288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (106037248 + 2048 * m + 32 * a + n) 32 = 3313664 + 64 * m + a /\ MOD (106037248 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 51776 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (51776 + m) 32 = 1618 /\ MOD (51776 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3313664 + 64 * m + a) 64 = 51776 + m /\ MOD (3313664 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3395289088 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3395289088 + 65536 * m + 1024 * a + 32 * n + d" { exists "3395289088 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3395289088 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3395289088 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3395289088 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1619 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106102784 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3315712 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 809 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 404 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1247805440 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (106102784 + 2048 * m + 32 * a + n) 32 = 3315712 + 64 * m + a /\ MOD (106102784 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 51808 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (51808 + m) 32 = 1619 /\ MOD (51808 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3315712 + 64 * m + a) 64 = 51808 + m /\ MOD (3315712 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3397386240 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3397386240 + 65536 * m + 1024 * a + 32 * n + d" { exists "3397386240 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3397386240 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3397386240 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3397386240 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1620 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106168320 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3317760 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 810 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 405 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1249902592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (106168320 + 2048 * m + 32 * a + n) 32 = 3317760 + 64 * m + a /\ MOD (106168320 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 51840 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (51840 + m) 32 = 1620 /\ MOD (51840 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3317760 + 64 * m + a) 64 = 51840 + m /\ MOD (3317760 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3399483392 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3399483392 + 65536 * m + 1024 * a + 32 * n + d" { exists "3399483392 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3399483392 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3399483392 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3399483392 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1621 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106233856 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3319808 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 810 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 405 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1251999744 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (106233856 + 2048 * m + 32 * a + n) 32 = 3319808 + 64 * m + a /\ MOD (106233856 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 51872 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (51872 + m) 32 = 1621 /\ MOD (51872 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3319808 + 64 * m + a) 64 = 51872 + m /\ MOD (3319808 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3401580544 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3401580544 + 65536 * m + 1024 * a + 32 * n + d" { exists "3401580544 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3401580544 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3401580544 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3401580544 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1622 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106299392 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3321856 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 811 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 405 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1254096896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (106299392 + 2048 * m + 32 * a + n) 32 = 3321856 + 64 * m + a /\ MOD (106299392 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 51904 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (51904 + m) 32 = 1622 /\ MOD (51904 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3321856 + 64 * m + a) 64 = 51904 + m /\ MOD (3321856 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_2_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3403677696 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3403677696 + 65536 * m + 1024 * a + 32 * n + d" { exists "3403677696 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3403677696 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3403677696 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3403677696 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1623 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106364928 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3323904 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 811 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 202 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 405 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1256194048 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (106364928 + 2048 * m + 32 * a + n) 32 = 3323904 + 64 * m + a /\ MOD (106364928 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 51936 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (51936 + m) 32 = 1623 /\ MOD (51936 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3323904 + 64 * m + a) 64 = 51936 + m /\ MOD (3323904 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3925868544 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3925868544 + 65536 * m + 1024 * a + 32 * n + d" { exists "3925868544 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3925868544 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3925868544 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3925868544 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1872 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 122683392 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3833856 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 936 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 33554432 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 468 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1778384896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (122683392 + 2048 * m + 32 * a + n) 32 = 3833856 + 64 * m + a /\ MOD (122683392 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 59904 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (59904 + m) 32 = 1872 /\ MOD (59904 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3833856 + 64 * m + a) 64 = 59904 + m /\ MOD (3833856 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3927965696 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3927965696 + 65536 * m + 1024 * a + 32 * n + d" { exists "3927965696 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3927965696 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3927965696 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3927965696 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1873 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 122748928 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3835904 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 936 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 35651584 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 468 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1780482048 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (122748928 + 2048 * m + 32 * a + n) 32 = 3835904 + 64 * m + a /\ MOD (122748928 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 59936 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (59936 + m) 32 = 1873 /\ MOD (59936 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3835904 + 64 * m + a) 64 = 59936 + m /\ MOD (3835904 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3930062848 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3930062848 + 65536 * m + 1024 * a + 32 * n + d" { exists "3930062848 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3930062848 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3930062848 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3930062848 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1874 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 122814464 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3837952 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 937 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 37748736 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 468 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1782579200 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (122814464 + 2048 * m + 32 * a + n) 32 = 3837952 + 64 * m + a /\ MOD (122814464 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 59968 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (59968 + m) 32 = 1874 /\ MOD (59968 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3837952 + 64 * m + a) 64 = 59968 + m /\ MOD (3837952 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3932160000 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3932160000 + 65536 * m + 1024 * a + 32 * n + d" { exists "3932160000 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3932160000 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3932160000 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3932160000 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1875 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 122880000 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3840000 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 937 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 39845888 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 468 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1784676352 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (122880000 + 2048 * m + 32 * a + n) 32 = 3840000 + 64 * m + a /\ MOD (122880000 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 60000 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (60000 + m) 32 = 1875 /\ MOD (60000 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3840000 + 64 * m + a) 64 = 60000 + m /\ MOD (3840000 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_2_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3934257152 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3934257152 + 65536 * m + 1024 * a + 32 * n + d" { exists "3934257152 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3934257152 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3934257152 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3934257152 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1876 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 122945536 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3842048 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 938 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 41943040 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 469 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1786773504 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (122945536 + 2048 * m + 32 * a + n) 32 = 3842048 + 64 * m + a /\ MOD (122945536 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 60032 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (60032 + m) 32 = 1876 /\ MOD (60032 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3842048 + 64 * m + a) 64 = 60032 + m /\ MOD (3842048 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_2_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3936354304 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3936354304 + 65536 * m + 1024 * a + 32 * n + d" { exists "3936354304 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3936354304 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3936354304 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3936354304 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1877 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 123011072 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3844096 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 938 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 10485760 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 44040192 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 469 /\ MOD (w) 8388608 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1788870656 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (123011072 + 2048 * m + 32 * a + n) 32 = 3844096 + 64 * m + a /\ MOD (123011072 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 60064 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (60064 + m) 32 = 1877 /\ MOD (60064 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3844096 + 64 * m + a) 64 = 60064 + m /\ MOD (3844096 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_3_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3938451456 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3938451456 + 65536 * m + 1024 * a + 32 * n + d" { exists "3938451456 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3938451456 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3938451456 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3938451456 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1878 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 123076608 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3846144 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 939 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 12582912 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 46137344 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 469 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1790967808 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (123076608 + 2048 * m + 32 * a + n) 32 = 3846144 + 64 * m + a /\ MOD (123076608 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 60096 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (60096 + m) 32 = 1878 /\ MOD (60096 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3846144 + 64 * m + a) 64 = 60096 + m /\ MOD (3846144 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem deca_logr_1_3_3_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3940548608 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (3) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3940548608 + 65536 * m + 1024 * a + 32 * n + d" { exists "3940548608 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3940548608 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3940548608 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3940548608 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1879 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 123142144 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3848192 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 939 /\ MOD (w) 4194304 = 2097152 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 234 /\ MOD (w) 16777216 = 14680064 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 48234496 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 469 /\ MOD (w) 8388608 = 6291456 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1793064960 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (123142144 + 2048 * m + 32 * a + n) 32 = 3848192 + 64 * m + a /\ MOD (123142144 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 65536 = 60128 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (60128 + m) 32 = 1879 /\ MOD (60128 + m) 32 = m" { apply div_is { arith } { arith } }
  have v12 "DIV (3848192 + 64 * m + a) 64 = 60128 + m /\ MOD (3848192 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem encw_logr: !sf opc t ng m a n d. sf < 2 ==> opc < 4 ==> t < 4 ==> ng < 2 ==> m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (sf = 1 \/ a < 32) ==> (~(sf = 1 /\ t = 0 /\ ng = 0 /\ a = 0 /\ ~(opc = 3))) ==> decode (167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (sf) (opc) (ng) (t) (d) (n) (m) (a))
proof
  intro_as sf opc t ng m a n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take r7; take q0; take q1
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_opc "opc = 0 \/ opc = 1 \/ opc = 2 \/ opc = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_t "t = 0 \/ t = 1 \/ t = 2 \/ t = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  have c_ng "ng = 0 \/ ng = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith }
  cases c_sf
  {
    cases c_opc
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (167772160 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (0) (d) (n) (m) (a))" { apply deca_logr_0_0_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 167772160 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (169869312 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (0) (d) (n) (m) (a))" { apply deca_logr_0_0_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 169869312 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (171966464 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (1) (d) (n) (m) (a))" { apply deca_logr_0_0_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 171966464 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (174063616 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (1) (d) (n) (m) (a))" { apply deca_logr_0_0_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 174063616 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (176160768 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (2) (d) (n) (m) (a))" { apply deca_logr_0_0_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 176160768 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (178257920 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (2) (d) (n) (m) (a))" { apply deca_logr_0_0_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 178257920 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (180355072 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (0) (3) (d) (n) (m) (a))" { apply deca_logr_0_0_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 180355072 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (182452224 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (0) (1) (3) (d) (n) (m) (a))" { apply deca_logr_0_0_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 182452224 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (704643072 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (0) (d) (n) (m) (a))" { apply deca_logr_0_1_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 704643072 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (706740224 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (0) (d) (n) (m) (a))" { apply deca_logr_0_1_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 706740224 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (708837376 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (1) (d) (n) (m) (a))" { apply deca_logr_0_1_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 708837376 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (710934528 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (1) (d) (n) (m) (a))" { apply deca_logr_0_1_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 710934528 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (713031680 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (2) (d) (n) (m) (a))" { apply deca_logr_0_1_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 713031680 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (715128832 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (2) (d) (n) (m) (a))" { apply deca_logr_0_1_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 715128832 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (717225984 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (0) (3) (d) (n) (m) (a))" { apply deca_logr_0_1_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 717225984 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (719323136 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (1) (1) (3) (d) (n) (m) (a))" { apply deca_logr_0_1_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 719323136 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1241513984 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (0) (d) (n) (m) (a))" { apply deca_logr_0_2_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1241513984 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1243611136 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (0) (d) (n) (m) (a))" { apply deca_logr_0_2_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1243611136 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1245708288 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (1) (d) (n) (m) (a))" { apply deca_logr_0_2_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1245708288 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1247805440 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (1) (d) (n) (m) (a))" { apply deca_logr_0_2_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1247805440 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1249902592 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (2) (d) (n) (m) (a))" { apply deca_logr_0_2_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1249902592 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1251999744 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (2) (d) (n) (m) (a))" { apply deca_logr_0_2_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1251999744 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1254096896 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (0) (3) (d) (n) (m) (a))" { apply deca_logr_0_2_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1254096896 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1256194048 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (2) (1) (3) (d) (n) (m) (a))" { apply deca_logr_0_2_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1256194048 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1778384896 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (0) (d) (n) (m) (a))" { apply deca_logr_0_3_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1778384896 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1780482048 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (0) (d) (n) (m) (a))" { apply deca_logr_0_3_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1780482048 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1782579200 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (1) (d) (n) (m) (a))" { apply deca_logr_0_3_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1782579200 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1784676352 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (1) (d) (n) (m) (a))" { apply deca_logr_0_3_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1784676352 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1786773504 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (2) (d) (n) (m) (a))" { apply deca_logr_0_3_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1786773504 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1788870656 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (2) (d) (n) (m) (a))" { apply deca_logr_0_3_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1788870656 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1790967808 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (0) (3) (d) (n) (m) (a))" { apply deca_logr_0_3_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1790967808 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (1793064960 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (0) (3) (1) (3) (d) (n) (m) (a))" { apply deca_logr_0_3_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 1793064960 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
  }
  {
    cases c_opc
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2315255808 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (0) (d) (n) (m) (a))" { apply deca_logr_1_0_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2315255808 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2317352960 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (0) (d) (n) (m) (a))" { apply deca_logr_1_0_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2317352960 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2319450112 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (1) (d) (n) (m) (a))" { apply deca_logr_1_0_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2319450112 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2321547264 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (1) (d) (n) (m) (a))" { apply deca_logr_1_0_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2321547264 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2323644416 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (2) (d) (n) (m) (a))" { apply deca_logr_1_0_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2323644416 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2325741568 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (2) (d) (n) (m) (a))" { apply deca_logr_1_0_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2325741568 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2327838720 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (0) (3) (d) (n) (m) (a))" { apply deca_logr_1_0_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2327838720 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2329935872 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (0) (1) (3) (d) (n) (m) (a))" { apply deca_logr_1_0_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2329935872 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2852126720 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (0) (d) (n) (m) (a))" { apply deca_logr_1_1_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2852126720 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2854223872 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (0) (d) (n) (m) (a))" { apply deca_logr_1_1_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2854223872 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2856321024 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (1) (d) (n) (m) (a))" { apply deca_logr_1_1_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2856321024 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2858418176 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (1) (d) (n) (m) (a))" { apply deca_logr_1_1_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2858418176 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2860515328 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (2) (d) (n) (m) (a))" { apply deca_logr_1_1_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2860515328 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2862612480 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (2) (d) (n) (m) (a))" { apply deca_logr_1_1_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2862612480 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2864709632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (0) (3) (d) (n) (m) (a))" { apply deca_logr_1_1_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2864709632 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (2866806784 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (1) (1) (3) (d) (n) (m) (a))" { apply deca_logr_1_1_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 2866806784 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3388997632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (0) (d) (n) (m) (a))" { apply deca_logr_1_2_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3388997632 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3391094784 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (0) (d) (n) (m) (a))" { apply deca_logr_1_2_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3391094784 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3393191936 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (1) (d) (n) (m) (a))" { apply deca_logr_1_2_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3393191936 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3395289088 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (1) (d) (n) (m) (a))" { apply deca_logr_1_2_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3395289088 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3397386240 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (2) (d) (n) (m) (a))" { apply deca_logr_1_2_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3397386240 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3399483392 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (2) (d) (n) (m) (a))" { apply deca_logr_1_2_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3399483392 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3401580544 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (0) (3) (d) (n) (m) (a))" { apply deca_logr_1_2_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3401580544 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3403677696 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (2) (1) (3) (d) (n) (m) (a))" { apply deca_logr_1_2_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3403677696 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
    {
      cases c_t
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3925868544 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (0) (d) (n) (m) (a))" { apply deca_logr_1_3_0_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3925868544 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3927965696 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (0) (d) (n) (m) (a))" { apply deca_logr_1_3_0_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3927965696 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3930062848 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (1) (d) (n) (m) (a))" { apply deca_logr_1_3_1_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3930062848 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3932160000 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (1) (d) (n) (m) (a))" { apply deca_logr_1_3_1_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3932160000 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3934257152 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (2) (d) (n) (m) (a))" { apply deca_logr_1_3_2_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3934257152 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3936354304 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (2) (d) (n) (m) (a))" { apply deca_logr_1_3_2_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3936354304 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
      {
        cases c_ng
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3938451456 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (0) (3) (d) (n) (m) (a))" { apply deca_logr_1_3_3_0 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3938451456 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; have t "decode (3940548608 + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (1) (3) (1) (3) (d) (n) (m) (a))" { apply deca_logr_1_3_3_1 >> assumption | arith | simp }; have e "167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d = 3940548608 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
      }
    }
  }
qed

theorem deca_addr_0_0_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (184549376 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { exists "184549376 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "184549376 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 88 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5767168 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 180224 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 44 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 11 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 22 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (180224 + 64 * m + a) 64 = 2816 + m /\ MOD (180224 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (5767168 + 2048 * m + 32 * a + n) 32 = 180224 + 64 * m + a /\ MOD (5767168 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 2816 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (2816 + m) 32 = 88 /\ MOD (2816 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_0_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (188743680 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { exists "188743680 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "188743680 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 90 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 5898240 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 184320 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 45 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 11 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 22 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (184320 + 64 * m + a) 64 = 2880 + m /\ MOD (184320 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (5898240 + 2048 * m + 32 * a + n) 32 = 184320 + 64 * m + a /\ MOD (5898240 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 2880 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (2880 + m) 32 = 90 /\ MOD (2880 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_0_0_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (192937984 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { exists "192937984 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "192937984 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 92 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 6029312 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 188416 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 46 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 11 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 2 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 23 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (188416 + 64 * m + a) 64 = 2944 + m /\ MOD (188416 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 0 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (6029312 + 2048 * m + 32 * a + n) 32 = 188416 + 64 * m + a /\ MOD (6029312 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 2944 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (2944 + m) 32 = 92 /\ MOD (2944 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_0_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (721420288 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { exists "721420288 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "721420288 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 344 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22544384 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 704512 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 172 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 43 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 86 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (704512 + 64 * m + a) 64 = 11008 + m /\ MOD (704512 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (22544384 + 2048 * m + 32 * a + n) 32 = 704512 + 64 * m + a /\ MOD (22544384 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 11008 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (11008 + m) 32 = 344 /\ MOD (11008 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_0_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (725614592 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { exists "725614592 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "725614592 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 346 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22675456 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 708608 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 173 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 43 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 86 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (708608 + 64 * m + a) 64 = 11072 + m /\ MOD (708608 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (22675456 + 2048 * m + 32 * a + n) 32 = 708608 + 64 * m + a /\ MOD (22675456 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 11072 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (11072 + m) 32 = 346 /\ MOD (11072 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_0_1_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (729808896 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { exists "729808896 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "729808896 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 348 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 22806528 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 712704 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 174 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 43 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 10 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 87 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (712704 + 64 * m + a) 64 = 11136 + m /\ MOD (712704 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 0 /\ MOD (w) 1073741824 = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 1 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (22806528 + 2048 * m + 32 * a + n) 32 = 712704 + 64 * m + a /\ MOD (22806528 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 11136 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (11136 + m) 32 = 348 /\ MOD (11136 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_1_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1258291200 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1258291200 + 65536 * m + 1024 * a + 32 * n + d" { exists "1258291200 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1258291200 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1258291200 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1258291200 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 600 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39321600 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1228800 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 300 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 75 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 150 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1258291200 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1228800 + 64 * m + a) 64 = 19200 + m /\ MOD (1228800 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39321600 + 2048 * m + 32 * a + n) 32 = 1228800 + 64 * m + a /\ MOD (39321600 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 19200 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (19200 + m) 32 = 600 /\ MOD (19200 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_1_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1262485504 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1262485504 + 65536 * m + 1024 * a + 32 * n + d" { exists "1262485504 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1262485504 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1262485504 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1262485504 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 602 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39452672 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1232896 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 301 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 75 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 150 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1262485504 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1232896 + 64 * m + a) 64 = 19264 + m /\ MOD (1232896 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39452672 + 2048 * m + 32 * a + n) 32 = 1232896 + 64 * m + a /\ MOD (39452672 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 19264 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (19264 + m) 32 = 602 /\ MOD (19264 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_1_0_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1266679808 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1266679808 + 65536 * m + 1024 * a + 32 * n + d" { exists "1266679808 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1266679808 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1266679808 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1266679808 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 604 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 39583744 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1236992 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 302 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 75 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 18 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 151 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1266679808 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1236992 + 64 * m + a) 64 = 19328 + m /\ MOD (1236992 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 2 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (39583744 + 2048 * m + 32 * a + n) 32 = 1236992 + 64 * m + a /\ MOD (39583744 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 19328 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (19328 + m) 32 = 604 /\ MOD (19328 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_1_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1795162112 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1795162112 + 65536 * m + 1024 * a + 32 * n + d" { exists "1795162112 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1795162112 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1795162112 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1795162112 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 856 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 56098816 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1753088 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 428 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 107 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 214 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1795162112 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1753088 + 64 * m + a) 64 = 27392 + m /\ MOD (1753088 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (56098816 + 2048 * m + 32 * a + n) 32 = 1753088 + 64 * m + a /\ MOD (56098816 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 27392 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (27392 + m) 32 = 856 /\ MOD (27392 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_1_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1799356416 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1799356416 + 65536 * m + 1024 * a + 32 * n + d" { exists "1799356416 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1799356416 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1799356416 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1799356416 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 858 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 56229888 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1757184 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 429 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 107 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 214 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1799356416 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1757184 + 64 * m + a) 64 = 27456 + m /\ MOD (1757184 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (56229888 + 2048 * m + 32 * a + n) 32 = 1757184 + 64 * m + a /\ MOD (56229888 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 27456 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (27456 + m) 32 = 858 /\ MOD (27456 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_0_1_1_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (a < 32) ==> decode (1803550720 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 1803550720 + 65536 * m + 1024 * a + 32 * n + d" { exists "1803550720 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 1803550720 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "1803550720 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 1803550720 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 860 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 56360960 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1761280 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 430 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 107 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 26 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 215 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 0 /\ MOD (w) 2147483648 = 1803550720 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (1761280 + 64 * m + a) 64 = 27520 + m /\ MOD (1761280 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 1 /\ MOD (w) 1073741824 = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 3 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (56360960 + 2048 * m + 32 * a + n) 32 = 1761280 + 64 * m + a /\ MOD (56360960 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 27520 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (27520 + m) 32 = 860 /\ MOD (27520 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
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
  have n61 "MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] }
  rewrite [decode_def]
  rewrite [n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53, n61]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_1_0_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (~(a = 0)) ==> decode (2332033024 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2332033024 + 65536 * m + 1024 * a + 32 * n + d" { exists "2332033024 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2332033024 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2332033024 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2332033024 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1112 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2277376 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (2277376 + 64 * m + a) 64 = 35584 + m /\ MOD (2277376 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 72876032 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 556 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 139 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 278 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (72876032 + 2048 * m + 32 * a + n) 32 = 2277376 + 64 * m + a /\ MOD (72876032 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 35584 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (35584 + m) 32 = 1112 /\ MOD (35584 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  rewrite [n7, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_1_0_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2336227328 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2336227328 + 65536 * m + 1024 * a + 32 * n + d" { exists "2336227328 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2336227328 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2336227328 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2336227328 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1114 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 73007104 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2281472 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 557 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 139 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 278 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (73007104 + 2048 * m + 32 * a + n) 32 = 2281472 + 64 * m + a /\ MOD (73007104 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 35648 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (35648 + m) 32 = 1114 /\ MOD (35648 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2281472 + 64 * m + a) 64 = 35648 + m /\ MOD (2281472 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_0_0_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2340421632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2340421632 + 65536 * m + 1024 * a + 32 * n + d" { exists "2340421632 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2340421632 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2340421632 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2340421632 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1116 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 73138176 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2285568 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 558 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 139 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 34 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 279 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 4 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (73138176 + 2048 * m + 32 * a + n) 32 = 2285568 + 64 * m + a /\ MOD (73138176 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 35712 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (35712 + m) 32 = 1116 /\ MOD (35712 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2285568 + 64 * m + a) 64 = 35712 + m /\ MOD (2285568 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_0_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2868903936 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2868903936 + 65536 * m + 1024 * a + 32 * n + d" { exists "2868903936 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2868903936 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2868903936 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2868903936 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1368 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89653248 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2801664 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 684 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 171 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 342 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (89653248 + 2048 * m + 32 * a + n) 32 = 2801664 + 64 * m + a /\ MOD (89653248 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 43776 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (43776 + m) 32 = 1368 /\ MOD (43776 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2801664 + 64 * m + a) 64 = 43776 + m /\ MOD (2801664 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_0_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2873098240 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2873098240 + 65536 * m + 1024 * a + 32 * n + d" { exists "2873098240 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2873098240 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2873098240 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2873098240 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1370 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89784320 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2805760 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 685 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 171 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 342 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (89784320 + 2048 * m + 32 * a + n) 32 = 2805760 + 64 * m + a /\ MOD (89784320 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 43840 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (43840 + m) 32 = 1370 /\ MOD (43840 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2805760 + 64 * m + a) 64 = 43840 + m /\ MOD (2805760 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_0_1_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (2877292544 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 2877292544 + 65536 * m + 1024 * a + 32 * n + d" { exists "2877292544 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 2877292544 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "2877292544 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 2877292544 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1372 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89915392 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2809856 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 686 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 171 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 42 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 343 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 2 /\ MOD (w) 1073741824 = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 5 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (89915392 + 2048 * m + 32 * a + n) 32 = 2809856 + 64 * m + a /\ MOD (89915392 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 43904 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (43904 + m) 32 = 1372 /\ MOD (43904 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (2809856 + 64 * m + a) 64 = 43904 + m /\ MOD (2809856 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_1_0_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (~(a = 0)) ==> decode (3405774848 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (0) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3405774848 + 65536 * m + 1024 * a + 32 * n + d" { exists "3405774848 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3405774848 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3405774848 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3405774848 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1624 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3325952 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (3325952 + 64 * m + a) 64 = 51968 + m /\ MOD (3325952 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 106430464 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 812 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 203 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 406 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1258291200 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (106430464 + 2048 * m + 32 * a + n) 32 = 3325952 + 64 * m + a /\ MOD (106430464 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 51968 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (51968 + m) 32 = 1624 /\ MOD (51968 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  rewrite [n6, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_1_1_0_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3409969152 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (0) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3409969152 + 65536 * m + 1024 * a + 32 * n + d" { exists "3409969152 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3409969152 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3409969152 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3409969152 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1626 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106561536 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3330048 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 813 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 203 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 406 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1262485504 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (106561536 + 2048 * m + 32 * a + n) 32 = 3330048 + 64 * m + a /\ MOD (106561536 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 52032 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (52032 + m) 32 = 1626 /\ MOD (52032 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (3330048 + 64 * m + a) 64 = 52032 + m /\ MOD (3330048 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_1_0_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3414163456 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (0) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3414163456 + 65536 * m + 1024 * a + 32 * n + d" { exists "3414163456 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3414163456 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3414163456 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3414163456 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1628 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 106692608 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3334144 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 814 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 203 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 50 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 407 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1266679808 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 6 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (106692608 + 2048 * m + 32 * a + n) 32 = 3334144 + 64 * m + a /\ MOD (106692608 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 52096 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (52096 + m) 32 = 1628 /\ MOD (52096 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (3334144 + 64 * m + a) 64 = 52096 + m /\ MOD (3334144 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_1_1_0: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (~(a = 0 /\ d = 31)) ==> decode (3942645760 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (1) (0) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3942645760 + 65536 * m + 1024 * a + 32 * n + d" { exists "3942645760 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3942645760 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3942645760 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3942645760 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1880 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3850240 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v2 "DIV (3850240 + 64 * m + a) 64 = 60160 + m /\ MOD (3850240 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 123207680 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 4194304 = 940 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 16777216 = 235 /\ MOD (w) 16777216 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 50331648 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 8388608 = 470 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1795162112 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v11 "DIV (123207680 + 2048 * m + 32 * a + n) 32 = 3850240 + 64 * m + a /\ MOD (123207680 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v12 "DIV (w) 65536 = 60160 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v13 "DIV (60160 + m) 32 = 1880 /\ MOD (60160 + m) 32 = m" { apply div_is { arith } { arith } }
  clear h6 we0 we back
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { apply shorter; simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]; arith }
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
  rewrite [n9, n10, n11, n12, n23, n40, n41, n44, n45, n46, n47, n50, n53]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
qed

theorem deca_addr_1_1_1_1: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3946840064 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (1) (1) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3946840064 + 65536 * m + 1024 * a + 32 * n + d" { exists "3946840064 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3946840064 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3946840064 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3946840064 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1882 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 123338752 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3854336 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 941 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 235 /\ MOD (w) 16777216 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 54525952 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 470 /\ MOD (w) 8388608 = 4194304 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1799356416 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (123338752 + 2048 * m + 32 * a + n) 32 = 3854336 + 64 * m + a /\ MOD (123338752 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 60224 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (60224 + m) 32 = 1882 /\ MOD (60224 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (3854336 + 64 * m + a) 64 = 60224 + m /\ MOD (3854336 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem deca_addr_1_1_1_2: !m a n d. m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> decode (3951034368 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (1) (2) (d) (n) (m) (a))
proof
  intro
  obtain "?w. w = 3951034368 + 65536 * m + 1024 * a + 32 * n + d" { exists "3951034368 + 65536 * m + 1024 * a + 32 * n + d"; simp }
  have we0 "w = 3951034368 + 65536 * m + 1024 * a + 32 * n + d" { assumption }
  have back "3951034368 + 65536 * m + 1024 * a + 32 * n + d = w" { rewrite [we0] }
  rewrite [back]
  have we "w = 3951034368 + 65536 * m + 1024 * a + 32 * n + d" { rewrite [we0]; arith }
  have v0 "DIV (w) 2097152 = 1884 /\ MOD (w) 2097152 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 123469824 + 2048 * m + 32 * a + n /\ MOD (w) 32 = d" { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3858432 + 64 * m + a /\ MOD (w) 1024 = 32 * n + d" { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 942 /\ MOD (w) 4194304 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 235 /\ MOD (w) 16777216 = 8388608 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 58 /\ MOD (w) 67108864 = 58720256 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v6 "DIV (w) 8388608 = 471 /\ MOD (w) 8388608 = 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v7 "DIV (w) 2147483648 = 1 /\ MOD (w) 2147483648 = 1803550720 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v8 "DIV (w) 1073741824 = 3 /\ MOD (w) 1073741824 = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v9 "DIV (w) 536870912 = 7 /\ MOD (w) 536870912 = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v10 "DIV (123469824 + 2048 * m + 32 * a + n) 32 = 3858432 + 64 * m + a /\ MOD (123469824 + 2048 * m + 32 * a + n) 32 = n" { apply div_is { arith } { arith } }
  have v11 "DIV (w) 65536 = 60288 + m /\ MOD (w) 65536 = 1024 * a + 32 * n + d" { apply div_is { arith } { arith } }
  have v12 "DIV (60288 + m) 32 = 1884 /\ MOD (60288 + m) 32 = m" { apply div_is { arith } { arith } }
  have v13 "DIV (3858432 + 64 * m + a) 64 = 60288 + m /\ MOD (3858432 + 64 * m + a) 64 = a" { apply div_is { arith } { arith } }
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

theorem encw_addr: !sf op s t m a n d. sf < 2 ==> op < 2 ==> s < 2 ==> t < 4 ==> m < 32 ==> a < 64 ==> n < 32 ==> d < 32 ==> (~(t = 3)) ==> (sf = 1 \/ a < 32) ==> (~(sf = 1 /\ t = 0 /\ a = 0 /\ s = 0)) ==> (~(sf = 1 /\ t = 0 /\ a = 0 /\ op = 1 /\ s = 1 /\ d = 31)) ==> decode (184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (sf) (op) (s) (t) (d) (n) (m) (a))
proof
  intro_as sf op s t m a n d; take r0; take r1; take r2; take r3; take r4; take r5; take r6; take r7; take q0; take q1; take q2; take q3
  have c_sf "sf = 0 \/ sf = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_op "op = 0 \/ op = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_s "s = 0 \/ s = 1" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  have c_t "t = 0 \/ t = 1 \/ t = 2 \/ t = 3" { assumption | arith | cases q0 >> arith | cases q1 >> arith | cases q2 >> arith | cases q3 >> arith }
  cases c_sf
  {
    cases c_op
    {
      cases c_s
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (184549376 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (0) (0) (d) (n) (m) (a))" { apply deca_addr_0_0_0_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 184549376 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (188743680 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (0) (1) (d) (n) (m) (a))" { apply deca_addr_0_0_0_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 188743680 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (192937984 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (0) (2) (d) (n) (m) (a))" { apply deca_addr_0_0_0_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 192937984 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (721420288 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (1) (0) (d) (n) (m) (a))" { apply deca_addr_0_0_1_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 721420288 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (725614592 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (1) (1) (d) (n) (m) (a))" { apply deca_addr_0_0_1_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 725614592 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (729808896 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (0) (1) (2) (d) (n) (m) (a))" { apply deca_addr_0_0_1_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 729808896 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
    }
    {
      cases c_s
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1258291200 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (0) (0) (d) (n) (m) (a))" { apply deca_addr_0_1_0_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 1258291200 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1262485504 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (0) (1) (d) (n) (m) (a))" { apply deca_addr_0_1_0_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 1262485504 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1266679808 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (0) (2) (d) (n) (m) (a))" { apply deca_addr_0_1_0_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 1266679808 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1795162112 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (1) (0) (d) (n) (m) (a))" { apply deca_addr_0_1_1_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 1795162112 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1799356416 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (1) (1) (d) (n) (m) (a))" { apply deca_addr_0_1_1_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 1799356416 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (1803550720 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (0) (1) (1) (2) (d) (n) (m) (a))" { apply deca_addr_0_1_1_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 1803550720 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
    }
  }
  {
    cases c_op
    {
      cases c_s
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2332033024 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (0) (0) (d) (n) (m) (a))" { apply deca_addr_1_0_0_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 2332033024 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2336227328 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (0) (1) (d) (n) (m) (a))" { apply deca_addr_1_0_0_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 2336227328 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2340421632 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (0) (2) (d) (n) (m) (a))" { apply deca_addr_1_0_0_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 2340421632 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2868903936 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (1) (0) (d) (n) (m) (a))" { apply deca_addr_1_0_1_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 2868903936 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2873098240 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (1) (1) (d) (n) (m) (a))" { apply deca_addr_1_0_1_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 2873098240 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (2877292544 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (0) (1) (2) (d) (n) (m) (a))" { apply deca_addr_1_0_1_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 2877292544 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
    }
    {
      cases c_s
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3405774848 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (0) (0) (d) (n) (m) (a))" { apply deca_addr_1_1_0_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 3405774848 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3409969152 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (0) (1) (d) (n) (m) (a))" { apply deca_addr_1_1_0_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 3409969152 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3414163456 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (0) (2) (d) (n) (m) (a))" { apply deca_addr_1_1_0_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 3414163456 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
      {
        cases c_t
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3942645760 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (1) (0) (d) (n) (m) (a))" { apply deca_addr_1_1_1_0 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 3942645760 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3946840064 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (1) (1) (d) (n) (m) (a))" { apply deca_addr_1_1_1_1 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 3946840064 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3; have t "decode (3951034368 + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (1) (1) (1) (2) (d) (n) (m) (a))" { apply deca_addr_1_1_1_2 >> assumption | arith | simp }; have e "184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d = 3951034368 + 65536 * m + 1024 * a + 32 * n + d" { arith }; rewrite [e, t]; simp
        }
        {
          simp_hyp q0; simp_hyp q1; simp_hyp q2; simp_hyp q3
        }
      }
    }
  }
qed

theorem trip_Movw: !sf opc d hw v. awf (Movw sf opc d hw v) ==> decode (encode (Ext (Movw sf opc d hw v))) = Ext (Movw sf opc d hw v)
proof
  intro_as sf opc d hw v; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d) = Ext (Movw (sf) (opc) (d) (hw) (v))" { apply encw_movw >> assumption | simp }
  rewrite [t]
qed

theorem trip_AddI: !sf op s d n v. awf (AddI sf op s d n v) ==> decode (encode (Ext (AddI sf op s d n v))) = Ext (AddI sf op s d n v)
proof
  intro_as sf op s d n v; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * ((if v < 4096 then 0 else 1)) + 1024 * ((if v < 4096 then v else DIV v 4096)) + 32 * n + d) = Ext (AddI (sf) (op) (s) (d) (n) (((if v < 4096 then v else DIV v 4096)) * (1 + 4095 * ((if v < 4096 then 0 else 1)))))" { apply encw_addi >> assumption | simp }
  rewrite [t]
  have a0 "((if v < 4096 then v else DIV v 4096)) * (1 + 4095 * ((if v < 4096 then 0 else 1))) = v" { assumption }
  rewrite [a0]
qed

theorem trip_LogI: !sf opc d n nb ir is. awf (LogI sf opc d n nb ir is) ==> decode (encode (Ext (LogI sf opc d n nb ir is))) = Ext (LogI sf opc d n nb ir is)
proof
  intro_as sf opc d n nb ir is; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d) = Ext (LogI (sf) (opc) (d) (n) (nb) (ir) (is))" { apply encw_logi >> assumption | simp }
  rewrite [t]
qed

theorem trip_Bfm: !sf opc d n ir is. awf (Bfm sf opc d n ir is) ==> decode (encode (Ext (Bfm sf opc d n ir is))) = Ext (Bfm sf opc d n ir is)
proof
  intro_as sf opc d n ir is; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * sf + 65536 * ir + 1024 * is + 32 * n + d) = Ext (Bfm (sf) (opc) (d) (n) (ir) (is))" { apply encw_bfm >> assumption | simp }
  rewrite [t]
qed

theorem trip_Extr: !sf d n m a. awf (Extr sf d n m a) ==> decode (encode (Ext (Extr sf d n m a))) = Ext (Extr sf d n m a)
proof
  intro_as sf d n m a; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (327155712 + 2147483648 * sf + 4194304 * sf + 65536 * m + 1024 * a + 32 * n + d) = Ext (Extr (sf) (d) (n) (m) (a))" { apply encw_extr >> assumption | simp }
  rewrite [t]
qed

theorem trip_Pcrel: !op d off. awf (Pcrel op d off) ==> decode (encode (Ext (Pcrel op d off))) = Ext (Pcrel op d off)
proof
  intro_as op d off; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (268435456 + 2147483648 * op + 536870912 * (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + 32 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + d) = Ext (Pcrel (op) (d) ((if op = 0 then (if (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) < 1048576 then (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) else (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) + 18446744073707454464) else (if 4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) < 1048576 then (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) * 4096 else (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) * 4096 + 18446744065119617024))))" { apply encw_pcrel >> assumption | simp }
  rewrite [t]
  have a0 "(if op = 0 then (if (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) < 1048576 then (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) else (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) + 18446744073707454464) else (if 4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) < 1048576 then (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) * 4096 else (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) * 4096 + 18446744065119617024)) = off" { assumption }
  rewrite [a0]
qed

theorem trip_LogR: !sf opc ng t d n m a. awf (LogR sf opc ng t d n m a) ==> decode (encode (Ext (LogR sf opc ng t d n m a))) = Ext (LogR sf opc ng t d n m a)
proof
  intro_as sf opc ng t d n m a; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d) = Ext (LogR (sf) (opc) (ng) (t) (d) (n) (m) (a))" { apply encw_logr >> assumption | simp }
  rewrite [t]
qed

theorem trip_AddR: !sf op s t d n m a. awf (AddR sf op s t d n m a) ==> decode (encode (Ext (AddR sf op s t d n m a))) = Ext (AddR sf op s t d n m a)
proof
  intro_as sf op s t d n m a; take h
  unfold_at h [awf_def]
  rewrite [encode_def, aencode_def]
  have t "decode (184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d) = Ext (AddR (sf) (op) (s) (t) (d) (n) (m) (a))" { apply encw_addr >> assumption | simp }
  rewrite [t]
qed
